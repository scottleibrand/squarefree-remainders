import CapDecode
namespace CapHistory
open Finset PowerBoxes Real
noncomputable section
variable {a b : ℕ → ℝ} {P : Finset ℕ} {G : Family} {W : ℝ}

theorem once (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j) (T : ℝ) (n : ℕ)
    (q : Trace) (good : ∀ S ∈ G, S ⊆ P ∧ PowerBoxes.valid W a b S ∧ S.card = n) :
    (∑ S ∈ G, branch a b T n S q) ≤ terminal T q * test {q | ends W T n q} q := by
  obtain ⟨r,loc⟩ := locator ord q
  have info {S : Finset ℕ} (hs : S ∈ G) (v : branch a b T n S q ≠ 0) :
      branch a b T n S q = terminal T q ∧ (range n).image r = S ∧ ends W T n q := by
    unfold branch at v ⊢
    obtain ⟨sub,ok,size⟩ := good S hs
    have pos := lt_of_le_of_ne ((assignPay a b n S).nn q) (right_ne_zero_of_mul v).symm
    obtain ⟨one,e,_⟩ := decode loc n sub size pos
    have t : q.1 0 ≤ T := by
      by_contra h
      simp [terminal,h] at v
    exact ⟨by rw [one,mul_one],e,t,decodeFree loc sub size ok pos⟩
  by_cases z : (∑ S ∈ G, branch a b T n S q) = 0
  · rw [z]
    exact mul_nonneg ((terminalPay T).nn _) ((testPay (endsM W T n)).nn q)
  obtain ⟨S,hs,v⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨eq,e,f⟩ := info hs v
  rw [sum_eq_single_of_mem S hs,eq,show test {q | ends W T n q} q = 1 from
    Set.indicator_of_mem (show q ∈ {q | ends W T n q} from f) _,mul_one]
  intro R hr ne
  by_contra w
  exact ne ((info hr w).2.1.symm.trans e)

theorem oneCount {t L : ℝ} (ht : 0 < t) (hl : t ≤ L) (p : Trace) (start : p.1 0 = log t)
    (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j)
    (iv : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ b i) (n : ℕ)
    (good : ∀ S ∈ G, S ⊆ P ∧ PowerBoxes.valid W a b S ∧ S.card = n) :
    (∑ S ∈ G, exp (-(log L-log t)) * ∏ i ∈ S, (mass t L (b i) - mass t L (a i))) ≤
      exactMass (log L) n p {q | ends W (log L) n q} := by
  have pay (S) (_ : S ∈ G) := branchPay a b (log L) n S
  apply le_trans _ (pathsMono unscored.plan n 0 p (Pay.sum G pay)
    ((terminalPay _).mul (testPay (endsM W (log L) n))) (fun q _ _ _ => once ord _ _ q good))
  rw [pathsSum _ _ _ _ _ pay]
  apply le_of_eq
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨sub,_,e⟩ := good S hs
  rw [← e]
  exact (atom a b ht hl S p start (fun i hi => iv i (sub hi))).symm

def partialClock (W T : ℝ) (p : Trace) (d : ℕ) :=
  ∑ n ∈ range (d+1), exactMass T n p {q | ends W T n q}

def padded (t : ℝ) : Trace := (fun _ => t,fun _ => 0)

lemma paddedLegal (t : ℝ) : Legal (padded t) :=
  ⟨fun _ _ _ => le_rfl,fun _ => by simp [padded,(exp_pos t).le]⟩

/-- Direct upper transfer to any finite system of separated intervals.
Only counts through the number of boxes need be summed. -/
theorem directBoxes {t L : ℝ} (ht : 1 ≤ t) (hl : t ≤ L) {F : Family}
    (fam : boxes W L P a b F) :
    PowerBoxes.total F (fun i => (b i-a i)/b i) ≤
      L * exp (3/2) * partialClock W (log L) (padded (log t)) P.card := by
  classical
  let G := P.powerset.filter (PowerBoxes.valid W a b)
  have sub : ∀ S ∈ G, S ⊆ P := fun S h => mem_powerset.mp (mem_filter.mp h).1
  have down : ∀ S ∈ F, ∀ R ⊆ S, R ∈ G := by
    intro S hs R hr
    obtain ⟨k,u⟩ := fam.2.2 S hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (hr.trans k),PowerBoxes.restrict u hr
      (fun i hi => (fam.1 i (k hi)).2.1)⟩
  apply (PowerBoxes.compare ht hl F G P a b fam.1 fam.2.1 sub down).trans
  have pl := ht.trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have cnt (S) (hs : S ∈ G) : S.card ∈ range (P.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (sub S hs)))
  rw [PowerBoxes.total,mul_sum,← sum_fiberwise_of_maps_to cnt]
  apply sum_le_sum
  intro n _
  apply oneCount (by linarith : 0 < t) hl (padded (log t)) rfl fam.2.1
    (fun i hi => ⟨zero_le_one.trans (fam.1 i hi).1,(fam.1 i hi).2.1.le⟩) n
  intro S hs
  obtain ⟨sg,size⟩ := mem_filter.mp hs
  exact ⟨sub S sg,(mem_filter.mp sg).2,size⟩

end
end CapHistory
#print axioms CapHistory.once
#print axioms CapHistory.directBoxes
