import Stef
namespace PowerBoxes
open Real Finset
noncomputable section
abbrev Family := Finset (Finset ℕ)
def total (F : Family) (w : ℕ → ℝ) := ∑ S ∈ F, ∏ i ∈ S, w i

/-- Every retained subconfiguration may be charged once per possible deleted set. -/
theorem thin (F G : Family) (P : Finset ℕ) (q d : ℕ → ℝ)
    (hq : ∀ i ∈ P, 0 ≤ q i) (hd : ∀ i ∈ P, 0 ≤ d i)
    (sub : ∀ S ∈ G, S ⊆ P)
    (down : ∀ S ∈ F, ∀ R ⊆ S, R ∈ G) :
    total F (fun i => q i+d i) ≤ total G q * exp (∑ i ∈ P, d i) := by
  let A := F.sigma fun S => S.powerset
  let f : (Σ _ : Finset ℕ, Finset ℕ) → Finset ℕ × Finset ℕ :=
    fun z => (z.2,z.1 \ z.2)
  have aux (z) (hz : z ∈ A) : z.1 ∈ F ∧ z.2 ⊆ z.1 := by
    exact ⟨(mem_sigma.mp hz).1,mem_powerset.mp (mem_sigma.mp hz).2⟩
  have inv (z) (hz : z ∈ A) : (f z).2 ∪ (f z).1 = z.1 :=
    sdiff_union_of_subset (aux z hz).2
  have inj : Set.InjOn f ↑A := by
    intro z hz y hy e
    have a : z.1 = y.1 := by rw [← inv z hz,e,inv y hy]
    exact Sigma.ext a (heq_of_eq (congrArg Prod.fst e))
  have im : A.image f ⊆ G ×ˢ P.powerset := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨h,k⟩ := aux z hz
    exact mem_product.mpr ⟨down _ h _ k,mem_powerset.mpr
      (sdiff_subset.trans (sub _ (down _ h _ (Subset.refl _))))⟩
  have nn : 0 ≤ total G q :=
    sum_nonneg fun S h => prod_nonneg fun i hi => hq i (sub _ h hi)
  calc
    _ = ∑ z ∈ A, (∏ i ∈ z.2, q i) * ∏ i ∈ z.1 \ z.2, d i := by
      unfold total A
      rw [sum_sigma]
      exact sum_congr rfl fun S _ => prod_add q d S
    _ ≤ ∑ z ∈ G ×ˢ P.powerset, (∏ i ∈ z.1, q i) * ∏ i ∈ z.2, d i := by
      refine sum_le_sum_of_injOn f inj im (fun _ _ => le_rfl) ?_
      intro z hz _
      obtain ⟨s,t⟩ := mem_product.mp hz
      exact mul_nonneg (prod_nonneg fun i hi => hq _ (sub _ s hi))
        (prod_nonneg fun i hi => hd _ (mem_powerset.mp t hi))
    _ = total G q * ∏ i ∈ P, (1+d i) := by
      rw [sum_product,prod_one_add]
      simp only [total,sum_mul,mul_sum]
      exact sum_comm
    _ ≤ _ := by
      rw [exp_sum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun i hi => add_nonneg zero_le_one (hd i hi))
        (fun i _ => by linarith [add_one_le_exp (d i)])) nn

theorem telescope (a b D : ℕ → ℝ) (P : Finset ℕ) (L : ℝ)
    (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j)
    (lo : ∀ i ∈ P, 0 ≤ a i) (hi : ∀ i ∈ P, b i ≤ L)
    (hL : 0 ≤ L) (eq : ∀ i ∈ P, D i = b i - a i) :
    ∑ i ∈ P, D i ≤ L := by
  induction P using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simpa using hL
    let j := S.max' ne
    have hj : j ∈ S := max'_mem _ _
    have incl := erase_subset j S
    have recu := ih (S.erase j) (erase_ssubset hj) (a j)
      (fun i u k v => ord i (incl u) k (incl v)) (fun i u => lo i (incl u))
      (fun i u => ord i (incl u) j hj
        (lt_of_le_of_ne (le_max' S i (incl u)) (mem_erase.mp u).1))
      (lo j hj) (fun i u => eq i (incl u))
    rw [← add_sum_erase S D hj,eq j hj]
    linarith [hi j hj]

def deficit (t L y : ℝ) := log (min y t) + 3*y/(2*L)

theorem monoD {t L x y : ℝ} (ht : 1 ≤ t) (hL : 0 < L) (hx : 1 ≤ x) (h : x ≤ y) :
    deficit t L x ≤ deficit t L y := by
  unfold deficit
  exact add_le_add (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_min hx ht))
    (min_le_min_right _ h)) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity))

theorem charge {t L : ℝ} (ht : 1 ≤ t) (hL : t ≤ L)
    (F G : Family) (P : Finset ℕ) (a b q : ℕ → ℝ)
    (data : ∀ i ∈ P, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L)
    (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j)
    (sub : ∀ S ∈ G, S ⊆ P)
    (down : ∀ S ∈ F, ∀ R ⊆ S, R ∈ G)
    (hq : ∀ i ∈ P, 0 ≤ q i)
    (mass : ∀ i ∈ P, log (b i) - log (a i) ≤
      q i + (deficit t L (b i) - deficit t L (a i))) :
    total F (fun i => (b i-a i)/b i) ≤
      L * exp (3/2) * (exp (-(log L-log t)) * total G q) := by
  have pl : 0 < L := by linarith
  let d := fun i => deficit t L (b i) - deficit t L (a i)
  have hd (i) (hi : i ∈ P) : 0 ≤ d i :=
    sub_nonneg.mpr (monoD ht pl (data i hi).1 (data i hi).2.1.le)
  have pos (x : ℝ) (h : 1 ≤ x) : 0 ≤ deficit t L x :=
    add_nonneg (log_nonneg (le_min h ht)) (by have : 0 < x := (by linarith); positivity)
  have bd : ∑ i ∈ P, d i ≤ deficit t L L :=
    telescope (fun i => deficit t L (a i)) (fun i => deficit t L (b i)) d P _
      (fun i hi j hj h => monoD ht pl ((data i hi).1.trans (data i hi).2.1.le)
        (ord i hi j hj h))
      (fun i hi => pos _ (data i hi).1)
      (fun i hi => monoD ht pl ((data i hi).1.trans (data i hi).2.1.le) (data i hi).2.2)
      (pos _ (ht.trans hL)) (fun _ _ => rfl)
  have top : deficit t L L = log t + 3/2 := by
    unfold deficit
    rw [min_eq_right hL]
    field_simp
  rw [top] at bd
  have nn : 0 ≤ total G q := sum_nonneg fun S h => prod_nonneg fun i hi => hq i (sub _ h hi)
  calc
    _ ≤ total F (fun i => q i+d i) := by
      apply sum_le_sum
      intro S hs
      have inc := sub _ (down S hs S (Subset.refl _))
      apply prod_le_prod₀
      · intro i hi
        obtain ⟨x,y,_⟩ := data i (inc hi)
        exact div_nonneg (sub_nonneg.mpr y.le) (by linarith)
      intro i hi
      obtain ⟨x,y,_⟩ := data i (inc hi)
      have pa : 0 < a i := by linarith
      have pb := pa.trans y
      have r := log_le_sub_one_of_pos (div_pos pa pb)
      rw [log_div pa.ne' pb.ne'] at r
      rw [sub_div,div_self pb.ne']
      exact le_trans (by linarith : 1-a i/b i ≤ log (b i)-log (a i)) (mass i (inc hi))
    _ ≤ _ := (thin F G P q d hq hd sub down).trans (by
      apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr bd) nn)
      have eq : exp (log t+3/2) = L * exp (3/2) * exp (-(log L-log t)) := by
        rw [← Real.exp_log pl]
        simp only [Real.log_exp,← Real.exp_add]
        congr 1
        ring
      rw [eq]
      exact le_of_eq (by ring))
end
end PowerBoxes
#print axioms PowerBoxes.charge
