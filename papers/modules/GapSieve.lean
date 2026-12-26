import GapBase

/-! An elementary finite sieve with a selectable error depth. Each group is
a disjoint union of p-adic digits, while different groups have distinct primes.
The count is exact before the inequalities are applied. -/
namespace WeightedGap
open Finset
noncomputable section
open scoped Classical

abbrev Groups := ℕ → Finset Digit

def weight (a p : ℕ) (c : Digit) : ℝ := 1 / (scale a p c : ℝ)

def mass (a : ℕ → ℕ) (f : Groups) (p : ℕ) : ℝ :=
  ∑ c ∈ f p, weight (a p) p c

theorem mass_nn (a : ℕ → ℕ) (f : Groups) (p : ℕ) : 0 ≤ mass a f p :=
  sum_nonneg (fun _ _ => by unfold weight;positivity)

def Clean (t : ℕ) (a : ℕ → ℕ) (f : Groups) (p : ℕ) : Prop :=
  p.Prime ∧ (∀ c ∈ f p, c.valid t p ∧ a p < c.j) ∧ mass a f p ≤ 1/2

def sift (f : Groups) (P : Finset ℕ) (b N D z : ℕ) :=
  (ap b N D z).filter (fun i => ∀ p ∈ P, ¬ Hits p (b+i) (f p))

theorem stepCount {t : ℕ} {f : Groups} {a : ℕ → ℕ} {p D z : ℕ} {P : Finset ℕ}
    (h : Clean t a f p) (b N : ℕ) (w : Digit → ℕ)
    (inter : ∀ c ∈ f p, ∀ x, x ≡ w c [MOD D*scale (a p) p c] ↔
        x ≡ z [MOD D] ∧ c.hit p x) :
    ((sift f (insert p P) b N D z).card:ℝ) =
    ((sift f P b N D z).card:ℝ) -
      ∑ c ∈ f p, ((sift f P b N (D*scale (a p) p c) (w c)).card:ℝ) := by
  let A := sift f P b N D z
  let J := fun c => sift f P b N (D*scale (a p) p c) (w c)
  have mem : ∀ c ∈ f p, ∀ i, i ∈ J c ↔ i ∈ A ∧ c.hit p (b+i) := by
    intro c hc i
    simp only [J,A,sift,ap,mem_filter,inter c hc]
    tauto
  have dis : (↑(f p) : Set Digit).PairwiseDisjoint J := by
    intro c hc d hd ne
    apply disjoint_left.mpr
    intro i hi hj
    exact ne (level_unique (h.2.1 c hc).1 (h.2.1 d hd).1
      ((mem c hc i).mp hi).2 ((mem d hd i).mp hj).2)
  have sub : (f p).biUnion J ⊆ A := by
    intro i hi
    obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hi
    exact ((mem c hc i).mp hit).1
  have eq : sift f (insert p P) b N D z = A \ ((f p).biUnion J) := by
    ext i
    rw [mem_sdiff,mem_biUnion]
    have ex : (∃ c ∈ f p, i ∈ J c) ↔ i ∈ A ∧ Hits p (b+i) (f p) := by
      constructor
      · rintro ⟨c,hc,hj⟩
        have m := (mem c hc i).mp hj
        exact ⟨m.1,c,hc,m.2⟩
      · rintro ⟨hi,c,hc,he⟩
        exact ⟨c,hc,(mem c hc i).mpr ⟨hi,he⟩⟩
    rw [ex]
    simp only [A,sift,mem_filter,forall_mem_insert]
    tauto
  have cnt := card_sdiff_add_card_eq_card sub
  rw [← eq,card_biUnion dis] at cnt
  apply eq_sub_of_add_eq
  rw [← Nat.cast_sum,← Nat.cast_add]
  exact_mod_cast cnt

def lengthF (f : Groups) (P : Finset ℕ) : ℕ := ∑ p ∈ P, (f p).card
def main (a : ℕ → ℕ) (f : Groups) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - mass a f p)
def err (a : ℕ → ℕ) (f : Groups) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 4 * mass a f p)

theorem main_bounds {t : ℕ} {a : ℕ → ℕ} {f : Groups} {P : Finset ℕ}
    (h : ∀ p ∈ P, Clean t a f p) : 0 ≤ main a f P ∧ main a f P ≤ 1 := by
  have pos : ∀ p ∈ P, 0 ≤ 1 - mass a f p :=
    fun p hp => by linarith [(h p hp).2.2]
  exact ⟨prod_nonneg pos,prod_le_one₀ pos (fun p _ => sub_le_self _ (mass_nn ..))⟩

theorem err_large (a : ℕ → ℕ) (f : Groups) (P : Finset ℕ) : 1 ≤ err a f P :=
  one_le_prod₀ (fun p _ => by linarith [mass_nn a f p])

/-- The error recurrence. The branches at a visited prime have total weight
equal to the local excluded mass. Each branch consumes one error level. -/
theorem errorStep {ι : Type} {s : Finset ι} {k : ℕ} {x y u v Z : ℝ} {L : ℕ}
    {w g : ι → ℝ} (h :
      |x - Z * u| ≤ (1+(L:ℝ))^(k+1) + Z/4^(k+1)*v)
    (sub : ∀ c ∈ s, |g c - (Z * w c) * u| ≤
      (1+(L:ℝ))^k + (Z * w c)/4^k*v)
    (sum : ∑ c ∈ s, w c = y) :
    |(x - ∑ c ∈ s, g c) - Z*((1-y)*u)| ≤
    (1 + ((s.card + L : ℕ):ℝ))^(k+1) + Z/4^(k+1) * ((1+4*y)*v) := by
  have alg : (x - ∑ c ∈ s, g c) - Z*((1-y)*u) =
      (x - Z*u) - ∑ c ∈ s, (g c - Z*w c*u) := by
    rw [sum_sub_distrib,← sum_mul,← mul_sum,sum]
    ring
  have lhs : |∑ c ∈ s, (g c - Z*w c*u)| ≤
      s.card * (1+(L:ℝ))^k + Z*y/4^k*v := by
    apply le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum sub).trans_eq _)
    simp only [div_eq_mul_inv]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_mul,← mul_sum,sum]
  have fac : (1+(L:ℝ))^(k+1) + (s.card:ℝ)*(1+(L:ℝ))^k ≤
      (1+((s.card + L : ℕ):ℝ))^(k+1) := by
    push_cast
    rw [pow_succ, pow_succ]
    calc
      _ = (1+(L:ℝ))^k*(1+((s.card:ℝ)+L)) := by ring
      _ ≤ _ := by gcongr;linarith
  rw [alg]
  apply (abs_sub ..).trans
  apply (add_le_add h lhs).trans
  calc
    _ = ((1+(L:ℝ))^(k+1) + (s.card:ℝ)*(1+(L:ℝ))^k) +
      Z/4^(k+1)*((1+4*y)*v) := by rw [pow_succ (4:ℝ)];ring
    _ ≤ _ := by gcongr

/-- Truncated disjoint-group sieve in a finite interval, with no random
independence assumption. The parameter k can be chosen after seeing the groups. -/
theorem sieveBound (b N : ℕ) {t : ℕ} {a : ℕ → ℕ} {f : Groups}
    (P : Finset ℕ) (clean : ∀ p ∈ P, Clean t a f p)
    (k D z : ℕ) (r : Ready t a P D z) :
    |((sift f P b N D z).card:ℝ) - (N/(D:ℝ))*main a f P| ≤
       (1+(lengthF f P:ℝ))^k + (N/(D:ℝ))/4^k*err a f P := by
  induction P using Finset.induction_on generalizing k D z with
  | empty =>
    have bound : |((ap b N D z).card:ℝ) - N/(D:ℝ)| ≤ 1 := by
      obtain ⟨l,h⟩ := apBounds b N D z r.1
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [sift,notMem_empty,false_implies,implies_true,filter_true,
      main,err,prod_empty,lengthF,sum_empty,Nat.cast_zero,add_zero,one_pow,mul_one]
    exact bound.trans (le_add_of_nonneg_right (by positivity))
  | @insert p P fresh ih =>
    have small : ∀ q ∈ P, Clean t a f q := fun q hq => clean q (mem_insert_of_mem hq)
    have h := clean p (mem_insert_self ..)
    have base : Ready t a P D z := ⟨r.1,fun q hq => r.2 q (mem_insert_of_mem hq)⟩
    cases k with
    | zero =>
      have le := card_le_card (show sift f (insert p P) b N D z ⊆ ap b N D z from filter_subset ..)
      have x : ((sift f (insert p P) b N D z).card:ℝ) ≤ N/(D:ℝ)+1 :=
        (Nat.cast_le.mpr le).trans (apBounds b N D z r.1).2
      have y := Nat.cast_nonneg (α:=ℝ) (sift f (insert p P) b N D z).card
      have nn : 0 ≤ N/(D:ℝ) := by positivity
      obtain ⟨u,v⟩ := main_bounds clean
      have l := mul_nonneg nn u
      have h1 := mul_le_of_le_one_right nn v
      have h2 := le_mul_of_one_le_right nn (err_large a f (insert p P))
      simp only [pow_zero,div_one]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    | succ k =>
      have split : ∀ c ∈ f p, ∃ w, Ready t a P (D*scale (a p) p c) w ∧
          ∀ x, x ≡ w [MOD D*scale (a p) p c] ↔ x ≡ z [MOD D] ∧ c.hit p x :=
        fun c hc => refine_ap h.1 fresh (fun q hq => (small q hq).1) r
          (h.2.1 c hc).1 (h.2.1 c hc).2
      let w := fun c => if hc : c ∈ f p then (split c hc).choose else 0
      have ready : ∀ c ∈ f p, Ready t a P (D*scale (a p) p c) (w c) := by
        intro c hc
        simpa only [w,hc,dite_true] using (split c hc).choose_spec.1
      have inter : ∀ c ∈ f p, ∀ x,
          x ≡ w c [MOD D*scale (a p) p c] ↔ x ≡ z [MOD D] ∧ c.hit p x := by
        intro c hc
        simpa only [w,hc,dite_true] using (split c hc).choose_spec.2
      let G := fun c => ((sift f P b N (D*scale (a p) p c) (w c)).card:ℝ)
      have sub : ∀ c ∈ f p, |G c - (N/(D:ℝ) * weight (a p) p c) * main a f P| ≤
          (1+(lengthF f P:ℝ))^k + (N/(D:ℝ) * weight (a p) p c)/4^k * err a f P := by
        intro c hc
        have hh := ih small k _ _ (ready c hc)
        have eq : (N:ℝ) / ↑(D*scale (a p) p c) = (N:ℝ)/D * weight (a p) p c := by
          rw [Nat.cast_mul]; unfold weight; ring
        rw [eq] at hh
        exact hh
      rw [stepCount (P:=P) h b N w inter,
        show main a f (insert p P) = (1-mass a f p)*main a f P from prod_insert fresh,
        show err a f (insert p P) = (1+4*mass a f p)*err a f P from prod_insert fresh,
        show lengthF f (insert p P) = (f p).card+lengthF f P from sum_insert fresh]
      exact errorStep (ih small (k+1) D z base) sub rfl

end
end WeightedGap
