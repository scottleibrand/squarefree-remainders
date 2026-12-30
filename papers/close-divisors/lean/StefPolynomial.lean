import StefBoxes
import StefFlow

/-! Compare a finite multiaffine polynomial with the no-arrival value.
The slope at an interval endpoint is the right slope. No point-process
construction or count cutoff is involved. -/
namespace StefPrime.Compare
open Real Filter Topology Finset
noncomputable section

abbrev Grid := ℕ → ℝ

def Cells (L : ℝ) (R : Finset ℕ) (a b : Grid) :=
  (∀ i ∈ R, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L) ∧
  (∀ i ∈ R, ∀ j ∈ R, i < j → b i ≤ a j)

variable {L : ℝ} {R : Finset ℕ} {a b : Grid} {F : Family}

lemma Cells.sub {U : Finset ℕ} (c : Cells L R a b) (h : U ⊆ R) : Cells L U a b :=
  ⟨fun i hi => c.1 i (h hi),fun i hi j hj => c.2 i (h hi) j (h hj)⟩

lemma Cells.total (c : Cells L R a b) (m : ℝ) (ml : m ≤ L)
    (lo : ∀ i ∈ R, m ≤ a i) : ∑ i ∈ R, (b i - a i) ≤ L - m := by
  induction R using Finset.induction_on_min generalizing m with
  | empty => simpa using ml
  | insert i R lt ih =>
    rw [sum_insert (show i ∉ R from fun h => lt_irrefl _ (lt i h))]
    have h := mem_insert_self i R
    have step := ih (c.sub (subset_insert _ _)) (b i) (c.1 i h).2.2
      fun j hj => c.2 i h j (mem_insert_of_mem hj) (lt j hj)
    linarith only [step,lo i h]

def cell (a b : Grid) (i : ℕ) (s : ℝ) := (b i-a i)*min (b i)⁻¹ (exp (-s))
def speed (a b : Grid) (s : ℝ) (i : ℕ) :=
  if exp (-s) ≤ (b i)⁻¹ then (b i-a i)*exp (-s) else 0

def poly (a b : Grid) (F : Family) (s : ℝ) := ∑ S ∈ F, ∏ i ∈ S, cell a b i s
def child (F : Family) (i : ℕ) :=
  (F.filter fun S => i ∈ S).image fun S => S.erase i

lemma cell_nn (c : Cells L R a b) {i : ℕ} (h : i ∈ R) (s : ℝ) : 0 ≤ cell a b i s := by
  obtain ⟨u,v,_⟩ := c.1 i h
  exact mul_nonneg (sub_nonneg.mpr v.le) (le_min
    (inv_nonneg.mpr (by linarith)) (exp_pos _).le)

lemma poly_nn (c : Cells L R a b) (h : ∀ S ∈ F, S ⊆ R) (s : ℝ) : 0 ≤ poly a b F s :=
  sum_nonneg fun S hs => prod_nonneg fun _ hi => cell_nn c (h S hs hi) s

lemma poly_zero (c : Cells L R a b) (h : ∀ S ∈ F, S ⊆ R) :
    poly a b F 0 = ∑ S ∈ F, ∏ i ∈ S, (b i-a i)/b i := by
  apply sum_congr rfl
  intro S hs
  apply prod_congr rfl
  intro i hi
  have x := c.1 i (h _ hs hi)
  simp [cell,min_eq_left (inv_le_one_of_one_le₀ (x.1.trans x.2.1.le)),div_eq_mul_inv]

lemma poly_end (c : Cells L R a b) (h : ∀ S ∈ F, S ⊆ R) (hl : 1 ≤ L) :
    poly a b F (log L) ≤ exp 1 := by
  have lp := zero_lt_one.trans_le hl
  have total : ∑ i ∈ R, cell a b i (log L) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ R, (b i - a i)*L⁻¹ := by
        apply sum_le_sum
        intro i hi
        unfold cell
        rw [exp_neg,exp_log lp]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (c.1 i hi).2.1.le)
      _ ≤ 1 := by
        rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ lp]
        linarith only [c.total 1 hl (fun i hi => (c.1 i hi).1)]
  calc
    _ ≤ ∑ S ∈ R.powerset, ∏ i ∈ S, cell a b i (log L) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hs => mem_powerset.mpr (h _ hs))
        fun _ hs _ => prod_nonneg fun _ hi => cell_nn c (mem_powerset.mp hs hi) _
    _ = ∏ i ∈ R, (1 + cell a b i (log L)) := (prod_one_add _).symm
    _ ≤ ∏ i ∈ R, exp (cell a b i (log L)) :=
      prod_le_prod₀ (fun i hi => add_nonneg zero_le_one (cell_nn c hi _))
        (fun i _ => by rw [add_comm];exact add_one_le_exp _)
    _ ≤ _ := by rw [← exp_sum];exact exp_le_exp.mpr total

lemma flow (a b : Grid) (i : ℕ) (s : ℝ) :
    HasDerivWithinAt (cell a b i) (-speed a b s i) (Set.Ici s) s := by
  unfold speed
  split_ifs with h
  · have e : HasDerivAt (fun u : ℝ => (b i-a i)*exp (-u)) (-(b i-a i)*exp (-s)) s := by
      convert ((hasDerivAt_id' s).neg.exp.const_mul (b i-a i)) using 1
      simp only [Pi.neg_apply]
      ring
    rw [neg_mul] at e
    apply e.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact congrArg (fun v => (b i-a i)*v)
        (min_eq_right ((exp_le_exp.mpr (neg_le_neg (show s ≤ t from ht))).trans h))
    · exact congrArg (fun v => (b i-a i)*v) (min_eq_right h)
  · rw [neg_zero]
    have l := lt_of_not_ge h
    apply (hasDerivAt_const s ((b i-a i)*(b i)⁻¹)).hasDerivWithinAt.congr_of_eventuallyEq
    · have k : Continuous (fun t : ℝ => exp (-t)) := by fun_prop
      filter_upwards [((k.tendsto s).eventually (lt_mem_nhds l)).filter_mono
        nhdsWithin_le_nhds] with t ht
      exact congrArg (fun v => (b i-a i)*v) (min_eq_left (le_of_lt ht))
    · exact congrArg (fun v => (b i-a i)*v) (min_eq_left l.le)

lemma poly_cont (a b : Grid) (F : Family) : Continuous (poly a b F) := by
  unfold poly cell
  fun_prop

lemma derivative (a b : Grid) (F : Family) (R : Finset ℕ) (h : ∀ S ∈ F, S ⊆ R) (s : ℝ) :
    HasDerivWithinAt (poly a b F)
      (-(∑ i ∈ R, speed a b s i * poly a b (child F i) s)) (Set.Ici s) s := by
  have hp := HasDerivWithinAt.fun_sum (u:=F) fun S _ =>
    HasDerivWithinAt.fun_finsetProd (u:=S) fun i _ => flow a b i s
  refine hp.congr_deriv ?_
  simp only [smul_eq_mul,mul_neg,sum_neg_distrib]
  congr 1
  have step (S : Finset ℕ) (hs : S ∈ F) :
      (∑ i ∈ S, (∏ j ∈ S.erase i, cell a b j s) * speed a b s i) =
        ∑ i ∈ R, if i ∈ S then speed a b s i * (∏ j ∈ S.erase i, cell a b j s) else 0 := by
    rw [← sum_subset (h _ hs) (f:=fun i => if i ∈ S then
        speed a b s i * (∏ j ∈ S.erase i, cell a b j s) else 0) (fun i _ hi => ite_eq_right hi)]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left hi,mul_comm]
  rw [sum_congr rfl step,sum_comm]
  apply sum_congr rfl
  intro i _
  have inj : Set.InjOn (fun S : Finset ℕ => S.erase i) ↑(F.filter fun S => i ∈ S) := by
    intro U hu T ht eq
    exact (insert_erase (mem_filter.mp hu).2).symm.trans
      ((congrArg (insert i) eq).trans (insert_erase (mem_filter.mp ht).2))
  simp only [poly,child,sum_image inj,mul_sum,sum_filter,mul_ite,mul_zero]
end
end StefPrime.Compare
#print axioms StefPrime.Compare.derivative
#print axioms StefPrime.Compare.poly_end
