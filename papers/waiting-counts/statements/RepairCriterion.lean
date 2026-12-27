import RepairCoarse

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap
variable {γ ε : ℝ}
open ShiftGap.Price
variable {β : ℝ}

lemma to_decay (h : 1/2 < β) (g : localBound β) :
    Price.decay (1-β) := by
  obtain ⟨C,cp,cl⟩ := g
  refine ⟨4*(C+6),by positivity,?_⟩
  filter_upwards [cl,necessary_band h] with L c w
  have b := mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) L) (Early.positive (L+1)).le
  have sp := size_pos L β
  rw [size_sub,div_div_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold rate at w
  linarith only [b,c,w]

lemma to_count (v : Defect.SquareCap) (h : 1/2 < β) (g : Price.decay (1-β)) :
    localBound β := by
  obtain ⟨C,cp,cl⟩ := g
  refine ⟨2*C+2*2^β,by positivity,?_⟩
  filter_upwards [cl,sufficient_band v h] with L c w
  have b := mul_le_mul_of_nonneg_left (Price.decrement L) (by positivity : (0:ℝ) ≤ 2^L)
  have sp := size_pos L β
  rw [size_sub,div_div_eq_mul_div,le_div_iff₀ (by positivity)] at c
  unfold rate at w
  linarith only [b,c,w]

theorem necessary (h : 1/2 < β) (g : globalCount Far.failure β) : Price.decay (1-β) :=
  to_decay h ((Price.global_iff (by linarith : 0 < β)).mp g)

theorem criterion (v : Defect.SquareCap) (h : 1/2 < β) :
    globalCount Far.failure β ↔ Price.decay (1-β) :=
  (Price.global_iff (by linarith : 0 < β)).trans ⟨to_decay h,to_count v h⟩

/-- Every δ < 1/2 must be an admissible waiting exponent if all
sufficiently large odd integers are represented. Unconditional implication. -/
theorem last (all : ∀ᶠ x : ℕ in atTop, Odd x → ∃ e : ℕ, 2^e < x ∧ Squarefree (x-2^e))
    (h : γ < 1/2) : Price.decay γ := by
  suffices localBound (1-γ) by
    simpa only [sub_sub_cancel] using to_decay (by linarith : 1/2 < 1-γ) this
  obtain ⟨Z,ok⟩ := eventually_atTop.mp all
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop Z] with L big
  have zero : exceptions L (2^(L+1)) = 0 := by
    unfold exceptions
    apply card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x m
    obtain ⟨s,odd,no⟩ := mem_filter.mp m
    have l := (mem_Ioc.mp s).1
    have z := Nat.lt_two_pow_self (n:=L)
    obtain ⟨e,legal,success⟩ := ok x (by omega) odd
    exact no e legal success
  rw [zero,Nat.cast_zero,one_mul]
  exact (size_pos ..).le

#print axioms necessary
#print axioms criterion
#print axioms last
end
end Repair
