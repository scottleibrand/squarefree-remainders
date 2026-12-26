import JointConclusion
import WeightBits

/-! Two embeddings of one moving exponent into a layer of a prescribed weight.
All chosen exponents lie strictly below the top available power. -/
namespace Probe
open Finset BinaryLayer
open PowerStatement (H U)
noncomputable section
variable {n W k e L : ℕ}

def lowBase (W k : ℕ) := value (Ioc W (W+k-1))
def highBase (k : ℕ) := value (Ioc 0 (k+1))
def lowShift (W k e : ℕ) := lowBase W k + 2^e
def highShift (k e : ℕ) := highBase k - 2^e

lemma low_even (W k : ℕ) : Even (lowBase W k) := by
  apply even_value _ (H:=W+k-1)
  intro i hi
  obtain ⟨l,r⟩ := mem_Ioc.mp hi
  exact slots_mem.mpr ⟨by omega,r⟩

lemma high_even (k : ℕ) : Even (highBase k) :=
  even_value (slots (k+1)) (Subset.refl _)

lemma low_formula (W : ℕ) (pos : 1 ≤ k) : lowBase W k = 2^(W+k) - 2^(W+1) := by
  have sub := slots_mono (show W ≤ W+k-1 by omega)
  have diff : slots (W+k-1) \ slots W = Ioc W (W+k-1) := by
    ext i
    rw [mem_sdiff,slots_mem,slots_mem,mem_Ioc]
    omega
  have eq : lowBase W k + value (slots W) = value (slots (W+k-1)) := by
    rw [lowBase,← diff]
    exact sum_sdiff sub
  have a := WeightCounts.whole W
  have b := WeightCounts.whole (W+k-1)
  have c := (WeightCounts.full_info W).1
  have d := (WeightCounts.full_info (W+k-1)).1
  rw [show W+k-1+1 = W+k by omega] at d
  omega

lemma high_formula (k : ℕ) : highBase k = 2^(k+2) - 2 := by
  change value (slots (k+1)) = 2^(k+1+1) - 2
  have a := WeightCounts.whole (k+1)
  have b := (WeightCounts.full_info (k+1)).1
  omega

lemma high_sum (wide : W ≤ k+1) (he : e ∈ Ioc 0 W) :
    2^e + value ((slots (k+1)).erase e) = highBase k :=
  add_sum_erase _ _ (slots_mono wide he)

lemma high_le (wide : W ≤ k+1) (he : e ∈ Ioc 0 W) : 2^e ≤ highBase k :=
  (Nat.le_add_right _ _).trans_eq (high_sum wide he)

/-- Keep k−1 fixed powers above the W moving slots. -/
lemma low_shape (pos : 1 ≤ k) (fit : W+k ≤ L) (he : e ∈ Ioc 0 W) :
    ∃ s ∈ layer (L-1) k, value s = lowShift W k e := by
  have out : e ∉ Ioc W (W+k-1) := fun h => (mem_Ioc.mp h).1.not_ge (mem_Ioc.mp he).2
  refine ⟨insert e (Ioc W (W+k-1)),layer_mem.mpr ⟨?_,?_⟩,?_⟩
  · refine insert_subset (slots_mono (show W ≤ L-1 by omega) he) ?_
    intro i hi
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    exact slots_mem.mpr ⟨by omega,by omega⟩
  · rw [card_insert_of_notMem out,Nat.card_Ioc]
    omega
  rw [value,sum_insert out,lowShift,add_comm]
  rfl

/-- Start with k+1 powers and delete the moving slot. -/
lemma high_shape (wide : W ≤ k+1) (fit : k+2 ≤ L) (he : e ∈ Ioc 0 W) :
    ∃ s ∈ layer (L-1) k, value s = highShift k e := by
  have m := slots_mono wide he
  refine ⟨(slots (k+1)).erase e,layer_mem.mpr ⟨?_,?_⟩,?_⟩
  · exact (erase_subset ..).trans (slots_mono (by omega))
  · rw [card_erase_of_mem m,slots_card]
    omega
  rw [highShift,← high_sum wide he,Nat.add_sub_cancel_left]

lemma below {y : ℕ} (lp : 0 < L) (shape : ∃ s ∈ layer (L-1) k, value s = y) :
    y < 2^L ∧ Even y := by
  obtain ⟨s,m,rfl⟩ := shape
  have sub := (layer_mem.mp m).1
  have a := (WeightCounts.complement sub).1
  have b := (WeightCounts.full_info (L-1)).1
  rw [Nat.sub_add_cancel lp] at b
  exact ⟨by omega,even_value s sub⟩

lemma low_info (pos : 1 ≤ k) (fit : W+k ≤ L) (he : e ∈ Ioc 0 W) :
    lowShift W k e < 2^L ∧ Even (lowShift W k e) :=
  below (by omega) (low_shape pos fit he)

lemma high_info (wide : W ≤ k+1) (fit : k+2 ≤ L) (he : e ∈ Ioc 0 W) :
    highShift k e < 2^L ∧ Even (highShift k e) :=
  below (by omega) (high_shape wide fit he)

lemma failed {y : ℕ} (odd : Odd n) (zero : U k n = 0)
    (shape : ∃ s ∈ layer (H n-1) k, value s = y) (lt : y < 2^(H n)) :
    ¬ Squarefree (n-y) := by
  obtain ⟨s,m,rfl⟩ := shape
  obtain ⟨sub,len⟩ := layer_mem.mp m
  have trial : s ∈ viable (H n) k n := mem_filter.mpr
    ⟨layer_mem.mpr ⟨sub.trans (slots_mono (Nat.sub_le ..)),len⟩,
      lt.trans_le (Nat.pow_log_le_self 2 odd.pos.ne')⟩
  intro sf
  have hit : (good (H n) k n).Nonempty := ⟨s,mem_filter.mpr ⟨trial,sf⟩⟩
  rw [JointStatement.same,LayerStatement.wins_eq] at zero
  exact (card_pos.mpr hit).ne' zero

theorem low_failure (odd : Odd n) (pos : 1 ≤ k) (fit : W+k ≤ H n)
    (zero : U k n = 0) (he : e ∈ Ioc 0 W) : ¬ Squarefree (n-lowShift W k e) :=
  failed odd zero (low_shape pos fit he) (low_info pos fit he).1

theorem high_failure (odd : Odd n) (wide : W ≤ k+1) (fit : k+2 ≤ H n)
    (zero : U k n = 0) (he : e ∈ Ioc 0 W) : ¬ Squarefree (n-highShift k e) :=
  failed odd zero (high_shape wide fit he) (high_info wide fit he).1

#print axioms low_even
#print axioms high_even
#print axioms low_formula
#print axioms high_formula
#print axioms high_le
#print axioms low_info
#print axioms high_info
#print axioms low_failure
#print axioms high_failure

end
end Probe
