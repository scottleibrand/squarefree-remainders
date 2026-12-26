import SlopeSharpBound
import JointConclusion

/-! A single power selects the singleton {1+i}. For odd n the admissible
denominator is exactly the count of positive powers strictly below n.
Thus an arithmetic progression with a small one-power success proportion
excludes every larger simultaneous threshold as well. -/
namespace Slope
open Finset Filter ShiftGap.Envelope ShiftGap.Rankin ShiftGap.Orders
open BinaryLayer PowerStatement JointStatement

private def pick (i : ℕ) : Finset ℕ := {1+i}

private lemma pick_inj : Function.Injective pick := by
  intro i j e
  simpa [pick] using e

private lemma singles (n : ℕ) :
    viable (H n) 1 n = (range (length n)).image pick := by
  ext s
  rw [viable,mem_filter,layer_mem,mem_image]
  constructor
  · rintro ⟨⟨sub,sz⟩,lt⟩
    obtain ⟨e,rfl⟩ := card_eq_one.mp sz
    have ep := (slots_mem.mp (sub (mem_singleton_self e))).1
    have eq : 1+(e-1) = e := by omega
    refine ⟨e-1,mem_range.mpr (legal_iff.mpr ?_),by rw [pick,eq]⟩
    rw [eq]
    simpa [value] using lt
  · rintro ⟨i,hi,rfl⟩
    have lt := legal (mem_range.mp hi)
    have le := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) lt.le
    refine ⟨⟨singleton_subset_iff.mpr (slots_mem.mpr ⟨by omega,le⟩),card_singleton _⟩,?_⟩
    simpa [value,pick] using lt

theorem single_fraction {n : ℕ} (odd : Odd n) :
    JointStatement.fraction 1 n = ((successes n).card:ℝ) / length n := by
  have den : D 1 n = length n := by
    rw [D,H,LayerStatement.elig_eq,possible_count odd,← H,singles,
      card_image_of_injective _ pick_inj,card_range]
  have num : U 1 n = (successes n).card := by
    rw [JointStatement.same,LayerStatement.wins_eq,BinaryLayer.good,singles,filter_image,
      card_image_of_injective _ pick_inj]
    simp [pick,value,successes]
  rw [JointStatement.fraction,num,den]

theorem above {a : ℝ} (lt : θ < a) :
    ∃ D b : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] →
      Odd n ∧ 3 ≤ H n ∧ JointStatement.fraction 1 n < a := by
  obtain ⟨η,lo,hi⟩ := exists_between lt
  obtain ⟨D,b,pos,ev⟩ := above_threshold lo
  refine ⟨D,b,pos,?_⟩
  filter_upwards [ev,eventually_ge_atTop 9] with n win big h
  obtain ⟨odd,bound⟩ := win h
  refine ⟨odd,Nat.le_log_of_pow_le (by decide) (show 2^3 ≤ n by omega),?_⟩
  have p : 0 < length n := (legal_iff (i:=0)).mpr (by norm_num;omega)
  rw [single_fraction odd]
  exact lt_of_le_of_lt ((div_le_iff₀ (by exact_mod_cast p : 0 < (length n:ℝ))).mpr
    (by rw [mul_comm];exact bound)) hi

#print axioms single_fraction
#print axioms above

end Slope
