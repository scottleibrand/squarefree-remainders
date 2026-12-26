import RangeStatement
import JointConclusion
import WeightConclusion

namespace RangeStatement
open Real Finset BinaryLayer JointStatement PowerStatement
open scoped Classical
noncomputable section

def sample (m i : ℕ) := 2^(m+3)+2*i+1

lemma dyadic {m i : ℕ} (lt : i < 2^m) :
    Odd (sample m i) ∧ H (sample m i) = m+3 ∧ sample m i < 2^(m+4) := by
  have up : sample m i < 2^(m+4) := by
    rw [sample,pow_add,pow_add]
    omega
  refine ⟨?_,Nat.log_eq_of_pow_le_of_lt_pow (by unfold sample;omega) up,up⟩
  rw [sample,Nat.odd_iff,pow_add]
  omega

lemma singleton {m i : ℕ} (lt : i < 2^m) :
    viable (m+3) (m+2) (sample m i) = {slots (m+2)} := by
  ext s
  rw [mem_singleton,viable,mem_filter,layer_mem]
  constructor
  · rintro ⟨⟨h,len⟩,l⟩
    have missing : (slots (m+3) \ s).card = 1 := by
      rw [card_sdiff_of_subset h,slots_card,len]
      omega
    obtain ⟨a,eq⟩ := card_eq_one.mp missing
    have out : a ∉ s := (mem_sdiff.mp (eq.symm ▸ mem_singleton_self a :
      a ∈ slots (m+3) \ s)).2
    have size := WeightCounts.whole (m+3)
    have lim := (WeightCounts.full_info (m+3)).1
    have v : value (slots (m+3) \ s) + value s = value (slots (m+3)) := sum_sdiff h
    rw [eq,show value {a}=2^a by simp [value]] at v
    have hi : a = m+3 := by
      have le := (slots_mem.mp (mem_sdiff.mp (show a ∈ slots (m+3) \ s by rw [eq];simp)).1).2
      by_contra! ne
      have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : a ≤ m+2)
      rw [pow_add] at p
      rw [sample,pow_add] at l
      rw [show m+3+1=m+4 by omega,pow_add] at lim
      omega
    rw [hi] at out
    exact eq_of_subset_of_card_le (lower_slots h out) (by rw [slots_card,len])
  rintro rfl
  exact ⟨⟨slots_mono (by omega),slots_card _⟩,(small_value (Subset.refl _)).trans_le
    (show 2^(m+3) ≤ sample m i by unfold sample;omega)⟩

lemma endpoint (m i : ℕ) (lt : i < 2^m) :
    H (sample m i) = m+3 ∧ D (m+2) (sample m i) = 1 ∧
    1/10 < |fraction (m+2) (sample m i) - 8/π^2| := by
  obtain ⟨odd,h,_⟩ := dyadic lt
  have one : (viable (H (sample m i)) (m+2) (sample m i)).card = 1 := by
    rw [h,singleton lt,card_singleton]
  have d : D (m+2) (sample m i) = 1 := by
    rw [D,H,LayerStatement.elig_eq,possible_count odd]
    exact one
  have w : U (m+2) (sample m i) ≤ 1 := by
    rw [same,LayerStatement.wins_eq]
    exact (card_filter_le ..).trans one.le
  refine ⟨h,d,?_⟩
  have lo : (1:ℝ)/10 < 8/π^2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [pi_gt_three,pi_lt_four]
  have hi : (8:ℝ)/π^2 < 9/10 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  rw [fraction,d,Nat.cast_one,div_one]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp w with z|z
  · rw [z,Nat.cast_zero,zero_sub,abs_neg,abs_of_pos (by positivity)]
    exact lo
  rw [z,Nat.cast_one]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

#print axioms endpoint
end
end RangeStatement
