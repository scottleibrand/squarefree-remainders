import JointPrefix

/-! If at least a fraction 1/c of the slots remain free, the loss from
asking for a disjoint suffix costs at most c^j. This is a constant, since
the length j was fixed before the required tolerance. -/
namespace JointCounts
open Finset Spread Representation
open PowerCounts (volume frequent)
open scoped Classical
noncomputable section
variable {H c B r j k n : ℕ} {η δ : ℝ}

lemma split_volume (H r j : ℕ) :
    PowerCounts.volume H (r+j) = PowerCounts.volume H r * PowerCounts.volume (H-r) j := by
  unfold PowerCounts.volume
  rw [← Nat.cast_mul]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.descFactorial_succ,Nat.descFactorial_succ,ih,Nat.sub_sub,mul_left_comm]

lemma amplification (room : H ≤ c*(H-(r+j))) :
    PowerCounts.volume H r*(H:ℝ)^j ≤ (c:ℝ)^j * PowerCounts.volume H (r+j) := by
  have bound : H ≤ c*(H-r+1-j) :=
    room.trans (Nat.mul_le_mul_left _ (by omega))
  have p : H^j ≤ c^j*(H-r).descFactorial j := by
    have h := Nat.pow_le_pow_left bound j
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..))
  rw [split_volume,mul_left_comm ((c:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left (by unfold PowerCounts.volume;exact_mod_cast p)
    (PowerCounts.volume_nonneg ..)

theorem all_losses (dp : 0 < δ) (odd : Odd n) (eq : Nat.log 2 n = H)
    (enough : j ≤ k) (kh : k ≤ H) (room : H ≤ c*(H-k))
    (few : ¬ frequent (atypical B j δ) δ n) :
    ((BinaryLayer.omitted B H k n).card:ℝ) ≤
      (2*δ*(c:ℝ)^j) * H.choose k := by
  let r := k-j
  have split : r+j=k := Nat.sub_add_cancel enough
  have fr := sum_loss dp odd eq (show r ≤ H by omega) few
  have bill := amplification (r:=r) (j:=j) (c:=c) (H:=H) (by rwa [split])
  rw [split] at fr bill
  have t := (many_orders B H k n).trans
    (fr.trans (mul_le_mul_of_nonneg_left bill (by positivity)))
  unfold PowerCounts.volume at t
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at t
  apply le_of_mul_le_mul_left _ (show 0 < (k.factorial:ℝ) by positivity)
  exact t.trans_eq (by ring)

theorem transfer (c : ℕ) (cp : 0 < c) (ep : 0 < η) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ K : ℕ, 0 < K ∧ ∃ E : ℕ → Prop, negligible E ∧
      ∀ n : ℕ, Odd n → ¬ E n → ∀ k ≥ K, let H := Nat.log 2 n
        k ≤ H → H ≤ c*(H-k) → ((BinaryLayer.omitted B H k n).card:ℝ) ≤ η*H.choose k := by
  obtain ⟨j,jp,f⟩ := fixed_suffix
  let δ := η/(2*(c:ℝ)^j)
  have dp : 0 < δ := by unfold δ;positivity
  have eq : 2*δ*(c:ℝ)^j=η := by unfold δ;field_simp
  obtain ⟨D,h⟩ := f δ dp
  refine ⟨D,fun B big => ⟨j,jp,frequent (atypical B j δ) δ,PowerCounts.sparse (h B big) dp,?_⟩⟩
  intro n odd few k lo H kh room
  have e := all_losses dp odd (show Nat.log 2 n = H from rfl) lo kh room few
  rwa [eq] at e

#print axioms transfer
end
end JointCounts
