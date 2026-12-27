import BoxLaw
/-! Convexity on one coordinate. No independence within a layer is used. -/
namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section
variable {I X : Type}

lemma inc {a b t : ℝ} (h : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) (k : ℕ) :
    (a + t)^k - a^k ≤ (b + t)^k - b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have z := mul_le_mul ih hab h
      (sub_nonneg.mpr (pow_le_pow_left₀ (h.trans hab) (by linarith : b ≤ b+t) k))
    have w := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg h ht) (add_le_add_left hab t) k) ht
    simp only [pow_succ]
    linarith

theorem block (L : Law X) {f : X → ℝ} {z u : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ z)
    (hz : 0 ≤ z) (k : ℕ) (S : Finset I) (J : I → X → Prop) (w : I → ℝ)
    (nn : ∀ i ∈ S, 0 ≤ w i) (rate : ∀ i ∈ S, L.prob (J i) ≤ u) :
    L.E (fun x => (f x + ∑ i ∈ S, w i * flag (J i x))^k) ≤
      L.E (fun x => (f x)^k) + u*((z + ∑ i ∈ S, w i)^k - z^k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S no ih =>
    have h := nn i (mem_insert_self ..)
    have ng (j) (hj : j ∈ S) := nn j (mem_insert_of_mem hj)
    have t := ih ng (fun j hj => rate _ (mem_insert_of_mem hj))
    let a := fun x => f x + ∑ j ∈ S, w j * flag (J j x)
    let b := z + ∑ j ∈ S, w j
    have zb : 0 ≤ b := add_nonneg hz (sum_nonneg ng)
    let R := (b + w i)^k - b^k
    have nr : 0 ≤ R := sub_nonneg.mpr
      (pow_le_pow_left₀ zb (le_add_of_nonneg_right h) k)
    have pt (x : X) :
        (f x + ∑ j ∈ insert i S, w j * flag (J j x))^k ≤
          (a x)^k + R * flag (J i x) := by
      have an : 0 ≤ a x := add_nonneg (hf x).1
        (sum_nonneg fun j hj => mul_nonneg (ng j hj) (flag_nonneg _))
      have ab : a x ≤ b := add_le_add (hf x).2 (sum_le_sum fun j hj =>
        mul_le_of_le_one_right (ng j hj) (flag_le _))
      rw [sum_insert no, add_left_comm, add_comm (w i * _)]
      by_cases e : J i x
      · rw [flag_yes e,mul_one,mul_one]
        have y := inc an ab h k
        exact sub_le_iff_le_add'.mp y
      rw [flag_no e,mul_zero,mul_zero]
      simp [a]
    have lift := L.mono pt
    rw [L.add,L.scale] at lift
    have r := mul_le_mul_of_nonneg_left (rate i (mem_insert_self ..)) nr
    unfold Law.prob at r
    rw [sum_insert no,add_left_comm z,add_comm (w i)]
    dsimp [R,b,a] at lift r
    linarith

#print axioms block
end
end Protected.Moment
