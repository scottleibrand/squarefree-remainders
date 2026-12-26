import SpreadFinal

/-! A number with few representations incurs the one-power exceptional
condition at many different shifts. Averaging keeps the same exponent. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders ShiftGap.Rankin PairBound
open MultipleQuestion (rich)
open scoped Classical
noncomputable section

variable {n L r m B X : ℕ} {A : Finset ℕ} {α D : ℝ}
def budget (m : ℕ) := 4*width m
def density (m : ℕ) := 1/(16*(budget m:ℝ)^(m+1))
def scarce (m : ℕ) (n : ℕ) := Odd n ∧ ¬rich (m+1) (m+1) (density m) n

lemma width_pos (m : ℕ) : 0 < width m := by unfold width;positivity
lemma budget_pos (m : ℕ) : 0 < budget m := Nat.mul_pos (by decide) (width_pos _)
lemma density_pos (m : ℕ) : 0 < density m := by
  have := budget_pos m
  unfold density;positivity

lemma quota (le : n ≤ 2^(budget m*L)) :
    density m * (Nat.log 2 n:ℝ)^(m+1) ≤ (L:ℝ)^m/16 * L := by
  have lt : Nat.log 2 n ≤ budget m * L := by
    apply (Nat.log_mono_right le).trans
    rw [Nat.log_pow (by decide : 1 < 2)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show (Nat.log 2 n:ℝ) ≤ (budget m:ℝ)*L by exact_mod_cast lt) (m+1)) (density_pos m).le).trans
  rw [density,mul_pow]
  have := budget_pos m
  exact le_of_eq (by field_simp;ring)

theorem cost_of_scarce (plan : Plan r m B) (len : 2*m*B ≤ L)
    (big : 2^(32*budget m) ≤ L) (large : 2^(width m*L) < n)
    (le : n ≤ 2^(budget m*L)) (few : scarce m n) :
    (L:ℝ)^m/16 ≤ ∑ w ∈ box L m, flag (rare (n-value w)) := by
  have lp : 1 ≤ L := (Nat.one_le_pow _ _ (by decide)).trans big
  have sub : clear L m n ⊆ box L m := filter_subset ..
  have poss := plenty plan len (budget_pos _) big le
    (fun _ hw => (room lp large hw).1.le)
  let U := (clear L m n).filter (fun w => ¬rare (n-value w))
  let V := (box L m).filter (fun w => rare (n-value w))
  have split : clear L m n ⊆ U ∪ V := by
    intro w hw
    by_cases bad : rare (n-value w)
    · exact mem_union_right _ (mem_filter.mpr ⟨sub hw,bad⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hw,bad⟩)
  have count : size (clear L m n) ≤ size U + size V := by
    unfold size
    exact_mod_cast (card_le_card split).trans (card_union_le ..)
  rw [flag_sum]
  change _ ≤ size V
  by_contra! small
  have many : (L:ℝ)^m/16 ≤ size U := by linarith
  exact few.2 (rich_from lp large few.1 (U:=U) (filter_subset ..)
    (fun w hw => (mem_filter.mp hw).2) ((quota le).trans
      (mul_le_mul_of_nonneg_right many (by positivity))))

lemma translate (bd : ∀ U : Finset ℕ, (∀ x ∈ U, x ≤ X) → (∀ x ∈ U, rare x) →
      (U.card:ℝ) ≤ D)
    (up : ∀ n ∈ A, n ≤ X) (w : List ℕ) (legal : ∀ n ∈ A, value w ≤ n) :
    ∑ n ∈ A, flag (rare (n-value w)) ≤ D := by
  let S := A.filter (fun n => rare (n-value w))
  let f := fun n => n-value w
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    have a := legal _ (mem_filter.mp hx).1
    have b := legal _ (mem_filter.mp hy).1
    unfold f at eq
    omega
  have c := bd (S.image f) (fun _ h => by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact (Nat.sub_le _ _).trans (up _ (mem_filter.mp hn).1)) (fun _ h => by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hn).2)
  rw [card_image_of_injOn inj] at c
  rw [flag_sum]
  exact c

theorem shifted (plan : Plan r m B) (len : 2*m*B ≤ L) (big : 2^(32*budget m) ≤ L)
    (bd : ∀ U : Finset ℕ, (∀ x ∈ U, x ≤ X) → (∀ x ∈ U, rare x) → (U.card:ℝ) ≤ D)
    (up : ∀ n ∈ A, n ≤ X) (le : X ≤ 2^(budget m*L))
    (large : ∀ n ∈ A, 2^(width m*L) < n) (few : ∀ n ∈ A, scarce m n) :
    size A ≤ 16*D := by
  have lp : 1 ≤ L := (Nat.one_le_pow _ _ (by decide)).trans big
  have t : size A * ((L:ℝ)^m/16) ≤ (L:ℝ)^m * D := by
    rw [← sum_scale]
    apply (sum_le_sum (fun n hn =>
      cost_of_scarce plan len big (large n hn) ((up n hn).trans le) (few n hn))).trans
    rw [sum_comm,← box_size,← sum_scale]
    exact sum_le_sum fun w hw => translate bd up w fun n hn => (room lp (large n hn) hw).1.le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)^m)
  linarith only [t]

end
end Spread.Binary
