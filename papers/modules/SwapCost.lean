import SwapVariance

/-! Replace the varying number of swaps at each vertex by its main
term. All errors are paid over the entire layer, even for a tiny subfamily. -/
namespace SwapCounts
open Finset
noncomputable section
variable {F G : Family} {U A B s : Finset ℕ} {k l : ℕ} {δ : ℝ}

def scale (k l : ℕ) (A B : Finset ℕ) := (k*l:ℝ) * (A.card*B.card:ℝ)
def err (δ : ℝ) (U : Finset ℕ) (k l : ℕ) :=
  ((powersetCard k U).card:ℝ) * δ * (k*l:ℝ) * (U.card:ℝ)^2

lemma approx (hk : k+l = U.card) (a : A ⊆ U) (b : B ⊆ U)
    (hs : s ∈ powersetCard k U) :
    |(U.card:ℝ)^2 * degree A B s - scale k l A B| ≤
    (U.card:ℝ)*l * |dev U A k s| + (U.card:ℝ)*k * |dev U B k s| := by
  have ed : (U.card:ℝ) = k+(l:ℝ) := by exact_mod_cast hk.symm
  have eb : ((B \ s).card:ℝ)+(B ∩ s).card = B.card := by
    exact_mod_cast card_sdiff_add_card_inter B s
  have eq : (U.card:ℝ)^2 * degree A B s - scale k l A B =
      (U.card:ℝ)*(B \ s).card * dev U A k s - (A.card:ℝ)*k * dev U B k s := by
    unfold degree dev scale
    rw [ed,← eb]
    ring
  have first : (U.card:ℝ)*(B \ s).card ≤ (U.card:ℝ)*l :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast free hk b hs) (by positivity)
  have second : (A.card:ℝ)*k ≤ (U.card:ℝ)*k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card a) (by positivity)
  rw [eq]
  apply (abs_sub ..).trans
  rw [abs_mul _ (dev U A k s),abs_mul _ (dev U B k s),abs_of_nonneg (by positivity : 0 ≤ (U.card:ℝ)*(B \ s).card),
    abs_of_nonneg (by positivity : 0 ≤ (A.card:ℝ)*k)]
  exact add_le_add (mul_le_mul_of_nonneg_right first (abs_nonneg _))
    (mul_le_mul_of_nonneg_right second (abs_nonneg _))

lemma estimate (dp : 0 < δ) (hk : k+l = U.card) (a : A ⊆ U) (b : B ⊆ U)
    (size : (U.card:ℝ) ≤ δ^2 * (k*l:ℝ)) (sub : F ⊆ powersetCard k U) :
    |(U.card:ℝ)^2 * (∑ s ∈ F, degree A B s) - F.card * scale k l A B| ≤ err δ U k l := by
  have eq : (F.card:ℝ) * scale k l A B = ∑ _ ∈ F, scale k l A B := by
    rw [sum_const,nsmul_eq_mul]
  rw [eq,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun s hs => approx hk a b (sub hs))).trans ?_)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have term (S : Finset ℕ) (h : S ⊆ U) :=
    (sum_le_sum_of_subset_of_nonneg (f:=fun s => |dev U S k s|) sub
      (fun _ _ _ => abs_nonneg _)).trans (mean_dev dp hk h size)
  refine (add_le_add (mul_le_mul_of_nonneg_left (term A a) (by positivity))
    (mul_le_mul_of_nonneg_left (term B b) (by positivity))).trans_eq ?_
  have ed : (U.card:ℝ) = k+(l:ℝ) := by exact_mod_cast hk.symm
  unfold err
  rw [ed]
  ring

theorem imbalance (dp : 0 < δ) (hk : k+l = U.card) (a : A ⊆ U) (b : B ⊆ U)
    (size : (U.card:ℝ) ≤ δ^2 * (k*l:ℝ))
    (f : F ⊆ powersetCard k U) (g : G ⊆ powersetCard k U) (flow : sends F G A B) :
    ((F.card:ℝ)-G.card) * scale k l A B ≤ 2 * err δ U k l := by
  have h := (abs_le.mp (estimate dp hk a b size f)).1
  have w := (abs_le.mp (estimate dp hk b a size g)).2
  rw [show scale k l B A = scale k l A B by unfold scale;rw [mul_comm (B.card:ℝ)]] at w
  have t := mul_le_mul_of_nonneg_left (comparison flow) (sq_nonneg (U.card:ℝ))
  rw [sub_mul]
  linarith only [h,w,t]

#print axioms imbalance
end
end SwapCounts
