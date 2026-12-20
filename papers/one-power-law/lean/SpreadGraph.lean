import SpreadEnergy

/-! A quantitative Balog–Szemerédi–Gowers argument for pairs with
many sums in a given set. First find a large neighbourhood with few
pairs having low codegree. -/
namespace Spread.Graph
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] {A D U : Finset G} {K N τ : ℝ}

def near (A D : Finset G) (x : G) := A.filter (fun y => x+y ∈ D)
def joint (A D : Finset G) (x y : G) := near A D x ∩ near A D y
def misses (A D : Finset G) (τ : ℝ) (U : Finset G) (x : G) :=
  U.filter (fun y => size (joint A D x y) < τ)
def poor (A D : Finset G) (τ : ℝ) (U : Finset G) :=
  ∑ x ∈ U, size (misses A D τ U x)
def edges (A D : Finset G) := ∑ x ∈ A, size (near A D x)

lemma near_iff {x y : G} : y ∈ near A D x ↔ y ∈ A ∧ x+y ∈ D := mem_filter
lemma joint_iff {x y z : G} :
    z ∈ joint A D x y ↔ z ∈ A ∧ x+z ∈ D ∧ y+z ∈ D := by
  simp [joint,and_assoc,near,and_left_comm]

lemma poor_eq (A D : Finset G) (τ : ℝ) (u : G) :
    poor A D τ (near A D u) =
    ∑ x ∈ A, ∑ y ∈ A, flag (size (joint A D x y) < τ) *
      flag (x+u ∈ D ∧ y+u ∈ D) := by
  unfold poor misses near
  simp_rw [← flag_sum, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : u+x ∈ D
  · rw [ite_eq_left hx]
    apply sum_congr rfl
    intro y _
    rw [add_comm x u,add_comm y u]
    by_cases hy : u+y ∈ D <;> simp [hx,hy]
  · rw [ite_eq_right hx]
    symm
    exact sum_eq_zero (fun y _ => by rw [add_comm x u];simp [hx])

lemma poor_sum (A D : Finset G) (pos : 0 ≤ τ) :
    ∑ u ∈ A, poor A D τ (near A D u) ≤ size A^2 * τ := by
  simp_rw [poor_eq]
  rw [sum_comm,sq,mul_assoc,← sum_scale,← sum_scale]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← mul_sum,flag_sum]
  have eq : (A.filter fun u => x+u ∈ D ∧ y+u ∈ D) = joint A D x y := by
    ext
    rw [joint_iff,mem_filter]
  rw [eq]
  by_cases e : size (joint A D x y) < τ
  · rw [yes e,one_mul]; exact e.le
  rw [no e,zero_mul];exact pos

lemma pick {d : ℝ} (e : size A^3 * (32*τ) + size A^2 * d^2 < edges A D ^ 2)
    (tp : 0 ≤ τ) :
    ∃ u ∈ A, d < size (near A D u) ∧
      32*poor A D τ (near A D u) ≤ size (near A D u)^2 := by
  by_contra! bad
  have le : ∑ x ∈ A, size (near A D x)^2 ≤
      ∑ x ∈ A, (32*poor A D τ (near A D x) + d^2) := by
    apply sum_le_sum
    intro x hx
    by_cases small : d < size (near A D x)
    · exact (bad _ hx small).le.trans (le_add_of_nonneg_right (sq_nonneg _))
    have z : 0 ≤ poor A D τ (near A D x) := sum_nonneg (fun _ _ => size_nonneg _)
    exact (pow_le_pow_left₀ (size_nonneg _) (le_of_not_gt small) 2).trans
      (le_add_of_nonneg_left (by positivity))
  rw [sum_add_distrib,← mul_sum,sum_scale] at le
  have rev := (avg_square A (fun x => size (near A D x))).trans
    (mul_le_mul_of_nonneg_left (le.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (poor_sum A D tp) (by norm_num : (0:ℝ) ≤ 32)) _))
        (size_nonneg _))
  unfold edges at e
  linarith only [e,rev]

end
end Spread.Graph
