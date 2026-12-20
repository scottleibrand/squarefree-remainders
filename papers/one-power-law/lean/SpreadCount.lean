import SpreadReach

/-! A few real-valued counting identities. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {α β : Type*} {S : Finset α} {T : Finset β}

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma yes {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] lemma no {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h
lemma nn (P : Prop) : 0 ≤ flag P := by unfold flag;split <;> norm_num
lemma flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag;split <;> norm_num
lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h,flag]
lemma flag_sum (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ S, flag (P x) = size (S.filter P) := by
  rw [← sum_size,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]
lemma flag_swap (P Q : Prop) : flag (P ∧ Q) = flag (Q ∧ P) := by rw [and_comm]
lemma sum_eq_flag {x : α} (hx : x ∈ S) : ∑ y ∈ S, flag (x = y) = 1 := by
  simp [flag,hx]
lemma avg_square (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ size S * ∑ x ∈ S, f x ^ 2 := by
  simpa [size] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

def pairs (S : Finset α) (f : α → β) :=
  ∑ x ∈ S, ∑ y ∈ S, flag (f x = f y)

lemma pairs_nn (S : Finset α) (f : α → β) : 0 ≤ pairs S f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _

lemma cauchy {f : α → β} (sub : ∀ x ∈ S, f x ∈ T) :
    size S ^ 2 ≤ size T * pairs S f := by
  let w := fun y => size (S.filter (fun x => f x = y))
  have first : ∑ y ∈ T, w y = size S := by
    simpa only [sum_size,w] using sum_fiberwise_of_maps_to sub (fun _ => (1:ℝ))
  have second : ∑ y ∈ T, w y ^ 2 = pairs S f := by
    have h := sum_fiberwise_of_maps_to sub (fun x => w (f x))
    have e (y : β) : ∑ x ∈ S with f x = y, w (f x) = w y ^ 2 := by
      rw [sum_congr rfl (g:=fun _ => w y) (fun x hx =>
        congrArg w (mem_filter.mp hx).2),sum_scale,sq]
    simp_rw [e] at h
    rw [h]
    apply sum_congr rfl
    intro x _
    simp_rw [eq_comm (a:=f x),flag_sum]
    rfl
  have h := avg_square T w
  rwa [first,second] at h

lemma average_swap {ι : Type*} (U : Finset ι) (S : Finset α) (f : ι → α → β) :
    ∑ i ∈ U, pairs S (f i) = ∑ x ∈ S, ∑ y ∈ S, ∑ i ∈ U, flag (f i x = f i y) := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma fibre_product [DecidableEq β] {f : α → β} {F : ℝ}
    (bd : ∀ z, size (S.filter (fun y => f y = z)) ≤ F) (u : α × α) :
    ∑ v ∈ S ×ˢ S, flag (f v.1 = f u.1 ∧ f v.2 = f u.2) ≤ F^2 := by
  rw [sum_product]
  simp only [flag_and,← mul_sum,← sum_mul,flag_sum]
  rw [sq]
  exact mul_le_mul (bd _) (bd _) (size_nonneg _) ((size_nonneg _).trans (bd (f u.1)))

end
end Spread
