import SpreadGraph

/-! Discard the vertices with too many bad pairs. -/
namespace Spread.Graph
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] {A D U : Finset G} {K N τ : ℝ}

def good (A D : Finset G) (τ : ℝ) (U : Finset G) :=
  U.filter (fun x => 4*size (misses A D τ U x) ≤ size U)
def middle (A D : Finset G) (τ : ℝ) (U : Finset G) (x y : G) :=
  U \ (misses A D τ U x ∪ misses A D τ U y)

omit [AddCommGroup G] in
lemma size_cut {S : Finset G} (U : Finset G) (T : Finset G) (h : S ⊆ U ∪ T) :
    size S ≤ size U + size T := by
  unfold size
  exact_mod_cast (card_le_card h).trans (card_union_le ..)

omit [AddCommGroup G] in
lemma size_rest (S T : Finset G) : size S ≤ size (S \ T) + size T :=
  size_cut _ _ (fun x hx => by by_cases h : x ∈ T <;> simp [h,hx])

lemma many_good (up : 0 < size U) (h : 32*poor A D τ U ≤ size U ^ 2) :
    size U / 2 ≤ size (good A D τ U) := by
  let B := good A D τ U
  have le : size (U\B) * size U ≤ 4 * poor A D τ U := by
    rw [← sum_scale,poor,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=U\B) sdiff_subset
      (fun _ _ _ => mul_nonneg (by norm_num : (0:ℝ)≤4) (size_nonneg _)))
    apply sum_le_sum
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    exact le_of_not_ge (fun e => no (mem_filter.mpr ⟨mem,e⟩))
  apply le_of_mul_le_mul_right _ up
  have rest := mul_le_mul_of_nonneg_right (size_rest U B) up.le
  change _ ≤ size B * _
  linarith only [le,h,rest,sq_nonneg (size U)]

lemma many_middle {x y : G} (hx : x ∈ good A D τ U) (hy : y ∈ good A D τ U) :
    size U / 2 ≤ size (middle A D τ U x y) := by
  let L := misses A D τ U x
  let R := misses A D τ U y
  have hi : size (L ∪ R) ≤ size L + size R := size_cut _ _ (Subset.refl _)
  have le : 4*size L ≤ size U := (mem_filter.mp hx).2
  have ge : 4*size R ≤ size U := (mem_filter.mp hy).2
  change _ ≤ size (U\(L ∪ R))
  linarith only [hi,le,ge,size_rest U (L ∪ R)]

lemma middle_joint {x y z : G} (h : z ∈ middle A D τ U x y) :
    τ ≤ size (joint A D x z) ∧ τ ≤ size (joint A D y z) := by
  obtain ⟨mem,n⟩ := mem_sdiff.mp h
  exact ⟨le_of_not_gt fun e => n (mem_union_left _ (mem_filter.mpr ⟨mem,e⟩)),
    le_of_not_gt fun e => n (mem_union_right _ (mem_filter.mpr ⟨mem,e⟩))⟩

lemma select_cost (kp : 2 ≤ K) (np : 0 < N) {a e : ℝ} (an : 0 ≤ a)
    (low : N^2 / K ≤ e) (up : a ≤ K*N) :
    a^3 * (32*(N/K^12)) + a^2 * (N/K^3)^2 < e^2 := by
  have k : 0 < K := by linarith
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) low 2)
  apply lt_of_le_of_lt (b:=(K*N)^3 * (32*(N/K^12)) + (K*N)^2 * (N/K^3)^2)
  · gcongr
  have t : 32+K^5 < K^7 := by
    have a : (2:ℝ)^5 ≤ K^5 := by gcongr
    have b := mul_le_mul_of_nonneg_right (by nlinarith : 4 ≤ K^2) (by positivity : 0 ≤ K^5)
    linarith only [a,b]
  field_simp
  nlinarith only [mul_lt_mul_of_pos_right t (by positivity : 0 < N^4),t]

lemma select (kp : 2 ≤ K) (np : 0 < N) (low : N^2/K ≤ edges A D)
    (up : size A ≤ K*N) :
    ∃ U ⊆ A, N/K^4 ≤ size U / 2 ∧ size U/2 ≤ size (good A D (N/K^12) U) := by
  have k : 0 < K := by linarith
  obtain ⟨u,_,big,dense⟩ := pick (select_cost kp np (size_nonneg _) low up) (by positivity)
  refine ⟨near A D u,filter_subset ..,?_,many_good (lt_trans (by positivity) big) dense⟩
  have h : N/K^4 ≤ (N/K^3)/2 := by
    field_simp
    nlinarith
  exact h.trans (by gcongr)

end
end Spread.Graph
