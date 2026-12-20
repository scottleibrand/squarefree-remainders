import SpreadGood

/-! Many length-four paths give a small difference set. All estimates
use absolute exponents, independent of the ambient group. -/
namespace Spread.Graph
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] {A D U : Finset G} {K N τ : ℝ} {x y : G}

def paths (A D : Finset G) (τ : ℝ) (U : Finset G) (x y : G) :=
  (middle A D τ U x y).sigma (fun z => joint A D x z ×ˢ joint A D y z)

def word (x y : G) (v : Σ _ : G, G × G) : (G × G) × (G × G) :=
  ((x+v.2.1,v.1+v.2.1),(v.1+v.2.2,y+v.2.2))
def diff (w : (G × G) × (G × G)) := w.1.1 - w.1.2 + w.2.1 - w.2.2
def words (D : Finset G) := (D ×ˢ D) ×ˢ (D ×ˢ D)

lemma word_inj (x y : G) : Function.Injective (word x y) := by
  rintro ⟨a,u,v⟩ ⟨b,r,s⟩ e
  simp only [word,Prod.mk.injEq,add_right_inj] at e
  obtain ⟨⟨rfl,h⟩,_,rfl⟩ := e
  rw [add_right_cancel h]

lemma word_mem {v : Σ _ : G, G × G} (h : v ∈ paths A D τ U x y) :
    word x y v ∈ (words D).filter (fun w => diff w = x-y) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_sigma.mp h).2
  obtain ⟨_,a,b⟩ := joint_iff.mp h₁
  obtain ⟨_,d,c⟩ := joint_iff.mp h₂
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨a,b⟩,mem_product.mpr ⟨c,d⟩⟩,
    by
      change x+v.2.1-(v.1+v.2.1)+(v.1+v.2.2)-(y+v.2.2) = x-y
      rw [add_sub_add_right_eq_sub,add_sub_assoc,add_sub_add_right_eq_sub,sub_add_sub_cancel]⟩

lemma path_count (tp : 0 ≤ τ) (hx : x ∈ good A D τ U) (hy : y ∈ good A D τ U) :
    size U / 2 * τ^2 ≤ size ((words D).filter (fun w => diff w = x-y)) := by
  have count : size (paths A D τ U x y) ≤ size ((words D).filter (fun w => diff w = x-y)) :=
    Nat.cast_le.mpr (card_le_card_of_injOn (word x y) (fun _ h => word_mem h) (word_inj _ _).injOn)
  refine le_trans ?_ count
  apply le_trans (mul_le_mul_of_nonneg_right (many_middle hx hy) (sq_nonneg _))
  rw [← sum_scale,paths,size,card_sigma,Nat.cast_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨a,b⟩ := middle_joint hz
  rw [sq,card_product,Nat.cast_mul]
  exact mul_le_mul a b tp (tp.trans a)

lemma difference_bound (tp : 0 ≤ τ) :
    size (good A D τ U - good A D τ U) * (size U/2 * τ^2) ≤ size D^4 := by
  let T := good A D τ U - good A D τ U
  rw [← sum_scale]
  have le : ∑ t ∈ T, size ((words D).filter (fun w => diff w = t)) ≤ size D^4 := by
    unfold size
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter (words D) T diff]
    have hi := card_filter_le (words D) (fun w => diff w ∈ T)
    apply (Nat.cast_le (α:=ℝ)).mpr hi |>.trans
    simp only [words,card_product,Nat.cast_mul]
    exact le_of_eq (by ring)
  refine le_trans (sum_le_sum ?_) le
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp ht
  exact path_count tp hx hy

theorem subset (kp : 2 ≤ K) (np : 0 < N) (low : N^2/K ≤ edges A D)
    (up : size A ≤ K*N) (du : size D ≤ K*N) :
    ∃ B ⊆ A, N/K^4 ≤ size B ∧ size (B-B) ≤ K^32*N := by
  have k : 0 < K := by linarith
  obtain ⟨U,sub,le,hi⟩ := select kp np low up
  let B := good A D (N/K^12) U
  refine ⟨B,(filter_subset ..).trans sub,le.trans hi,?_⟩
  have pos : 0 < N/K^4 * (N/K^12)^2 := by positivity
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ size (B-B) * (size U/2 * (N/K^12)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (sq_nonneg _)) (size_nonneg _)
    _ ≤ size D^4 := difference_bound (by positivity)
    _ ≤ (K*N)^4 := pow_le_pow_left₀ (size_nonneg _) du _
    _ = _ := by field_simp

end
end Spread.Graph
