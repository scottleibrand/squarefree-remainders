import SpreadOverlap

/-! A popular ratio gives a small slope. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {R : Type*} [CommRing R] {A B C : Finset R}
  {a b z : R} {K N : ℝ}

lemma triangle (A C B : Finset R) :
    size (A-C) * size B ≤ size (A-B) * size (C-B) := by
  unfold size
  exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub A B C

lemma scale_size (h : IsUnit a) (B : Finset R) : size (scale a B) = size B :=
  size_image fun _ _ _ _ e => h.mul_left_cancel e

lemma inner_diff (h : C ⊆ scale a B) : size (scale a B - C) ≤ size (B-B) := by
  have sub : scale a B - C ⊆ scale a (B-B) := by
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (h hv)
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨x,hx,y,hy,rfl⟩,mul_sub ..⟩
  exact (size_mono sub).trans (size_image_le ..)

lemma rescale (hz : a*z = 1) :
    size (scale (z*b) B - B) ≤ size (scale b B - scale a B) := by
  have sub : scale (z*b) B - B ⊆ scale z (scale b B - scale a B) := by
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,scale_mem hx b,_,scale_mem hv a,rfl⟩,
      by rw [mul_sub,← mul_assoc,← mul_assoc z a,mul_comm z a,hz,one_mul]⟩
  exact (size_mono sub).trans (size_image_le ..)

lemma ratio_small (hz : a*z = 1) (kp : 2 ≤ K) (bp : 0 < size B)
    (hi : size (B-B) ≤ K^36*size B)
    (ov : size B/K^6 ≤ size (scale a B ∩ scale b B)) : small B (K^78) (z*b) := by
  have pos : 0 < K := by linarith
  have c := triangle (scale b B) (scale a B) (scale a B ∩ scale b B)
  have le := (mul_le_mul_of_nonneg_left ov (size_nonneg _)).trans (c.trans
    (mul_le_mul ((inner_diff inter_subset_right).trans hi)
      ((inner_diff inter_subset_left).trans hi) (size_nonneg _) (by positivity)))
  refine (rescale hz).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < size B/K^6)
  exact le.trans_eq (by field_simp)

def doubling (B : Finset R) (D : ℝ) := size (B-B) ≤ D*size B

variable {p : ℕ} [Fact p.Prime] {S H T : Finset (Sq p)}

lemma pool_lower {a z : Sq p} (hz : a*z = 1) (inj : Set.InjOn (red p) H) (sub : T ⊆ H)
    (ok : ∀ b ∈ T, small S K (z*b)) : size T ≤ size (pool S K 0) := by
  let f := fun b => red p (z*b)
  have mem : ∀ b ∈ T, f b ∈ pool S K 0 := fun b hb =>
    pool_mem.mpr ⟨_,rfl,by simpa [level,cost] using ok b hb⟩
  have one : Set.InjOn f T := by
    intro x hx y hy e
    apply inj (sub hx) (sub hy)
    have t := congrArg (fun u => red p a * u) e
    simpa only [f,← map_mul,← mul_assoc,hz,one_mul] using t
  exact Nat.cast_le.mpr (card_le_card_of_injOn f mem one)

theorem popular {A : Finset (Sq p)} (kp : 2 ≤ K) (bp : 0 < size S) (hp : 0 < size H)
    (hi : doubling S (K^36)) (up : size A ≤ K^5*size S)
    (unit : ∀ a ∈ H, IsUnit a) (inj : Set.InjOn (red p) H)
    (inc : ∀ a ∈ H, scale a S ⊆ A) :
    size H/K^6 ≤ size (pool S (K^78) 0) := by
  obtain ⟨a,ha,T,sub,lo,ov⟩ :=
    crowded kp bp hp inc (fun a ha => scale_size (unit a ha) _) up
  obtain ⟨z,hz⟩ := (unit a ha).exists_right_inv
  exact lo.trans (pool_lower hz inj sub (fun _ h => ratio_small hz kp bp hi (ov _ h)))

end
end Spread
