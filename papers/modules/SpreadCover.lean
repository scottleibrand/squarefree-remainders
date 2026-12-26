import SpreadBase

/-! A finite-field growth argument will need the same estimates over
Z/p²Z. The scalar estimates through this file hold over any commutative ring. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {R : Type*} [CommRing R] {B : Finset R} {a b : R} {D E : ℝ}

def scale (a : R) (B : Finset R) := B.image (a * ·)
def small (B : Finset R) (D : ℝ) (a : R) :=
  size (scale a B - B) ≤ D*size B

lemma scale_mem {x : R} (hx : x ∈ B) (a : R) : a*x ∈ scale a B :=
  mem_image_of_mem _ hx

lemma small.mono (h : small B D a) (le : D ≤ E) : small B E a :=
  le_trans h (mul_le_mul_of_nonneg_right le (size_nonneg _))

lemma small_one : small B D 1 ↔ size (B - B) ≤ D*size B := by
  simp [small,scale]

lemma small.inverse (h : small B D a) (eq : b*a = 1) : small B D b := by
  have sub : scale b B - B ⊆ (scale a B - B).image (fun z => -(b*z)) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨a*v-x,mem_sub.mpr ⟨_,scale_mem hv a,x,hx,rfl⟩,
      by rw [mul_sub,← mul_assoc,eq,one_mul,neg_sub]⟩
  exact (size_mono sub).trans ((size_image_le ..).trans h)

lemma cover (ne : B.Nonempty) (h : small B D a) :
    ∃ F : Finset R, size F ≤ D ∧ ∀ y ∈ B, ∃ f ∈ F, ∃ u ∈ B - B, a*y = f+u := by
  have s : size (scale a B + -B) ≤ D*size (-B) := by
    rw [← sub_eq_add_neg,show size (-B) = size B by simp [size]]
    exact h
  obtain ⟨F,_,hf,sub⟩ := ruzsa_covering_add (A:=scale a B) (B:=-B)
    (by simpa using ne) s
  refine ⟨F,hf,?_⟩
  intro y hy
  obtain ⟨f,hf',z,hz,e⟩ := mem_add.mp (sub (scale_mem hy a))
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_neg.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp hv
  exact ⟨f,hf',_,mem_sub.mpr ⟨y,hy,x,hx,(neg_sub_neg ..).symm⟩,e.symm⟩

def pad (B : Finset R) := B - B + (B - B) - B

lemma pad_size (ne : B.Nonempty) (h : small B D 1) :
    size (pad B) ≤ D^5*size B := by
  have eq : pad B = (2:ℕ) • B - (3:ℕ) • B := by
    rw [pad,two_nsmul,show (3:ℕ) = 2+1 by rfl,add_smul,two_nsmul,one_smul]
    simp only [sub_eq_add_neg,neg_add_rev]
    ac_rfl
  have hp := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ne B 2 3
  have le : size (pad B) ≤ (size (B-B)/size B)^5*size B := by
    rw [eq]
    have e := (NNRat.cast_le (K:=ℝ)).mpr hp
    push_cast at e
    exact e
  have pos := size_pos.mpr ne
  have bd := (div_le_iff₀ pos).mpr (small_one.mp h)
  exact le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (size_nonneg _) pos.le) bd 5) pos.le)

lemma using_pad (ne : B.Nonempty) (one : small B D 1) {F : Finset R}
    (cnt : size F ≤ D^3)
    (sub : ∀ y ∈ B, ∃ z ∈ F, ∃ u ∈ B-B, ∃ v ∈ B-B, a*y = z+(u+v)) :
    small B (D^8) a := by
  have inc : scale a B - B ⊆ F + pad B := by
    intro w hw
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_sub.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,u,hu,v,hv,eq⟩ := sub y hy
    exact mem_add.mpr ⟨z,hz,_,mem_sub.mpr ⟨_,mem_add.mpr ⟨u,hu,v,hv,rfl⟩,t,ht,rfl⟩,
      by rw [eq]; ring⟩
  refine (size_mono inc).trans ((size_add ..).trans ?_)
  apply (mul_le_mul cnt (pad_size ne one) (size_nonneg _) ((size_nonneg _).trans cnt)).trans
  exact le_of_eq (by ring)

end
end Spread
