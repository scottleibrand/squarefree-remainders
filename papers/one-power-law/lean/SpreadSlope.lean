import SpreadCover

/-! Closure of small slopes over a ring, including nonunits. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {R : Type*} [CommRing R] {B : Finset R} {a b : R} {D : ℝ}

lemma opp_diff {u : R} (h : u ∈ B-B) : -u ∈ B-B := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
  exact mem_sub.mpr ⟨_,hy,_,hx,(neg_sub ..).symm⟩

lemma small.add (h : small B D a) (g : small B D b)
    (ne : B.Nonempty) (dp : 1 ≤ D) (one : small B D 1) :
    small B (D^8) (a+b) := by
  obtain ⟨F,hF,cp⟩ := cover ne h
  obtain ⟨G,hG,cq⟩ := cover ne g
  apply using_pad ne one (F:=F+G)
  · apply (size_add ..).trans
    exact (mul_le_mul hF hG (size_nonneg _) (by linarith)).trans
      (by rw [← sq];exact pow_le_pow_right₀ dp (by decide))
  intro y hy
  obtain ⟨f,hf,u,hu,eq⟩ := cp _ hy
  obtain ⟨t,ht,v,hv,et⟩ := cq _ hy
  exact ⟨_,mem_add.mpr ⟨f,hf,t,ht,rfl⟩,u,hu,v,hv,by rw [add_mul,eq,et]; ring⟩

lemma small.sub (h : small B D a) (g : small B D b)
    (ne : B.Nonempty) (dp : 1 ≤ D) (one : small B D 1) :
    small B (D^8) (a-b) := by
  obtain ⟨F,hF,cp⟩ := cover ne h
  obtain ⟨G,hG,cq⟩ := cover ne g
  apply using_pad ne one (F:=F-G)
  · apply (size_sub ..).trans
    exact (mul_le_mul hF hG (size_nonneg _) (by linarith)).trans
      (by rw [← sq];exact pow_le_pow_right₀ dp (by decide))
  intro y hy
  obtain ⟨f,hf,u,hu,eq⟩ := cp _ hy
  obtain ⟨t,ht,v,hv,et⟩ := cq _ hy
  exact ⟨_,mem_sub.mpr ⟨f,hf,t,ht,rfl⟩,u,hu,-v,opp_diff hv,by rw [sub_mul,eq,et];ring⟩

lemma small.mul (h : small B D a) (g : small B D b)
    (ne : B.Nonempty) (dp : 1 ≤ D) (one : small B D 1) :
    small B (D^8) (a*b) := by
  obtain ⟨F,hF,cp⟩ := cover ne h
  obtain ⟨G,hG,cq⟩ := cover ne g
  have d : 0 ≤ D := by linarith
  apply using_pad ne one (F:=scale a G + (F-F))
  · apply (size_add ..).trans
    have le := (size_sub F F).trans (mul_le_mul hF hF (size_nonneg _) d)
    exact (mul_le_mul ((size_image_le ..).trans hG) le (size_nonneg _) d).trans_eq (by ring)
  intro y hy
  obtain ⟨t,ht,w,hw,et⟩ := cq _ hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hw
  obtain ⟨f,hf,u,hu,eq⟩ := cp _ hx
  obtain ⟨l,hl,v,hv,el⟩ := cp _ hz
  exact ⟨_,mem_add.mpr ⟨_,scale_mem ht a,_,mem_sub.mpr ⟨f,hf,l,hl,rfl⟩,rfl⟩,
    u,hu,-v,opp_diff hv,by rw [mul_assoc,et,mul_add,mul_sub,eq,el];ring⟩

def cost (D : ℝ) (i : ℕ) := D^(8^i:ℕ)
def level (B : Finset R) (D : ℝ) (i : ℕ) (a : R) := small B (cost D i) a

lemma cost_ge (dp : 1 ≤ D) (i : ℕ) : 1 ≤ cost D i := one_le_pow₀ dp
lemma cost_mono (dp : 1 ≤ D) {i j : ℕ} (le : i ≤ j) : cost D i ≤ cost D j :=
  pow_le_pow_right₀ dp (Nat.pow_le_pow_right (by decide) le)
lemma cost_next (D : ℝ) (i : ℕ) : cost D (i+1) = cost D i ^ 8 := by
  rw [cost,cost,pow_succ (8:ℕ),pow_mul]

structure Seed (B : Finset R) (D : ℝ) : Prop where
  ne : B.Nonempty
  dp : 1 ≤ D
  one : small B D 1

variable {i j : ℕ}
lemma Seed.init (h : Seed B D) (i : ℕ) : level B D i 1 :=
  h.one.mono (pow_le_pow_right₀ h.dp (show 1 ≤ (8:ℕ)^i by exact one_le_pow₀ (by decide))
    |>.trans' (pow_one _).symm.le)
lemma level.to_level (h : level B D i a) (s : Seed B D) (le : i ≤ j) :
    level B D j a := small.mono h (cost_mono s.dp le)
lemma level.add (h : level B D i a) (g : level B D i b) (s : Seed B D) :
    level B D (i+1) (a+b) := by
  rw [level,cost_next]
  exact small.add h g s.ne (cost_ge s.dp _) (s.init i)
lemma level.sub (h : level B D i a) (g : level B D i b) (s : Seed B D) :
    level B D (i+1) (a-b) := by
  rw [level,cost_next]
  exact small.sub h g s.ne (cost_ge s.dp _) (s.init i)
lemma level.mul (h : level B D i a) (g : level B D i b) (s : Seed B D) :
    level B D (i+1) (a*b) := by
  rw [level,cost_next]
  exact small.mul h g s.ne (cost_ge s.dp _) (s.init i)

end
end Spread
