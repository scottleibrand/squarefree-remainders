import SpreadRing

/-! A ratio-set pivot, keeping track of how many elementary slope operations
are used. The product and quotient steps work over different rings. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Finset (Sq p)} {D : ℝ} {i j : ℕ}
  {x y r : ZMod p}

def pool (B : Finset (Sq p)) (D : ℝ) (i : ℕ) :=
  univ.filter (fun x : ZMod p => ∃ a, red p a = x ∧ level B D i a)
lemma pool_mem : x ∈ pool B D i ↔ ∃ a, red p a = x ∧ level B D i a := by
  simp [pool]
lemma keep (s : Seed B D) (hx : x ∈ pool B D i) (le : i ≤ j) :
    x ∈ pool B D j := by
  obtain ⟨a,rfl,h⟩ := pool_mem.mp hx
  exact pool_mem.mpr ⟨a,rfl,h.to_level s le⟩
lemma pool_add (s : Seed B D) (hx : x ∈ pool B D i) (hy : y ∈ pool B D i) :
    x+y ∈ pool B D (i+1) := by
  obtain ⟨a,rfl,h⟩ := pool_mem.mp hx
  obtain ⟨b,rfl,g⟩ := pool_mem.mp hy
  exact pool_mem.mpr ⟨_,map_add _ _ _,h.add g s⟩
lemma pool_sub (s : Seed B D) (hx : x ∈ pool B D i) (hy : y ∈ pool B D i) :
    x-y ∈ pool B D (i+1) := by
  obtain ⟨a,rfl,h⟩ := pool_mem.mp hx
  obtain ⟨b,rfl,g⟩ := pool_mem.mp hy
  exact pool_mem.mpr ⟨_,map_sub _ _ _,h.sub g s⟩
lemma pool_mul (s : Seed B D) (hx : x ∈ pool B D i) (hy : y ∈ pool B D i) :
    x*y ∈ pool B D (i+1) := by
  obtain ⟨a,rfl,h⟩ := pool_mem.mp hx
  obtain ⟨b,rfl,g⟩ := pool_mem.mp hy
  exact pool_mem.mpr ⟨_,map_mul _ _ _,h.mul g s⟩

lemma pool_div (s : Seed B D) (hx : x ∈ pool B D i) (hy : y ∈ pool B D i)
    (ny : y ≠ 0) (e : x = r*y) : r ∈ pool B D (i+1) := by
  obtain ⟨a,rfl,h⟩ := pool_mem.mp hx
  obtain ⟨b,rfl,g⟩ := pool_mem.mp hy
  obtain ⟨z,hz⟩ := (unit_of_red ny).exists_left_inv
  have inv : level B D i z := small.inverse g hz
  have zt := congrArg (red p) hz
  rw [map_mul,map_one] at zt
  exact pool_mem.mpr ⟨a*z,by rw [map_mul,e,mul_assoc,mul_comm (red p b),zt,mul_one],
    h.mul inv s⟩

def ratio (U : Finset (ZMod p)) (r : ZMod p) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, z ≠ w ∧ x-y = r*(z-w)

lemma pool_ratio (s : Seed B D) (h : ratio (pool B D i) r) :
    r ∈ pool B D (i+2) := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,nz,eq⟩ := h
  exact pool_div s (pool_sub s hx hy) (pool_sub s hz hw) (sub_ne_zero.mpr nz) eq

lemma outside_ratio {U : Finset (ZMod p)} (h : ¬ ratio U r) :
    Set.InjOn (fun t : ZMod p × ZMod p => t.1 + r*t.2) (U ×ˢ U : Finset _) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
  change a+r*b = c+r*d at e
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  obtain ⟨hc,hd⟩ := mem_product.mp hc
  by_cases ne : d ≠ b
  · exact (h ⟨_,ha,_,hc,_,hd,_,hb,ne,by rw [mul_sub];exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))⟩).elim
  have eq := not_not.mp ne
  subst d
  rw [add_right_cancel e]

theorem pivot (s : Seed B D) (i : ℕ) :
    (∀ x, x ∈ pool B D (i+2)) ∨ size (pool B D i)^2 ≤ size (pool B D (i+5)) := by
  let U := pool B D i
  by_cases tiny : U.card ≤ 1
  · right
    have bd : size U ≤ 1 := by unfold size;exact_mod_cast tiny
    exact (sq_le (size_nonneg U) bd).trans
      (size_mono (show U ⊆ pool B D (i+5) from fun _ h => keep s h (by omega : i ≤ i+5)))
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (lt_of_not_ge tiny)
  have zero : ratio U 0 := ⟨_,ha,_,ha,_,ha,_,hb,ne,by simp⟩
  by_cases full : ∀ x, ratio U x
  · exact .inl (fun x => pool_ratio s (full x))
  have ex : ∃ x, ratio U x ∧ ¬ratio U (x+1) := by
    by_contra! h
    exact full (generated zero h)
  obtain ⟨r,hr,hn⟩ := ex
  have one : (1:ZMod p) ∈ pool B D (i+2) := pool_mem.mpr ⟨1,map_one _,s.init _⟩
  have h := pool_add s (pool_ratio s hr) one
  right
  let f := fun t : ZMod p × ZMod p => t.1+(r+1)*t.2
  have sub : (U ×ˢ U).image f ⊆ pool B D (i+5) := by
    intro x hx
    obtain ⟨⟨u,v⟩,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    exact pool_add s (keep s hu (by omega : i ≤ i+4))
      (pool_mul s h (keep s hv (by omega : i ≤ i+3)))
  have bd := size_mono sub
  have inj : size ((U ×ˢ U).image f) = size (U ×ˢ U) := by
    unfold size
    rw [card_image_of_injOn (show Set.InjOn f (U ×ˢ U : Finset _) from outside_ratio hn)]
  rw [inj, size_prod,← sq] at bd
  exact bd

end
end Spread
