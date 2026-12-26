import SpreadPivot

/-! Two pivots give fourth-power growth, or enough representatives
to generate every residue modulo p². -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Finset (Sq p)} {D : ℝ} {i : ℕ}

lemma saturate (s : Seed B D) (full : ∀ x, x ∈ pool B D i) :
    ∀ a : Sq p, level B D (i+4) a := by
  choose g sec price using fun x => pool_mem.mp (full x)
  obtain ⟨x,y,ne⟩ := carry g sec
  let z := g x + g y - g (x+y)
  have ze : z ≠ 0 := sub_ne_zero.mpr ne
  have kill : red p z = 0 := by simp [z,sec]
  have zp : level B D (i+2) z :=
    ((price _).add (price _) s).sub ((price _).to_level s (by omega : i ≤ i+1)) s
  intro a
  obtain ⟨⟨u,v⟩,rfl⟩ := rep_surj ze kill g sec a
  exact ((price u).to_level s (by omega : i ≤ i+3)).add
    (zp.mul ((price v).to_level s (by omega : i ≤ i+2)) s) s

lemma lift_pool (B : Finset (Sq p)) (D : ℝ) (i : ℕ) :
    ∃ S : Finset (Sq p), size (pool B D i) ≤ size S ∧ Set.InjOn (red p) S ∧
      ∀ a ∈ S, level B D i a := by
  let U := pool B D i
  have ex : ∀ x ∈ U, ∃ a, red p a = x ∧ level B D i a := fun _ hx => pool_mem.mp hx
  choose! g sec good using ex
  have inj : Set.InjOn g U := by
    intro x hx y hy eq
    exact (sec x hx).symm.trans ((congrArg (red p) eq).trans (sec y hy))
  refine ⟨U.image g,?_,?_,?_⟩
  · change size U ≤ _
    unfold size
    rw [card_image_of_injOn inj]
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg g ((sec x hx).symm.trans (h.trans (sec y hy)))
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact good x hx

theorem amplify (s : Seed B D) :
    (∀ a : Sq p, small B (cost D 11) a) ∨
    ∃ S : Finset (Sq p), size (pool B D 0)^4 ≤ size S ∧ Set.InjOn (red p) S ∧
      ∀ a ∈ S, small B (cost D 11) a := by
  rcases pivot s 0 with f|a
  · exact .inl fun x => (saturate s f x).to_level s (by decide : 0+2+4 ≤ 11)
  rcases pivot s 5 with f|b
  · exact .inl (saturate s f)
  obtain ⟨S,le,inj,g⟩ := lift_pool B D 10
  right
  refine ⟨S,?_,inj,fun _ h => (g _ h).to_level s (by decide : 10 ≤ 11)⟩
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) a 2).trans (b.trans le)

end
end Spread
