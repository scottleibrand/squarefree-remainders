import PairEnergyParts

/-! If h x² = t and x = l (n−a), then t (n−a)⁻² = h l².
The common unit t cancels after adding two such identities. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
variable {q Q Z H l f d x y : ℕ} {A L : Finset ℕ} {t : ZMod q} {h : ℕ → ℕ}

lemma scale_shift {m a : ℕ} (tu : IsUnit t)
    (sol : (h x : ZMod q)*(x : ZMod q)^2 = t)
    (aff : (l : ZMod q) * ((m : ZMod q) - (a : ZMod q)) = (x : ZMod q)) :
    IsUnit ((m : ZMod q) - (a : ZMod q)) ∧
    t * invsq q m a = (h x : ZMod q)*(l : ZMod q)^2 := by
  rw [← aff,mul_pow,← mul_assoc] at sol
  have u : IsUnit ((m : ZMod q) - (a : ZMod q)) := by
    rw [← sol,sq,sq] at tu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right tu)
  refine ⟨u,?_⟩
  rw [invsq,← sol,mul_assoc,← mul_pow,ZMod.mul_inv_of_unit _ u,one_pow,mul_one]

lemma embed_scale (tu : IsUnit t) (pr : 1 < l) (co : q.Coprime l)
    (partx : tag q l x = f) (sol : (h x : ZMod q)*(x : ZMod q)^2 = t) (d : ℕ) :
    IsUnit ((embed q l f d x : ZMod q) - (start q l f d : ZMod q)) ∧
    t * invsq q (embed q l f d x) (start q l f d) = (h x : ZMod q)*(l : ZMod q)^2 := by
  refine scale_shift tu sol ?_
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (embed_mod pr co partx d)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul] at e
  rw [mul_sub,e,add_sub_cancel_right]

def mapQuad (g : ℕ → ℕ) (n : Quad) : Quad := ((g n.1.1,g n.1.2),(g n.2.1,g n.2.2))

lemma entries_map (g : ℕ → ℕ) (n : Quad) :
    entries (mapQuad g n) = (entries n).image g := by
  simp [entries,mapQuad]

lemma image_good {n : Quad} {g : ℕ → ℕ}
    (ok : good n) (sub : n ∈ quads A) (inj : Set.InjOn g ↑A) :
    good (mapQuad g n) := by
  have r := inj.mono (show (entries n : Set ℕ) ⊆ A from mem_quads.mp sub)
  rwa [good,entries_map,card_image_of_injOn r]

lemma image_admissible {n : Quad} {g : ℕ → ℕ} {a : ℕ} (tu : IsUnit t)
    (inj : Set.InjOn g ↑A)
    (scale : ∀ x ∈ A, IsUnit ((g x : ZMod q) - (a : ZMod q)) ∧
      t * invsq q (g x) a = (h x : ZMod q)*(l : ZMod q)^2)
    (sub : n ∈ relevant h A) : admissible q (mapQuad g n) a := by
  obtain ⟨sub',ok⟩ := mem_filter.mp sub
  obtain ⟨inside,eq⟩ := mem_filter.mp sub'
  refine ⟨image_good ok inside inj,?_,?_⟩
  · rw [entries_map]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (scale x (mem_quads.mp inside hx)).1
  obtain ⟨⟨p₁,p₂⟩,p₃,p₄⟩ := (show (n.1.1 ∈ A ∧ n.1.2 ∈ A) ∧
      n.2.1 ∈ A ∧ n.2.2 ∈ A from by simpa only [quads,mem_product] using inside)
  apply tu.mul_left_cancel
  unfold mapQuad
  rw [mul_add,mul_add t,(scale _ p₁).2,(scale _ p₂).2,(scale _ p₃).2,(scale _ p₄).2,
    ← add_mul,← add_mul,← Nat.cast_add,← Nat.cast_add]
  exact congrArg (fun y : ℕ => (y : ZMod q)*(l : ZMod q)^2) eq

#print axioms embed_scale
#print axioms image_admissible
end
end PairEnergy
