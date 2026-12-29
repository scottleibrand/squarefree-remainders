import Rigidity.GradeLaw
import Rigidity.Surplus

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Module
abbrev SplitVec (k : ℕ) := Slot k → ℚ
abbrev SplitSpace (k : ℕ) := Submodule ℚ (SplitVec k)

def axesOf (A : SplitSet k) : SplitSpace k where
  carrier := {x | ∀ i, i ∉ A → x i = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem axesOf_mono {A B : SplitSet k} (h : A ⊆ B) : axesOf A ≤ axesOf B :=
  fun _ hx i hi => hx i (mt (@h i) hi)

theorem single_axis (A : SplitSet k) (v : Slot k) :
    Pi.single v (1 : ℚ) ∈ axesOf A ↔ v ∈ A := by
  refine ⟨fun h => by by_contra e; simpa using h v e,fun h j hj => ?_⟩
  exact Pi.single_eq_of_ne (show j ≠ v from fun e => hj (e.symm ▸ h)) _

theorem axesOf_rank (A : SplitSet k) : finrank ℚ (axesOf A) = A.card := by
  let f : axesOf A →ₗ[ℚ] (A → ℚ) :=
    { toFun x i := x.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    funext i
    by_cases h : i ∈ A
    · exact congrFun e ⟨i,h⟩
    exact (x.property i h).trans (y.property i h).symm
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨fun i => if h : i ∈ A then y ⟨i,h⟩ else 0,fun i hi => by simp [hi]⟩,?_⟩
    funext i
    simp [f]
  simpa using (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq

def flipAxis (v : Slot k) : SplitVec k →ₗ[ℚ] SplitVec k where
  toFun x i := if i = v then -x i else x i
  map_add' := by intro x y; ext i; by_cases h : i = v <;> simp [h,add_comm]
  map_smul' := by intro c x; ext i; by_cases h : i = v <;> simp [h]

theorem flip_twice (v : Slot k) (x : SplitVec k) : flipAxis v (flipAxis v x) = x := by
  funext i
  by_cases h : i = v <;> simp [flipAxis,h]

theorem flip_commute (v u : Slot k) (x : SplitVec k) :
    flipAxis v (flipAxis u x) = flipAxis u (flipAxis v x) := by
  funext i
  by_cases h : i = v <;> by_cases e : i = u <;> simp [flipAxis,h,e] <;> grind

def reflectSpace (v : Slot k) (U : SplitSpace k) := U.comap (flipAxis v)

theorem reflect_rank (v : Slot k) (U : SplitSpace k) :
    finrank ℚ (reflectSpace v U) = finrank ℚ U := by
  let f : reflectSpace v U →ₗ[ℚ] U :=
    { toFun x := ⟨flipAxis v x.val,x.property⟩
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }
  have h : Function.Involutive (flipAxis v) := flip_twice v
  have hi : Function.Injective f :=
    fun _ _ e => Subtype.ext (h.injective (congrArg Subtype.val e))
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨flipAxis v y.val,?_⟩,Subtype.ext (flip_twice v _)⟩
    exact show flipAxis v (flipAxis v y.val) ∈ U by rw [flip_twice]; exact y.property
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq

def axisStable (v : Slot k) (U : SplitSpace k) :=
  ∀ x ∈ U, flipAxis v x ∈ U

theorem axes_stable (v : Slot k) (A : SplitSet k) : axisStable v (axesOf A) := by
  intro x hx j hj
  simp only [flipAxis,LinearMap.coe_mk,AddHom.coe_mk,hx j hj,neg_zero,ite_self]

theorem stable_reflect {v : Slot k} {U : SplitSpace k} (h : axisStable v U) (u : Slot k) :
    axisStable v (reflectSpace u U) := by
  intro x hx
  change flipAxis u (flipAxis v x) ∈ U
  rw [flip_commute]
  exact h _ hx

theorem stable_pair (v u : Slot k) (U : SplitSpace k) (h : v = u ∨ axisStable v U) :
    axisStable v (U ⊓ reflectSpace u U) ∧ axisStable v (U ⊔ reflectSpace u U) := by
  rcases h with rfl|h
  · have he (x) (hx : x ∈ U) : flipAxis v x ∈ reflectSpace v U := by
      change flipAxis v (flipAxis v x) ∈ U
      rwa [flip_twice]
    refine ⟨fun x hx => ⟨hx.2,he x hx.1⟩,fun x hx => ?_⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,add_comm]
    exact Submodule.mem_sup.mpr ⟨_,hb,_,he _ ha,rfl⟩
  refine ⟨fun x hx => ⟨h x hx.1,stable_reflect h u x hx.2⟩,fun x hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h _ ha,_,stable_reflect h u _ hb,rfl⟩

def coveredAxes (U : SplitSpace k) := univ.filter fun v => Pi.single v (1:ℚ) ∈ U

theorem covered_mono {U V : SplitSpace k} (h : U ≤ V) : coveredAxes U ⊆ coveredAxes V :=
  fun _ he => mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp he).2⟩

theorem covered_axes (A : SplitSet k) : coveredAxes (axesOf A) = A := by
  ext i; simp [coveredAxes,single_axis]

theorem stable_axes {U : SplitSpace k} (h : ∀ v, axisStable v U) :
    U = axesOf (coveredAxes U) := by
  refine le_antisymm (fun x hx v hv => ?_) (fun x hx => ?_)
  · by_contra hn
    apply hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : Pi.single v (1:ℚ) = (2*x v)⁻¹ • (x - flipAxis v x) := by
      funext i
      by_cases hi : i = v
      · subst i
        simp [flipAxis,sub_neg_eq_add,← two_mul]
        field_simp
      simp [flipAxis,hi]
    rw [e]
    exact U.smul_mem _ (U.sub_mem hx (h v _ hx))
  have e : x = ∑ v, x v • Pi.single v (1:ℚ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  refine U.sum_mem fun v _ => ?_
  by_cases hv : v ∈ coveredAxes U
  · exact U.smul_mem _ (mem_filter.mp hv).2
  simp [hx v hv]

end
end Rigidity
