import ModArea
import Mathlib.FieldTheory.Finite.Basic

/-! An elementary upper bound for the number of points modulo P on a
nonzero homogeneous cubic level. Each finite slope costs at most three. -/
namespace PairBound.Modular
open Finset Polynomial
open scoped Classical
noncomputable section

variable {P : ℕ} [Fact P.Prime] {g : Cubic} {K : ℤ}

def residue (P : ℕ) (x : Point) : ZMod P × ZMod P := (x.u,x.v)

def modF (g : Cubic) (x : ZMod P × ZMod P) : ZMod P :=
  g.a*x.1^3 + g.b*x.1^2*x.2 + g.c*x.1*x.2^2 + g.d*x.2^3

lemma agrees {x : Point} (l : g.eval x.u x.v = K) :
    modF g (residue P x) = (K:ZMod P) := by
  simp [← l,modF,residue,Cubic.eval]

omit [Fact P.Prime] in
lemma neighbors {x y : Point} (e : residue P x = residue P y) : near P x y := by
  exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrArg Prod.fst e),
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrArg Prod.snd e)⟩

variable {S : Finset (ZMod P × ZMod P)}

lemma direction_count (kn : (K:ZMod P) ≠ 0) (d : ZMod P)
    (lv : ∀ x ∈ S, modF g x = (K:ZMod P))
    (nz : ∀ x ∈ S, x.2 ≠ 0) (same : ∀ x ∈ S, x.1/x.2 = d) :
    S.card ≤ 3 := by
  let F : Polynomial (ZMod P) := C (modF g (d,1))*X^3 - C (K:ZMod P)
  have ne : F ≠ 0 := by
    intro h
    have z := congrArg (fun f : Polynomial (ZMod P) => f.eval 0) h
    simp [F,kn] at z
  have deg : F.natDegree ≤ 3 := by unfold F; compute_degree!
  have key (x) (hx : x ∈ S) := (div_eq_iff (nz x hx)).mp (same x hx)
  have inj : Set.InjOn Prod.snd (S : Set (ZMod P × ZMod P)) := by
    intro x hx y hy eq
    exact Prod.ext (by rw [key x hx,key y hy,show x.2 = y.2 from eq]) eq
  have sub : (S.image Prod.snd).val ⊆ F.roots := by
    intro v hv
    rw [mem_val,mem_image] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    apply (mem_roots ne).mpr
    change F.eval x.2 = 0
    simp only [F,eval_sub,eval_mul,eval_C,eval_pow,eval_X,← lv x hx,modF,key x hx]
    ring
  have h := (card_le_degree_of_subset_roots sub).trans deg
  rwa [card_image_of_injOn inj] at h

theorem residue_count (kn : (K:ZMod P) ≠ 0) (lv : ∀ x ∈ S, modF g x = (K:ZMod P)) :
    S.card ≤ 4*P := by
  let T := S.filter fun x => x.2 = 0
  let U := S.filter fun x => ¬x.2 = 0
  have l : T.card ≤ P := by
    have inj : Set.InjOn Prod.fst (T : Set (ZMod P × ZMod P)) := by
      intro x hx y hy eq
      exact Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have maps : Set.MapsTo Prod.fst (T : Set (ZMod P × ZMod P)) ↑(univ : Finset (ZMod P)) := fun _ _ => mem_univ _
    simpa only [card_univ,ZMod.card] using card_le_card_of_injOn _ maps inj
  have r : U.card ≤ 3*P := by
    let f := fun x : ZMod P × ZMod P => x.1/x.2
    have maps (x) (_ : x ∈ U) : f x ∈ univ := mem_univ _
    apply (card_le_mul_card_image_of_maps_to maps 3 ?_).trans
    · rw [card_univ,ZMod.card]
    intro d _
    exact direction_count kn d (fun x hx => lv x (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) (fun _ hx => (mem_filter.mp hx).2)
  have h : T.card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end PairBound.Modular
