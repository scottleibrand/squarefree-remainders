import SmoothSize
import BoxAnswer
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting

/-! Distinct classes leaving exactly the multiples of a prescribed product.
For r mod p use modulus p t with phase B r where t divides B. -/
namespace Protected.Plant
open Finset
open scoped Classical
noncomputable section

structure Block (B : ℕ) (T S : Finset ℕ) (a : ℕ → ℕ) : Prop where
  pos : 0 < B
  tokens : ∀ t ∈ T, t ∣ B
  rows : ∀ d ∈ S, 1 < d ∧ d ∣ B
  gap : ∀ x : ℕ, (∀ d ∈ S, ¬x ≡ a d [MOD d]) ↔ B ∣ x

variable {B p : ℕ} {T S : Finset ℕ} {a : ℕ → ℕ}

lemma assign {A : Finset ℕ} (room : A.card ≤ T.card) :
    ∃ t : ℕ → ℕ, (∀ i ∈ A, t i ∈ T) ∧ Set.InjOn t ↑A := by
  let b := Fin.castLEEmb room
  let t := fun i => if h : i ∈ A then
    (T.orderEmbOfFin rfl) (b (A.equivFin ⟨i,h⟩)) else 0
  refine ⟨t,fun i hi => ?_,?_⟩
  · simp only [t,dite_eq_left hi]
    exact orderEmbOfFin_mem ..
  intro i hi j hj e
  have hi' : i ∈ A := hi
  have hj' : j ∈ A := hj
  simp only [t,dite_eq_left hi',dite_eq_left hj'] at e
  exact congrArg Subtype.val (A.equivFin.injective (b.injective
    ((T.orderEmbOfFin rfl).injective e)))

lemma lock {t : ℕ} (cop : p.Coprime B) (dvd : t ∣ B) (u i : ℕ) :
    B*u ≡ B*i [MOD p*t] ↔ u ≡ i [MOD p] := by
  refine ⟨fun e => Nat.ModEq.cancel_left_of_coprime cop (e.of_dvd (dvd_mul_right p _)),fun e => ?_⟩
  exact (e.mul_left' B).of_dvd (by rw [mul_comm B]; exact Nat.mul_dvd_mul_left _ dvd)

theorem plant (h : Block B T S a) (pr : p.Prime) (cop : p.Coprime B)
    {A : Finset ℕ} (room : A.card ≤ T.card) :
    ∃ (R : Finset ℕ) (b : ℕ → ℕ), (∀ d ∈ R, 1 < d ∧ d ∣ B*p) ∧
      (∀ d ∈ R, ¬p ∣ d → d ∈ S ∧ b d = a d) ∧
      (∀ x : ℕ, (∀ d ∈ R, ¬x ≡ b d [MOD d]) ↔
        ∃ u : ℕ, x = B*u ∧ ∀ i ∈ A, ¬u ≡ i [MOD p]) := by
  obtain ⟨t,inside,inj⟩ := assign room
  let f := fun i => p * t i
  let b := fun d => if e : ∃ i ∈ A, f i = d then B * e.choose else a d
  have e0 (d : ℕ) (nd : ¬p ∣ d) : b d = a d := by
    have no : ¬∃ i ∈ A, f i = d := by
      rintro ⟨i,_,rfl⟩
      exact nd (dvd_mul_right ..)
    simp only [b,dite_eq_right no]
  have e1 (i : ℕ) (hi : i ∈ A) : b (f i) = B*i := by
    have e : ∃ j ∈ A, f j = f i := ⟨i,hi,rfl⟩
    simp only [b,dite_eq_left e]
    exact congrArg (B * ·) (inj e.choose_spec.1 hi
      (Nat.eq_of_mul_eq_mul_left pr.pos e.choose_spec.2))
  have old (d : ℕ) (hd : d ∈ S) := e0 d (fun v =>
    (pr.coprime_iff_not_dvd.mp cop) (v.trans (h.rows d hd).2))
  refine ⟨S ∪ A.image f,b,?_,?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with u|v
    · exact ⟨(h.rows d u).1,(h.rows d u).2.trans (dvd_mul_right ..)⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp v
    have dvd := h.tokens _ (inside i hi)
    exact ⟨pr.one_lt.trans_le (Nat.le_mul_of_pos_right p (Nat.pos_of_dvd_of_pos dvd h.pos)),
      by rw [mul_comm B]; exact Nat.mul_dvd_mul_left p dvd⟩
  · intro d hd nd
    refine ⟨(mem_union.mp hd).resolve_right ?_,e0 d nd⟩
    rintro hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact nd (dvd_mul_right ..)
  intro x
  constructor
  · intro g
    have dv : B ∣ x := (h.gap x).mp fun d hd =>
      (old d hd) ▸ g d (mem_union_left _ hd)
    obtain ⟨u,rfl⟩ := dv
    refine ⟨u,rfl,fun i hi e => g (f i) (mem_union_right _ (mem_image_of_mem _ hi)) ?_⟩
    rw [e1 i hi]
    exact (lock cop (h.tokens _ (inside i hi)) _ _).mpr e
  rintro ⟨u,rfl,w⟩ d hd e
  rcases mem_union.mp hd with left|right
  · rw [old d left] at e
    exact (h.gap _).mpr (dvd_mul_right ..) d left e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp right
  rw [e1 i hi] at e
  exact w i hi ((lock cop (h.tokens _ (inside i hi)) _ _).mp e)

#print axioms plant
end
end Protected.Plant
