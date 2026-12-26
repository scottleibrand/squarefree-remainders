import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! A complete two-variable Fourier sum factors when its weight does.
Restrict an injective additive character along the two CRT axes.
This preserves injectivity and keeps both frequency integers unchanged. -/
namespace PairCRT
open Finset
noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev Kernel (m : ℕ) := ZMod m → ZMod m → ℂ

def transform (F : Kernel m) (ψ : AddChar (ZMod m) ℂ) (c d : ℕ) : ℂ :=
  ∑ v : ZMod m, ∑ j : ZMod m, F v j * ψ (c*v+d*j)

def blend (F : Kernel m) (G : Kernel n) : Kernel (m*n) :=
  fun v j => F v.val j.val * G v.val j.val

theorem val_cast {a b : ℕ} [NeZero b] (dvd : a ∣ b) (x : ℕ) :
    (((x:ZMod b).val:ℕ) : ZMod a) = (x:ZMod a) := by
  rw [ZMod.natCast_val, ZMod.cast_natCast dvd]

theorem blend_cast (F : Kernel m) (G : Kernel n) (v j : ℕ) :
    blend F G v j = F v j * G v j := by
  unfold blend
  rw [val_cast (dvd_mul_right m n), val_cast (dvd_mul_right m n),
    val_cast (dvd_mul_left n m), val_cast (dvd_mul_left n m)]

omit [NeZero m] [NeZero n] in
private theorem split_char (co : m.Coprime n) (ψ : AddChar (ZMod (m*n)) ℂ)
    (inj : Function.Injective ψ) :
    ∃ φ : AddChar (ZMod m) ℂ, Function.Injective φ ∧
    ∃ χ : AddChar (ZMod n) ℂ, Function.Injective χ ∧
      ∀ z, ψ z = φ (ZMod.chineseRemainder co z).1 * χ (ZMod.chineseRemainder co z).2 := by
  let e := ZMod.chineseRemainder co
  let f := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl (ZMod m) (ZMod n))
  let g := e.symm.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod m) (ZMod n))
  refine ⟨ψ.compAddMonoidHom f, ?_, ψ.compAddMonoidHom g, ?_, ?_⟩
  · intro x y h
    change ψ (e.symm (x,0)) = ψ (e.symm (y,0)) at h
    exact congrArg Prod.fst (e.symm.injective (inj h))
  · intro x y h
    change ψ (e.symm (0,x)) = ψ (e.symm (0,y)) at h
    exact congrArg Prod.snd (e.symm.injective (inj h))
  · intro z
    change ψ z = ψ (e.symm ((e z).1,0)) * ψ (e.symm (0,(e z).2))
    rw [← ψ.map_add_eq_mul, ← map_add]
    simp

private theorem sum_pair {M N : Type*} [Fintype M] [Fintype N]
    (f : M → M → ℂ) (g : N → N → ℂ) :
    (∑ v : M × N, ∑ j : M × N, f v.1 j.1 * g v.2 j.2) =
      (∑ v, ∑ j, f v j) * (∑ v, ∑ j, g v j) := by
  simp only [Fintype.sum_prod_type, ← sum_mul_sum]

theorem split_transform (co : m.Coprime n) (F : Kernel m) (G : Kernel n)
    (ψ : AddChar (ZMod (m*n)) ℂ) (inj : Function.Injective ψ) (c d : ℕ) :
    ∃ φ : AddChar (ZMod m) ℂ, Function.Injective φ ∧
    ∃ χ : AddChar (ZMod n) ℂ, Function.Injective χ ∧
      transform (blend F G) ψ c d = transform F φ c d * transform G χ c d := by
  obtain ⟨φ, hi, χ, hj, eq⟩ := split_char co ψ inj
  refine ⟨φ, hi, χ, hj, ?_⟩
  unfold transform
  rw [← sum_pair]
  let e := ZMod.chineseRemainder co
  apply Fintype.sum_equiv e.toEquiv
  intro v
  apply Fintype.sum_equiv e.toEquiv
  intro j
  have crt (x : ZMod (m*n)) : e x = ↑x.val := by
    rw [← map_natCast e, ZMod.natCast_zmod_val]
  change blend F G v j * ψ _ =
    F (e v).1 (e j).1 * φ (c*(e v).1+d*(e j).1) *
      (G (e v).2 (e j).2 * χ (c*(e v).2+d*(e j).2))
  rw [eq]
  change blend F G v j * (φ (e _).1 * χ (e _).2) =
    F (e v).1 (e j).1 * φ _ * (G (e v).2 (e j).2 * χ _)
  simp only [blend, map_add, map_mul, map_natCast, Prod.fst_add, Prod.snd_add,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, crt v, crt j]
  ring

#print axioms PairCRT.split_transform
end
end PairCRT
