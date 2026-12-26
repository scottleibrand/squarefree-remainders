import PairSieveMoment
import Mathlib.Tactic.Choose

/-! For any fixed h, an ordered solution (u,v) supplies 2VJ
distinct terms to the nonnegative tent square. The v,j values
determine u uniquely. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section

variable {h V J : ℕ} {P : Finset ℕ} {S : Finset (ℕ×ℕ)} {t : ℤ} {j : ℕ×ℕ → ℕ}

structure Slice (h V J : ℕ) (t : ℤ) (S : Finset (ℕ×ℕ)) (j : ℕ×ℕ → ℕ) : Prop where
  prime : ∀ z ∈ S, z.1.Prime
  big : ∀ z ∈ S, V < z.1
  small : ∀ z ∈ S, z.2 ≤ 2*V
  unit : ∀ z ∈ S, z.2.Coprime h
  bound : ∀ z ∈ S, j z ≤ J
  eq : ∀ z ∈ S, (z.1:ℤ)^2*h-(z.2:ℤ)^2*j z=t

private def mark (j : ℕ×ℕ → ℕ) (z : Site) : Site :=
  ((z.1.2+z.2.1,z.2.1),(j z.1+z.2.2,z.2.2))

private theorem unique (hp : 0 < h) (s : Slice h V J t S j)
    {z w : ℕ×ℕ} (hz : z ∈ S) (hw : w ∈ S) (e : z.2 = w.2) (f : j z = j w) : z=w := by
  have h1 := s.eq z hz
  rw [e,f] at h1
  have he := sub_left_inj.mp (h1.trans (s.eq w hw).symm)
  have eq : z.1^2=w.1^2 := by
    exact_mod_cast mul_right_cancel₀ (show (h:ℤ) ≠ 0 by omega) he
  exact Prod.ext ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq) e

theorem inject (hp : 0 < h) (s : Slice h V J t S j)
    (aux : ∀ p ∈ P, Aux h p t ∧ p < V) :
    (S.card:ℝ)*(2*V)*J*(P.card:ℝ)^2 ≤ ∑ x ∈ sites (4*V) (2*J), value P h t x := by
  let R := S ×ˢ (range (2*V) ×ˢ range J)
  calc
    _ = ∑ _x ∈ R, (P.card:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul]
      simp only [R,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      apply sum_le_sum_of_injOn (mark j)
      · intro z hz w hw e
        obtain ⟨a,b⟩ := Prod.mk.inj e
        obtain ⟨a₁,a₂⟩ := Prod.mk.inj a
        obtain ⟨b₁,b₂⟩ := Prod.mk.inj b
        exact Prod.ext (unique hp s (mem_product.mp hz).1 (mem_product.mp hw).1 (by omega)
          (by omega)) (Prod.ext a₂ b₂)
      · intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨u,r⟩ := mem_product.mp hz
        obtain ⟨a,b⟩ := mem_product.mp r
        have av := mem_range.mp a
        have bj := mem_range.mp b
        have vu := s.small _ u
        have ju := s.bound _ u
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by unfold mark;dsimp;omega),
          mem_range.mpr (by unfold mark;dsimp;omega)⟩,mem_product.mpr
          ⟨mem_range.mpr (by unfold mark;dsimp;omega),mem_range.mpr (by unfold mark;dsimp;omega)⟩⟩
      · intro z hz
        have u := (mem_product.mp hz).1
        have e : (j z.1:ℤ)*(z.1.2:ℤ)^2+t = (z.1.1:ℤ)^2*h := by
          rw [← s.eq _ u];ring
        have wt : weight h t z.1.2 (j z.1) := by
          refine ⟨by rw [Int.natAbs_natCast];exact s.unit _ u,?_⟩
          rw [e]
          exact dvd_mul_left _ _
        simp only [value,mark,Nat.cast_add,add_sub_cancel_right]
        exact (exact_score (s.prime _ u) wt e
          (fun p m => ⟨(aux p m).1,(aux p m).2.trans (s.big _ u)⟩)).symm.le
      · exact fun x _ _ => value_nn _ _ _ x

end
end PairSieve
