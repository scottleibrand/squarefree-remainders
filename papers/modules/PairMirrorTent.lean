import PairMirrorGeometry
import PairSieve

/-! Reflect only the j-coordinate of the tent. On every represented
point this gives (-j)v² + m = h u², so the same exact character score
and the same off-diagonal bound apply with no sign correction. -/
namespace PairMirror
open Finset PairSieve
open scoped Classical
noncomputable section
variable {h m X U V J : ℕ} {P : Finset ℕ} {S : Finset (ℕ×ℕ)} {j : ℕ×ℕ → ℕ}

structure Part (h V J m : ℕ) (S : Finset (ℕ×ℕ)) (j : ℕ×ℕ → ℕ) : Prop where
  prime : ∀ z ∈ S, z.1.Prime
  big : ∀ z ∈ S, V < z.1
  small : ∀ z ∈ S, z.2 ≤ 2*V
  unit : ∀ z ∈ S, z.2.Coprime h
  bound : ∀ z ∈ S, j z ≤ J
  eq : ∀ z ∈ S, z.1^2*h+z.2^2*j z=m

theorem parts (vu : V ≤ U) (valid : ∀ p ∈ S, Row X U V m p.1 p.2) :
    ∃ f j : ℕ×ℕ → ℕ, Set.MapsTo f S (Icc 1 (X/U^2)) ∧
      ∀ h ∈ Icc 1 (X/U^2), Part h V (X/V^2) m (S.filter (fun p => f p=h)) j := by
  choose! f j b using fun p hp => (valid p hp).sum
  refine ⟨f,j,fun p hp => (b p hp).1,?_⟩
  intro h _
  refine ⟨fun p t => (valid p (mem_filter.mp t).1).up,
    fun p t => vu.trans_lt (mem_Ioc.mp (valid p (mem_filter.mp t).1).boxU).1,
    fun p t => (mem_Ioc.mp (valid p (mem_filter.mp t).1).boxV).2,?_,
    fun p t => (mem_Icc.mp (b p (mem_filter.mp t).1).2.1).2,?_⟩
  · intro p t
    obtain ⟨pm,e⟩ := mem_filter.mp t
    apply (valid p pm).vp.coprime_iff_not_dvd.mpr
    intro dv
    apply (valid p pm).free
    rw [← (b p pm).2.2, e]
    exact dvd_add (dvd_mul_of_dvd_right dv _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  intro p t
  obtain ⟨pm,e⟩ := mem_filter.mp t
  rw [← e]
  exact (b p pm).2.2

private def reflect (j : ℕ×ℕ → ℕ) (z : Site) : Site :=
  ((z.1.2+z.2.1,z.2.1),(z.2.2,j z.1+z.2.2))

private theorem unique (hp : 0 < h) (s : Part h V J m S j)
    {z w : ℕ×ℕ} (hz : z ∈ S) (hw : w ∈ S) (e : z.2 = w.2) (f : j z = j w) : z=w := by
  have h1 := s.eq z hz
  rw [e,f] at h1
  have he := Nat.add_right_cancel (h1.trans (s.eq w hw).symm)
  have eq := Nat.eq_of_mul_eq_mul_right hp he
  exact Prod.ext ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq) e

theorem inject (hp : 0 < h) (s : Part h V J m S j)
    (aux : ∀ p ∈ P, Aux h p m ∧ p < V) :
    (S.card:ℝ)*(2*V)*J*(P.card:ℝ)^2 ≤ ∑ x ∈ sites (4*V) (2*J), value P h m x := by
  let R := S ×ˢ (range (2*V) ×ˢ range J)
  calc
    _ = ∑ _x ∈ R, (P.card:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul]
      simp only [R,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      apply sum_le_sum_of_injOn (reflect j)
      · intro z hz w hw e
        obtain ⟨a,b⟩ := Prod.mk.inj e
        obtain ⟨a₁,a₂⟩ := Prod.mk.inj a
        obtain ⟨b₁,b₂⟩ := Prod.mk.inj b
        exact Prod.ext (unique hp s (mem_product.mp hz).1 (mem_product.mp hw).1 (by omega)
          (by omega)) (Prod.ext a₂ b₁)
      · intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨u,r⟩ := mem_product.mp hz
        obtain ⟨a,b⟩ := mem_product.mp r
        have av := mem_range.mp a
        have bj := mem_range.mp b
        have vu := s.small _ u
        have ju := s.bound _ u
        simp only [sites,reflect,mem_product,mem_range]
        omega
      · intro z hz
        have u := (mem_product.mp hz).1
        have e : -(j z.1:ℤ)*(z.1.2:ℤ)^2+m = (z.1.1:ℤ)^2*h := by
          rw [← s.eq _ u]
          push_cast
          ring
        have wt : weight h m z.1.2 (-(j z.1:ℤ)) := by
          refine ⟨by rw [Int.natAbs_natCast];exact s.unit _ u,?_⟩
          rw [e]
          exact dvd_mul_left _ _
        have k := exact_score (P := P) (s.prime _ u) wt e
          (fun p t => ⟨(aux p t).1,(aux p t).2.trans (s.big _ u)⟩)
        have flipped : (z.2.2:ℤ) - ((j z.1:ℤ) + z.2.2) = -(j z.1:ℤ) := by ring
        simpa only [value,reflect,Nat.cast_add,add_sub_cancel_right,flipped] using k.symm.le
      · exact fun x _ _ => value_nn _ _ _ x

#print axioms PairMirror.inject
end
end PairMirror
