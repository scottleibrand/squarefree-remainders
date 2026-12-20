import TwinFixed

/-! Each projective direction has controlled multiplicity because
the two first coordinates have common divisor dividing the shift. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

lemma content_hit {x : Point} (e : eqn false x = h) :
    content (xy x) ∣ h.natAbs := by
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,← e]
  change (↑(x.u.gcd x.v):ℤ) ∣ x.u^2*x.s - x.v^2*x.r
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow (Int.gcd_dvd_left ..) (by decide)) _)
    (dvd_mul_of_dvd_left (dvd_pow (Int.gcd_dvd_right ..) (by decide)) _)

lemma same_direction {x y : Vec} (xp : 0 < x.2) (yp : 0 < y.2)
    (w : wedge x y = 0) (d : content x = content y) : x = y := by
  obtain ⟨a,b⟩ := reduced d xp
  obtain ⟨c,l⟩ := reduced rfl yp
  have tp := content_pos yp
  have z : wedge (divideBy (content y) x) (divideBy (content y) y) = 0 := by
    apply mul_left_cancel₀ (by positivity : (↑(content y):ℤ)^2 ≠ 0)
    rw [reduce_wedge d rfl,w,mul_zero]
  exact (inflate d).symm.trans ((congrArg (mulBy (content y)) (cross_same a c b l z)).trans
    (inflate rfl))

lemma transverse {x y z : Vec} (xp : 0 < x.2) (a : wedge x y = 0)
    (b : wedge x z = 0) : wedge y z = 0 := by
  apply mul_left_cancel₀ xp.ne'
  unfold wedge at *
  linear_combination y.2*b-z.2*a

theorem directions (pos : Positions p S J) (hn : h ≠ 0) (small : h.natAbs.divisors.card ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (hf : Hom n F) (ne : ∃ z, F z ≠ 0) (zero : ∀ i ∈ S, F (xy (p i)) = 0) :
    S.card ≤ n*R := by
  have vp (i) (hi : i ∈ S) : 0 < (xy (p i)).2 := pos.vp i hi
  apply roots hf ne (p:=xy ∘ p) (fun i hi e => (vp i hi).ne' (congrArg Prod.snd e)) zero
  intro i hi U sub line
  have maps : Set.MapsTo (content ∘ xy ∘ p) ↑U ↑h.natAbs.divisors := by
    intro j hj
    exact Nat.mem_divisors.mpr ⟨content_hit (eq j (sub hj)),Int.natAbs_ne_zero.mpr hn⟩
  have inj : Set.InjOn (content ∘ xy ∘ p) ↑U := by
    intro j hj k hk e
    apply pos.one (sub hj) (sub hk)
    exact same_direction (vp j (sub hj)) (vp k (sub hk))
      (transverse (vp i hi) (line j hj) (line k hk)) e
  exact (card_le_card_of_injOn _ maps inj).trans small

lemma joint (pos : Positions p S J) (hn : h ≠ 0) (small : h.natAbs.divisors.card ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (sp : ∀ i ∈ S, 0 < (p i).s)
    (ha : Hom n A) (hb : Hom n B)
    (ne : (∃ z, A z ≠ 0) ∨ (∃ z, B z ≠ 0))
    (m : ∀ i ∈ S, maps A B (p i)) (z : ∀ i ∈ S, B (xy (p i)) = 0) :
    S.card ≤ n*R := by
  rcases ne with a|b
  · apply directions pos hn small eq ha a
    intro i hi
    apply mul_left_cancel₀ (sp i hi).ne'
    rw [← show (p i).r*B (xy (p i)) = _ from m i hi,z i hi,mul_zero,mul_zero]
  exact directions pos hn small eq hb b z

end PairBound.Twins
