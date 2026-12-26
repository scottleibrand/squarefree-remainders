import PairSieveWrap
import PairSievePartition

/-! Sum the per-slice inequality. The common scale D absorbs
harmonic sums, divisor counts and the cost of prime supply. -/
namespace PairSieve
open Finset Real
open scoped Classical
noncomputable section

structure Ready (X : ℕ) (R D : ℝ) : Prop where
  large : 6 ≤ X
  dp : 1 ≤ D
  divisors : ∀ n : ℕ, 0 < n → n ≤ X^2 → (n.divisors.card:ℝ) ≤ D
  harmonic : ∀ H : ℕ, 0 < H → H ≤ X → mass H ≤ D
  primes : ∀ (h : ℕ) (t : ℤ), 0 < h → h ≤ X → t ≠ 0 → t.natAbs ≤ X →
    ∃ P : Finset ℕ, R^2 ≤ P.card*D ∧ ∀ p ∈ P, Auxiliary R h p t

variable {A R D : ℝ} {X U V J H : ℕ} {t : ℤ} {S : Finset (ℕ × ℕ)}

private theorem aggregate (dim : Dimensions R V J) (hj : H ≤ J)
    (dp : 1 ≤ D) (hm : mass H ≤ D) (dv : ((6*t.natAbs).divisors.card:ℝ) ≤ D)
    (W : ℕ → Finset ℕ) (avg : ∑ h ∈ Icc 1 H, 1/√(core (W h):ℝ) ≤
        √(H:ℝ)*(6*t.natAbs).divisors.card*(mass H)^3) :
    ∑ h ∈ Icc 1 H, toll R h (W h) ≤ 2*R^25*D^4 := by
  have rp := dim.pos
  have dn : 0 < D := zero_lt_one.trans_le dp
  have mn := mass_nn H
  have high : √(H:ℝ) ≤ R^7 := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),← pow_mul]
    exact (Nat.cast_le.mpr hj).trans dim.high
  have am := avg.trans (mul_le_mul (mul_le_mul high dv (by positivity) (by positivity))
    (pow_le_pow_left₀ mn hm 3) (by positivity) (by positivity))
  have h4 : mass H ≤ D^4 :=
    hm.trans (by simpa only [pow_one] using pow_le_pow_right₀ dp (show 1 ≤ (4:ℕ) by decide))
  unfold toll
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left h4 (show 0 ≤ R^25 by positivity))
    (mul_le_mul_of_nonneg_left am (show 0 ≤ R^18 by positivity))).trans_eq (by ring)

theorem combine (off : Off A) (ap : 0 < A) (r : Ready X R D)
    (dim : Dimensions R V (X/V^2)) (vu : V ≤ U) (tn : t ≠ 0) (tx : t.natAbs ≤ X)
    (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2) :
    (S.card:ℝ) ≤ 8*(12+262*A)*R^25*D^7 := by
  let H := X/U^2
  have vp := dim.vp
  have hj : H ≤ X/V^2 := Nat.div_le_div_left (Nat.pow_le_pow_left vu _) (by positivity)
  have hx : H ≤ X := Nat.div_le_self _ _
  have hm : mass H ≤ D := by
    rcases Nat.eq_zero_or_pos H with h|h
    · simp [h,mass]
      exact zero_le_one.trans r.dp
    exact r.harmonic _ h hx
  have dv : ((6*t.natAbs).divisors.card:ℝ) ≤ D :=
    r.divisors _ (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr tn)) (by
      rw [sq]
      exact Nat.mul_le_mul r.large tx)
  have rp := dim.pos
  have dn : 0 < D := zero_lt_one.trans_le r.dp
  obtain ⟨W,good,avg⟩ := average H tn
  obtain ⟨f,j,maps,slices⟩ := partition vu valid
  have bound (h : ℕ) (m : h ∈ Icc 1 H) :
      ((S.filter (fun p => f p=h)).card:ℝ) ≤ 4*(12+262*A)*D^3*toll R h (W h) := by
    obtain ⟨hp,hh⟩ := mem_Icc.mp m
    have hu := hh.trans hx
    have cap : (h.divisors.card:ℝ) ≤ D := r.divisors h hp
      (hu.trans (Nat.le_self_pow (by decide : 2 ≠ 0) X))
    obtain ⟨P,many,aux⟩ := r.primes h t hp hu tn tx
    exact cost off ap dim hp (hh.trans hj) tn (good h m) r.dp cap (slices h m) many aux
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  apply (sum_le_sum bound).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (aggregate dim hj r.dp hm dv W avg)
    (by positivity : 0 ≤ 4*(12+262*A)*D^3)).trans_eq (by ring)

end
end PairSieve
