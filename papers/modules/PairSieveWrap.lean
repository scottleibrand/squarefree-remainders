import PairSieveLoss
import PairSieveSlice
import PairSieveSize

/-! Convert the completed Fourier bound into a common per-slice
bound. The two costs to sum are harmonic and inverse-root. -/
namespace PairSieve
open Finset Real
open scoped Classical
noncomputable section

def Off (A : ℝ) :=
  ∀ (h p q : ℕ) (t : ℤ) (W : Finset ℕ) (L K : ℕ),
    0 < h → t ≠ 0 → Good h W t → Aux h p t → Aux h q t → p ≠ q → 0 < L → 0 < K →
      |tent h p q t L K| ≤ (L:ℝ)*K * (A*3^W.card*(core W).divisors.card) *
        ((L:ℝ)*K/((h:ℝ)*p*q) + ((h:ℝ)*p*q + L + K)/Real.sqrt (core W))

def toll (R : ℝ) (h : ℕ) (W : Finset ℕ) :=
  R^25 * (1/(h:ℝ)) + R^18 * (1/√(core W:ℝ))

def Auxiliary (R : ℝ) (h p : ℕ) (t : ℤ) :=
  Aux h p t ∧ R^2 ≤ (p:ℝ) ∧ (p:ℝ) ≤ 16*R^2

variable {A R D : ℝ} {V J h p q : ℕ} {W P : Finset ℕ} {t : ℤ}

private theorem bound_off (off : Off A) (ap : 0 < A) (dim : Dimensions R V J)
    (hp : 0 < h) (hj : h ≤ J) (tn : t ≠ 0) (good : Good h W t)
    (cap : (h.divisors.card:ℝ) ≤ D)
    (pu : Auxiliary R h p t) (qu : Auxiliary R h q t) (ne : p ≠ q) :
    |tent h p q t (4*V) (2*J)| ≤ ((4*V:ℕ):ℝ)*(2*J:ℕ) *
      (262*A*D^3*toll R h W) := by
  have vp := dim.vp
  have jp := dim.jp
  have rp := dim.pos
  have c := off h p q t W (4*V) (2*J) hp tn good pu.1 qu.1 ne (by positivity) (by positivity)
  push_cast at c ⊢
  apply c.trans
  rw [mul_assoc ((4:ℝ)*V*(2*J))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z := dim.zero_cost hp pu.2.1 qu.2.1
  have o := div_le_div_of_nonneg_right
    (dim.other_cost hj (by positivity) (by positivity) pu.2.2 qu.2.2) (sqrt_nonneg (core W))
  have main : (4*V:ℝ)*(2*J)/((h:ℝ)*p*q) + ((h:ℝ)*p*q+4*V+2*J)/√(core W:ℝ)
      ≤ 262*toll R h W := by
    unfold toll
    rw [← mul_div_assoc, ← mul_div_assoc,mul_one,mul_one]
    have nn : 0 ≤ R^25/(h:ℝ) := by positivity
    rw [mul_div_assoc] at o
    linarith only [z,o,nn]
  have co := mul_le_mul_of_nonneg_left (good.loss hp cap) ap.le
  rw [← mul_assoc] at co
  have dn := (Nat.cast_nonneg (α:=ℝ) h.divisors.card).trans cap
  exact (mul_le_mul co main (by positivity) (by positivity)).trans_eq (by ring)

theorem cost {S : Finset (ℕ×ℕ)} {j : ℕ×ℕ → ℕ}
    (off : Off A) (ap : 0 < A) (dim : Dimensions R V J)
    (hp : 0 < h) (hj : h ≤ J) (tn : t ≠ 0) (good : Good h W t)
    (dp : 1 ≤ D) (cap : (h.divisors.card:ℝ) ≤ D)
    (s : Slice h V J t S j) (many : R^2 ≤ P.card*D) (aux : ∀ p ∈ P, Auxiliary R h p t) :
    (S.card:ℝ) ≤ 4*(12+262*A)*D^3*toll R h W := by
  have rp := dim.pos
  have pp : 0 < P.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at many
    exact (not_lt.mpr many) (by positivity)
  have nn : 0 ≤ toll R h W := by unfold toll; positivity
  have dn : 0 < D := lt_of_lt_of_le zero_lt_one dp
  have admiss (p) (m : p ∈ P) : Aux h p t ∧ p < V :=
    ⟨(aux p m).1,Nat.cast_lt.mp ((aux p m).2.2.trans_lt dim.small)⟩
  have db := dim.diagonal hp hj (Nat.cast_pos.mpr pp) many
  have c := slice_bound hp dim.vp dim.jp
    (show 0 ≤ 262*A*D^3*toll R h W by positivity) s pp admiss
    (fun p i q k ne => bound_off off ap dim hp hj tn good cap (aux p i) (aux q k) ne)
  apply c.trans
  have lim : 12*D*(R^25/h) ≤ 12*D^3*toll R h W := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [pow_one] using pow_le_pow_right₀ dp (show 1 ≤ (3:ℕ) by decide)
    · unfold toll
      rw [← mul_div_assoc,mul_one]
      exact le_add_of_nonneg_right (by positivity)
  linarith only [db,lim]

#print axioms cost
end
end PairSieve
