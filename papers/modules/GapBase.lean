import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite covering problem with a logarithmic cost. First reductions,
a one-class interval count, and the first differing prime-power digit. -/
namespace WeightedGap
open Finset
noncomputable section
open scoped Classical

def ap (b N D z : ℕ) := (range N).filter (fun i => b+i ≡ z [MOD D])

/-- The discrepancy for one progression in a translated interval is at most one. -/
theorem apBounds (b N D z : ℕ) (hd : 0 < D) :
    N/(D:ℝ)-1 ≤ ((ap b N D z).card:ℝ) ∧
    ((ap b N D z).card:ℝ) ≤ N/(D:ℝ)+1 := by
  have upper : (ap b N D z).card ≤ (range (N/D+1)).card := by
    apply card_le_card_of_injOn (fun i => i/D)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj eq
    have h : i % D = j % D := Nat.ModEq.add_left_cancel' b
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    change i/D=j/D at eq
    calc
      _ = i%D+D*(i/D) := (Nat.mod_add_div ..).symm
      _ = j%D+D*(j/D) := by rw [eq,h]
      _ = _ := Nat.mod_add_div ..
  let u := z+b*(D-1)
  have hu : b+u ≡ z [MOD D] := by
    have h : b+u=z+b*D := by unfold u;rw [Nat.mul_sub,Nat.mul_one];have := Nat.le_mul_of_pos_right b hd;omega
    rw [h]
    exact Nat.add_mul_mod_self_right ..
  have lower : (range (N/D)).card ≤ (ap b N D z).card := by
    apply card_le_card_of_injOn (fun i => u%D+D*i)
    · intro i hi
      have hs := mem_range.mp hi
      have hl := Nat.mul_le_mul_left D (show i+1 ≤ N/D from hs)
      rw [Nat.mul_add, Nat.mul_one] at hl
      have hh := Nat.mod_lt u hd
      have := Nat.mul_div_le N D
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change u%D+D*i < N; omega),?_⟩
      have eq : u%D+D*i ≡ u [MOD D] := by
        change (u%D+D*i)%D = u%D
        rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
      exact (eq.add_left b).trans hu
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [card_range] at upper lower
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    have : N ≤ ((ap b N D z).card+1)*D :=
      (Nat.lt_div_mul_add hd).le.trans (by rw [Nat.add_mul,Nat.one_mul];gcongr)
    exact_mod_cast this
  · exact (Nat.cast_le.mpr upper).trans (by rw [Nat.cast_add,Nat.cast_one];gcongr;exact Nat.cast_div_le)

/-- A projected exclusion at the first differing base-p digit. -/
structure Digit where
  j : ℕ
  v : ℕ
  deriving DecidableEq

def Digit.hit (p : ℕ) (x : ℕ) (c : Digit) : Prop := x ≡ c.v [MOD p^c.j]

def Digit.valid (t p : ℕ) (c : Digit) : Prop :=
  0 < c.j ∧ c.v < p^c.j ∧ c.v ≡ t [MOD p^(c.j-1)] ∧ ¬c.hit p t

theorem level_unique {p t x : ℕ} {c d : Digit} (hc : c.valid t p) (hd : d.valid t p)
    (a : c.hit p x) (b : d.hit p x) : c = d := by
  have no {e f : Digit} (eok : e.valid t p) (fok : f.valid t p)
      (he : e.hit p x) (hf : f.hit p x) : ¬e.j < f.j := by
    intro lt
    apply eok.2.2.2
    have eq := (hf.of_dvd (pow_dvd_pow p (show f.j-1 ≤ f.j by omega))).trans fok.2.2.1
    exact (eq.of_dvd (pow_dvd_pow p (show e.j ≤ f.j-1 by omega))).symm.trans he
  have hj := le_antisymm (le_of_not_gt (no hd hc b a)) (le_of_not_gt (no hc hd a b))
  have hv : c.v = d.v := by
    unfold Digit.hit at a b
    rw [hj] at a
    have he : c.v % p^d.j = d.v % p^d.j := a.symm.trans b
    rw [Nat.mod_eq_of_lt (hj ▸ hc.2.1 : c.v < p^d.j), Nat.mod_eq_of_lt hd.2.1] at he
    exact he
  cases c; cases d; simp_all

def Hits (p x : ℕ) (f : Finset Digit) : Prop := ∃ c ∈ f, c.hit p x

/-- A base progression has already frozen a digits at p. -/
def Fixed (t a D z p : ℕ) : Prop :=
  z ≡ t [MOD p^a] ∧ ∃ d, d.Coprime p ∧ D = d * p^a

def Ready (t : ℕ) (a : ℕ → ℕ) (P : Finset ℕ) (D z : ℕ) : Prop :=
  0 < D ∧ ∀ p ∈ P, Fixed t (a p) D z p

def scale (a p : ℕ) (c : Digit) := p^(c.j-a)

/-- Intersect the current progression with one deeper class. The new
modulus and exact progression are both important for the error term. -/
theorem refine_ap {t D z p : ℕ} {a : ℕ → ℕ} {P : Finset ℕ} {c : Digit}
    (hp : p.Prime) (fresh : p ∉ P) (valid : ∀ q ∈ P, Nat.Prime q)
    (r : Ready t a (insert p P) D z) (ok : c.valid t p) (deep : a p < c.j) :
    ∃ w, Ready t a P (D * scale (a p) p c) w ∧
      ∀ x, x ≡ w [MOD D*scale (a p) p c] ↔ x ≡ z [MOD D] ∧ c.hit p x := by
  obtain ⟨zt,d,cop,hD⟩ := r.2 p (mem_insert_self ..)
  obtain ⟨w,hw,hv⟩ := Nat.chineseRemainder (cop.pow_right c.j) z c.v
  have hm : D*scale (a p) p c = d*p^c.j := by
    unfold scale
    rw [hD,mul_assoc,← pow_add,Nat.add_sub_of_le deep.le]
  have wz : w ≡ z [MOD D] := by
    rw [hD,← Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right _)]
    refine ⟨hw,?_⟩
    have vt := ok.2.2.1.of_dvd (pow_dvd_pow p (show a p ≤ c.j-1 by omega))
    exact ((hv.of_dvd (pow_dvd_pow p deep.le)).trans vt).trans zt.symm
  refine ⟨w,⟨Nat.mul_pos r.1 (Nat.pow_pos hp.pos),?_⟩,?_⟩
  · intro q hq
    obtain ⟨ht,m,hc,eq⟩ := r.2 q (mem_insert_of_mem hq)
    have diff : p ≠ q := by intro h;exact fresh (h ▸ hq)
    refine ⟨(wz.of_dvd (eq.symm ▸ dvd_mul_left _ _)).trans ht,
      m * scale (a p) p c,hc.mul_left (((Nat.coprime_primes hp (valid q hq)).mpr diff).pow_left _),?_⟩
    rw [eq];ring
  · intro x
    rw [hm,← Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right _)]
    constructor
    · rintro ⟨e,f⟩
      have eq := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right c.j)).mp ⟨e,f⟩
      exact ⟨(eq.of_dvd (by rw [← hm]; exact dvd_mul_right ..)).trans wz,f.trans hv⟩
    · rintro ⟨e,f⟩
      exact ⟨(e.of_dvd (hD.symm ▸ dvd_mul_right ..)).trans hw.symm,
        Nat.ModEq.trans f hv.symm⟩

end
end WeightedGap
