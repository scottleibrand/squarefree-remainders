import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- TupleQuestion.lean
/-! The question in mathlib vocabulary, independent of the proof. -/
namespace SquarefreePatterns
open Finset Filter
open scoped Classical

/-- Uniform error term for r-tuples of squarefree shifts in intervals.
Here 1 ≤ b unless H is empty. N may be zero. The infimum is the limit
of the nonincreasing sequence of finite local density products. -/
def claim : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  ∀ (H : Finset ℕ) (b N : ℕ),
  (∀ h ∈ H, h^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
  (∀ h ∈ H, h < b) → b+N ≤ X+1 → N ≤ X →
  |(((range N).filter fun i => ∀ h ∈ H, Squarefree (b+i-h)).card:ℝ) -
    N * (⨅ T : ℕ, ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      (1 - ((H.image fun h => h%(p^2)).card:ℝ)/(p:ℝ)^2))| ≤
    C*(X:ℝ)^(423/709+ε)

end SquarefreePatterns

-- GapBase.lean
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

-- PairTau.lean
/-! A soft uniform bound for signed levels. For a fixed L and all sufficiently
large R, every positive integer ≤ R^L has at most R positive divisors. -/
namespace PairBound
open Finset Filter

lemma exponent_cost (m : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^m ≤ C*2^e := by
  have bound := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) m
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  let C := (N+1)^m
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,fun e => ?_⟩
  by_cases h : e+1 ≤ N
  · exact le_trans (Nat.pow_le_pow_left (by omega : e+1 ≤ N+1) m)
      (Nat.le_mul_of_pos_right C (by positivity))
  have t := hN (e+1) (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(e+1:ℕ):ℝ)^m),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(e+1))] at t
  rw [pow_succ] at t
  have b : ((↑(e+1:ℕ):ℝ)^m) ≤ 2^e := by linarith
  exact le_trans (by exact_mod_cast b : (e+1)^m ≤ 2^e) (Nat.le_mul_of_pos_left _ cp)

lemma divisor_cost (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ m ≤ C*n := by
  obtain ⟨C,cp,h⟩ := exponent_cost m
  refine ⟨C^(2^m),fun n hn => ?_⟩
  let F (p : ℕ) := if p < 2^m then C else 1
  have cost (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^m ≤ F p * p^(n.factorization p) := by
    let e := n.factorization p
    by_cases b : p < 2^m
    · rw [show F p = C by simp [F,b]]
      exact (h e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors hp).two_le _))
    rw [show F p = 1 by simp [F,b],one_mul]
    calc
      _ ≤ (2^e)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = (2^m)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt b) e
  have small : ∏ p ∈ n.primeFactors, F p ≤ C^(2^m) := by
    have sub : n.primeFactors.filter (fun p => p < 2^m) ⊆ range (2^m) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    have c := card_le_card sub
    rw [card_range] at c
    unfold F
    rw [← prod_filter,prod_const]
    exact Nat.pow_le_pow_right cp c
  rw [Nat.card_divisors hn,← prod_pow]
  have q := prod_le_prod₀ (fun p _ => Nat.zero_le ((n.factorization p+1)^m)) cost
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at q
  exact q.trans (Nat.mul_le_mul_right _ small)

def tauCap (M R : ℕ) := ∀ n : ℕ, n ≠ 0 → n ≤ M → n.divisors.card ≤ R

theorem divisor_cap (L : ℕ) : ∀ᶠ R : ℕ in atTop, tauCap (R^L) R := by
  obtain ⟨C,h⟩ := divisor_cost (L+1)
  filter_upwards [eventually_ge_atTop C] with R hR
  intro n hn hi
  have t : n.divisors.card ^ (L+1) ≤ R^(L+1) := by
    rw [pow_succ' R]
    exact (h n hn).trans (Nat.mul_le_mul hR hi)
  by_contra! e
  exact (not_le.mpr (Nat.pow_lt_pow_left e (by omega : L+1 ≠ 0))) t

end PairBound

-- IntKernel.lean
/-! Cofactor extraction for a singular family of rows. Complete a
maximal subfamily to a nonsingular bounded matrix, then vary one
complementary row. -/
namespace ShortKernel
open Finset Matrix
open scoped Classical

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]

lemma column_bound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix κ κ R) (B : κ → R) (small : ∀ i j, |A i j| ≤ B j) :
    |A.det| ≤ (Nat.factorial (Fintype.card κ):R) * ∏ j, B j := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ : Equiv.Perm κ, ∏ j, B j)
  · apply sum_le_sum
    intro σ _
    rw [abs_mul,abs_unit_intCast,one_mul,abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => small (σ j) j)
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

lemma determinant (A : Matrix κ κ ℤ) (H : ℕ) (small : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card κ).factorial*H^(Fintype.card κ) := by
  have s (i j : κ) : |A i j| ≤ (H:ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast small i j
  have h := column_bound A (fun _ => (H:ℤ)) s
  rw [prod_const,card_univ,← Int.natCast_natAbs] at h
  exact_mod_cast h

lemma expansion (A : Matrix κ κ ℤ) (j : κ) (x : κ → ℤ) :
    (A.updateRow j x).det = ∑ i, x i*A.adjugate i j := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  simp [mulVec,dotProduct,mul_comm]

def singular (s : Finset ι) (r : ι → κ → ℤ) :=
  ∀ A : Matrix κ κ ℤ, (∀ i, ∃ t ∈ s, A i = r t) → A.det = 0

theorem short {s : Finset ι} {r : ι → κ → ℤ} {H : ℕ}
    (hp : 1 ≤ H) (small : ∀ t ∈ s, ∀ j, (r t j).natAbs ≤ H) (h : singular s r) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ (∀ j, (v j).natAbs ≤ (Fintype.card κ).factorial*H^(Fintype.card κ)) ∧
      ∀ t ∈ s, ∑ j, r t j*v j = 0 := by
  let ok (T : Finset κ) := ∃ A : Matrix κ κ ℤ, A.det ≠ 0 ∧
    (∀ i j, (A i j).natAbs ≤ H) ∧ ∀ i ∈ T, ∃ t ∈ s, A i = r t
  have empty : ok ∅ := by
    refine ⟨1,by simp,fun i j => ?_,by simp⟩
    rw [one_apply]
    split <;> simp [hp]
  obtain ⟨T,ht,maxi⟩ := (univ.filter ok).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨A,nz,bd,keep⟩ := (mem_filter.mp ht).2
  have miss : ∃ i, i ∉ T := by
    by_contra! all
    exact nz (h A (fun i => keep i (all i)))
  obtain ⟨i,hi⟩ := miss
  refine ⟨fun j => A.adjugate j i,?_,?_,?_⟩
  · intro e
    apply nz
    have ei := expansion A i (A i)
    rw [updateRow_eq_self] at ei
    rw [ei]
    exact sum_eq_zero (fun j _ => by rw [show A.adjugate j i = 0 from congrFun e j,mul_zero])
  · intro j
    dsimp only
    rw [adjugate_apply]
    apply determinant
    intro a b
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split <;> simp [hp]
    exact bd _ _
  intro t ht
  rw [← expansion]
  by_contra e
  have good : ok (insert i T) := by
    refine ⟨A.updateRow i (r t),e,?_,?_⟩
    · intro a b
      rw [updateRow_apply]
      split
      · exact small t ht b
      exact bd a b
    intro a ha
    rcases mem_insert.mp ha with rfl|k
    · exact ⟨t,ht,updateRow_self⟩
    rw [updateRow_ne (by rintro rfl; contradiction : a ≠ i)]
    exact keep a k
  have no := maxi _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_insert_of_notMem hi] at no
  omega

end ShortKernel

-- PairForms.lean
/-! Integral algebra for two large square witnesses. The ratio pair
(u/v,r/s) satisfies u²s−v²r=h in direct orientation. After swapping
the two coordinates it instead satisfies vr²−us²=h. -/
namespace PairBound

structure Point where
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ

def Point.swap (p : Point) : Point := ⟨p.r,p.s,p.u,p.v⟩

def eqn (rev : Bool) (p : Point) : ℤ :=
  if rev then p.v*p.r^2 - p.u*p.s^2 else p.u^2*p.s - p.v^2*p.r

@[simp] lemma swapped (p : Point) : eqn true p.swap = eqn false p := by
  simp only [eqn,Point.swap,ite_true,Bool.false_eq_true,ite_false]
  ring

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Form.det (f : Form) := f.a*f.d - f.b*f.c
def Form.x (f : Form) (u v : ℤ) := f.a*u + f.b*v
def Form.y (f : Form) (u v : ℤ) := f.c*u + f.d*v
def Form.maps (f : Form) (p : Point) := p.r * f.y p.u p.v = p.s * f.x p.u p.v

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (g : Cubic) (u v : ℤ) : ℤ :=
  g.a*u^3 + g.b*u^2*v + g.c*u*v^2 + g.d*v^3

def Form.cubic (f : Form) (rev : Bool) : Cubic :=
  if rev then ⟨-f.c^2,f.a^2-2*f.c*f.d,2*f.a*f.b-f.d^2,f.b^2⟩
  else ⟨f.c,f.d,-f.a,-f.b⟩

lemma direct (f : Form) (u v : ℤ) :
    (f.cubic false).eval u v = u^2*f.y u v - v^2*f.x u v := by
  simp [Form.cubic,Cubic.eval,Form.y,Form.x]
  ring

lemma reverse (f : Form) (u v : ℤ) :
    (f.cubic true).eval u v = v*(f.x u v)^2 - u*(f.y u v)^2 := by
  simp [Form.cubic,Cubic.eval,Form.y,Form.x]
  ring

variable {h : ℤ} {p : Point} {f : Form}

lemma adj (f : Form) (u v : ℤ) :
    f.det*u = f.d*f.x u v - f.b*f.y u v ∧
    f.det*v = f.a*f.y u v - f.c*f.x u v := by
  unfold Form.det Form.x Form.y
  constructor <;> ring

theorem divides_direct (m : f.maps p) (e : eqn false p = h) :
    (f.cubic false).eval p.u p.v ∣ h^2*f.det := by
  let X := f.x p.u p.v
  let Y := f.y p.u p.v
  let F := (f.cubic false).eval p.u p.v
  change p.r*Y = p.s*X at m
  change p.u^2*p.s-p.v^2*p.r = h at e
  have a : F ∣ h*X := by
    refine ⟨p.r,?_⟩
    rw [← e,show F = p.u^2*Y-p.v^2*X from direct ..]
    linear_combination -p.u^2*m
  have b : F ∣ h*Y := by
    refine ⟨p.s,?_⟩
    rw [← e,show F = p.u^2*Y-p.v^2*X from direct ..]
    linear_combination -p.v^2*m
  have au : F ∣ h*f.det*p.u := by
    rw [mul_assoc,(adj f p.u p.v).1,mul_sub,mul_left_comm h f.d,mul_left_comm h f.b]
    exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have av : F ∣ h*f.det*p.v := by
    rw [mul_assoc,(adj f p.u p.v).2,mul_sub,mul_left_comm h f.a,mul_left_comm h f.c]
    exact dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _)
  rw [show h^2*f.det = (h*f.det*p.u)*(p.u*p.s) - (h*f.det*p.v)*(p.v*p.r) by rw [← e];ring]
  exact dvd_sub (dvd_mul_of_dvd_left au _) (dvd_mul_of_dvd_left av _)

theorem divides_reverse (m : f.maps p) (e : eqn true p = h) :
    (f.cubic true).eval p.u p.v ∣ h^3*f.det^2 := by
  let X := f.x p.u p.v
  let Y := f.y p.u p.v
  let F := (f.cubic true).eval p.u p.v
  change p.r*Y = p.s*X at m
  change p.v*p.r^2-p.u*p.s^2 = h at e
  have a : F ∣ h*X^2 := by
    refine ⟨p.r^2,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination p.u*(p.r*Y+p.s*X)*m
  have b : F ∣ h*Y^2 := by
    refine ⟨p.s^2,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination p.v*(p.r*Y+p.s*X)*m
  have c : F ∣ h*(X*Y) := by
    refine ⟨p.r*p.s,?_⟩
    rw [← e,show F = p.v*X^2-p.u*Y^2 from reverse ..]
    linear_combination (p.v*p.r*X+p.u*p.s*Y)*m
  have all (A B : ℤ) : F ∣ h*(A*X+B*Y)^2 := by
    rw [show h*(A*X+B*Y)^2 = h*X^2*A^2 + h*(X*Y)*(2*A*B)+h*Y^2*B^2 by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left c _))
      (dvd_mul_of_dvd_left b _)
  have id : h*f.det = (-f.c*p.r^2-f.d*p.s^2)*X + (f.a*p.r^2+f.b*p.s^2)*Y := by
    rw [← e,show (p.v*p.r^2 - p.u*p.s^2)*f.det =
      (f.det*p.v)*p.r^2-(f.det*p.u)*p.s^2 by ring,
      (adj f p.u p.v).1,(adj f p.u p.v).2]
    unfold X Y
    ring
  rw [show h^3*f.det^2 = h*(h*f.det)^2 by ring,id]
  exact all _ _

theorem divides {rev : Bool} (m : f.maps p) (e : eqn rev p = h) :
    (f.cubic rev).eval p.u p.v ∣ h^3*f.det^2 := by
  cases rev with
  | false =>
    rw [show h^3*f.det^2 = h^2*f.det*(h*f.det) by ring]
    exact dvd_mul_of_dvd_left (divides_direct m e) _
  | true => exact divides_reverse m e

end PairBound

-- TwinRows.lean
/-! Integral column transformations for the two determinants.
The center l is a scaled integer and every operation is exact. -/
namespace PairBound.Twins
open Matrix

def row6 (p : Point) : Fin 6 → ℤ :=
  ![p.v^2*p.s, p.u*p.v*p.s, p.u^2*p.s, p.v^2*p.r, p.u*p.v*p.r, p.u^2*p.r]

def row4 (p : Point) : Fin 4 → ℤ := ![p.v*p.s,p.u*p.s,p.v*p.r,p.u*p.r]

def W6 (c : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -c, c^2, 0, -c^3, -c^4;
     0, 1, -2*c, 0, 3*c^2, 2*c^3;
     0, 0, 1, -1, -2*c, -c^2;
     0, 0, 0, 1, -c, c^2;
     0, 0, 0, 0, 1, -2*c;
     0, 0, 0, 0, 0, 1]

def W4 (c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -c, c^2, c^3;
     0, 1, -2*c, -c^2;
     0, 0, 1, -c;
     0, 0, 0, 1]

lemma det6 (c : ℤ) : (W6 c).det = 1 := by
  have tri : (W6 c).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  rw [det_of_isUpperTriangular tri]
  exact Finset.prod_eq_one fun i _ => by fin_cases i <;> rfl

lemma det4 (c : ℤ) : (W4 c).det = 1 := by
  have tri : (W4 c).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  rw [det_of_isUpperTriangular tri]
  exact Finset.prod_eq_one fun i _ => by fin_cases i <;> rfl

def delta (c : ℤ) (p : Point) := p.u - c*p.v
def err (p : Point) := p.v^2*p.r-p.u^2*p.s
def centered6 (c : ℤ) (p : Point) : Fin 6 → ℤ :=
  let d := delta c p
  ![p.v^2*p.s, d*p.v*p.s, d^2*p.s, err p,
    d*p.v*p.r - c^2*d*p.v*p.s - 2*c*d^2*p.s, d^2*p.r-c^2*d^2*p.s]

def centered4 (c : ℤ) (p : Point) : Fin 4 → ℤ :=
  let d := delta c p
  ![p.v*p.s,d*p.s,p.v*p.r-c^2*p.v*p.s-2*c*d*p.s,d*p.r-c^2*d*p.s]

set_option maxHeartbeats 800000 in
lemma columns6 (c : ℤ) (p : Point) (j : Fin 6) :
    ∑ i, row6 p i * W6 c i j = centered6 c p j := by
  fin_cases j <;> simp [Fin.sum_univ_succ,row6,W6,centered6,delta,err] <;> ring

lemma columns4 (c : ℤ) (p : Point) (j : Fin 4) :
    ∑ i, row4 p i * W4 c i j = centered4 c p j := by
  fin_cases j <;> simp [Fin.sum_univ_succ,row4,W4,centered4,delta] <;> ring

end PairBound.Twins

-- TwinSmall.lean
/-! Column estimates after integral centering. The last column is
allowed to retain its cubic term. -/
namespace PairBound.Twins

structure Narrow (R X H M : ℕ) (c : ℤ) (p : Point) : Prop where
  rp : 0 < R
  hp : 0 < H
  low : M ≤ X
  high : X ≤ M^2
  vp : H ≤ p.v.natAbs
  vq : p.v.natAbs ≤ R*H
  sx : p.s.natAbs ≤ X
  close : (delta c p).natAbs ≤ p.v.natAbs
  l : c.natAbs ≤ M*R
  error : (err p).natAbs ≤ R*(M*H)^2

def rest (c : ℤ) (p : Point) := err p + delta c p^2*p.s
def last (c : ℤ) (p : Point) := rest c p + 2*c*delta c p*p.v*p.s

lemma id4a (c : ℤ) (p : Point) : p.v * centered4 c p 2 = rest c p := by
  simp [centered4,rest,err,delta]; ring

lemma id4b (c : ℤ) (p : Point) : p.v^2 * centered4 c p 3 = delta c p * last c p := by
  simp [centered4,last,rest,err,delta]; ring

lemma id6a (c : ℤ) (p : Point) : p.v * centered6 c p 4 = delta c p * rest c p := by
  simp [centered6,rest,err,delta]; ring

lemma id6b (c : ℤ) (p : Point) : p.v^2 * centered6 c p 5 = delta c p^2 * last c p := by
  simp [centered6,last,rest,err,delta]; ring

variable {R H X M : ℕ} {c : ℤ} {p : Point}

lemma Narrow.delta_bound (n : Narrow R X H M c p) :
    (delta c p).natAbs ≤ R*H := n.close.trans n.vq

lemma Narrow.rest_bound (n : Narrow R X H M c p) :
    (rest c p).natAbs ≤ 2*R^2*H^2*M^2 := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_pow]
  apply (Nat.add_le_add n.error (Nat.mul_le_mul
    (Nat.pow_le_pow_left n.delta_bound 2) (n.sx.trans n.high))).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)) _).trans
  exact le_of_eq (by ring)

lemma Narrow.last_bound (n : Narrow R X H M c p) :
    (last c p).natAbs ≤ 4*R^3*H^2*M*X := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide]
  have l : 2*R^2*H^2*M^2 ≤ 2*R^3*H^2*(M*X) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right rp (by decide)))) (by rw [sq];exact Nat.mul_le_mul_left _ n.low)
  apply (Nat.add_le_add (n.rest_bound.trans l) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ n.l)
      n.delta_bound) n.vq) n.sx)).trans
  exact le_of_eq (by ring)

lemma Narrow.fourA (n : Narrow R X H M c p) :
    (centered4 c p 2).natAbs ≤ 2*R^2*H*M^2 := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  rw [← Int.natAbs_mul,id4a]
  exact n.rest_bound.trans_eq (by ring)

lemma Narrow.fourB (n : Narrow R X H M c p) :
    (centered4 c p 3).natAbs ≤ 4*R^3*H*M*X := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← mul_assoc,← sq,← Int.natAbs_pow,← Int.natAbs_mul,id4b,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close (n.last_bound.trans_eq (by ring))

lemma Narrow.sixA (n : Narrow R X H M c p) :
    (centered6 c p 4).natAbs ≤ 2*R^2*H^2*M^2 := by
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← Int.natAbs_mul,id6a,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close n.rest_bound

lemma Narrow.sixB (n : Narrow R X H M c p) :
    (centered6 c p 5).natAbs ≤ 4*R^3*H^2*M*X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n.hp.trans_le n.vp) (n:=2))
  rw [← Int.natAbs_pow,← Int.natAbs_mul,id6b,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left n.close 2) n.last_bound

end PairBound.Twins

-- TwinBound.lean
/-! Exact determinant bounds before removing column scale factors. -/
namespace PairBound.Twins
open Finset Matrix

lemma nat_bound {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℤ) (B : κ → ℕ)
    (small : ∀ i j, (A i j).natAbs ≤ B j) :
    A.det.natAbs ≤ (Fintype.card κ).factorial * ∏ j, B j := by
  have s (i j : κ) : |A i j| ≤ (B j:ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast small i j
  have h := ShortKernel.column_bound A (fun j => (B j:ℤ)) s
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

variable {R H X M : ℕ} {c : ℤ} {p : Point}

def cost4 (R X H M : ℕ) : Fin 4 → ℕ :=
  ![R*H*X,R*H*X,2*R^2*H*M^2,4*R^3*H*M*X]

def cost6 (R X H M : ℕ) : Fin 6 → ℕ :=
  ![(R*H)^2*X,(R*H)^2*X,(R*H)^2*X,R*(M*H)^2,2*R^2*H^2*M^2,4*R^3*H^2*M*X]

lemma Narrow.each4 (n : Narrow R X H M c p) (j : Fin 4) :
    (centered4 c p j).natAbs ≤ cost4 R X H M j := by
  fin_cases j
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.vq n.sx
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.delta_bound n.sx
  · exact n.fourA
  exact n.fourB

lemma Narrow.each6 (n : Narrow R X H M c p) (j : Fin 6) :
    (centered6 c p j).natAbs ≤ cost6 R X H M j := by
  fin_cases j
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.vq 2) n.sx
  · simpa [centered6,cost6,sq,Int.natAbs_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul n.delta_bound n.vq) n.sx
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.delta_bound 2) n.sx
  · exact n.error
  · exact n.sixA
  exact n.sixB

theorem centered_bound4 (q : Fin 4 → Point) (small : ∀ i, Narrow R X H M c (q i)) :
    (Matrix.of (fun i => centered4 c (q i))).det.natAbs ≤ 192*R^7*H^4*M^3*X^3 := by
  apply (nat_bound _ (cost4 R X H M) (fun i => (small i).each4)).trans_eq
  simp [cost4,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem centered_bound6 (q : Fin 6 → Point) (small : ∀ i, Narrow R X H M c (q i)) :
    (Matrix.of (fun i => centered6 c (q i))).det.natAbs ≤ 5760*R^12*H^12*M^5*X^4 := by
  apply (nat_bound _ (cost6 R X H M) (fun i => (small i).each6)).trans_eq
  simp [cost6,Fin.prod_univ_succ,Nat.factorial]
  ring

end PairBound.Twins

-- TwinIntegral.lean
/-! Column scalings for arbitrary unequal ranges of q and r. -/
namespace PairBound.Twins
open Finset Matrix

def rescale (D E M : ℕ) (p : Point) : Point :=
  ⟨↑(M*E)*p.u,D*p.v,↑(M*E:ℕ)^2*p.r,(D:ℤ)^2*p.s⟩

def multiplier4 (D L : ℤ) : Fin 4 → ℤ := ![D^3,D^2*L,D*L^2,L^3]
def multiplier6 (D L : ℤ) : Fin 6 → ℤ :=
  ![D^4,D^3*L,D^2*L^2,D^2*L^2,D*L^3,L^4]

lemma scale4 (D E M : ℕ) (p : Point) (j : Fin 4) :
    row4 (rescale D E M p) j = multiplier4 D ↑(M*E:ℕ) j * row4 p j := by
  fin_cases j <;> simp [row4,multiplier4,rescale] <;> ring

lemma scale6 (D E M : ℕ) (p : Point) (j : Fin 6) :
    row6 (rescale D E M p) j = multiplier6 D ↑(M*E:ℕ) j * row6 p j := by
  fin_cases j <;> simp [row6,multiplier6,rescale] <;> ring

lemma det_scale {κ : Type} [DecidableEq κ] [Fintype κ]
    (A : Matrix κ κ ℤ) (w : κ → ℤ) (W : Matrix κ κ ℤ) (one : W.det = 1)
    (B : Matrix κ κ ℤ)
    (h : ∀ i j, ∑ k, (w k*A i k)*W k j = B i j) :
    B.det = (∏ k, w k)*A.det := by
  have e : B = Matrix.of (fun i k => w k*A i k) * W :=
    Matrix.ext (fun i j => (h i j).symm)
  rw [e,Matrix.det_mul,one,mul_one,det_mul_row]

lemma integral4 (D E M : ℕ) (c : ℤ) (p : Fin 4 → Point) :
    (Matrix.of (fun i => centered4 c (rescale D E M (p i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^6*(Matrix.of (fun i => row4 (p i))).det := by
  have m : ∏ j, multiplier4 D ↑(M*E:ℕ) j = (↑(M*(D*E):ℕ):ℤ)^6 := by
    simp [multiplier4,Fin.prod_univ_succ];ring
  rw [← m]
  apply det_scale _ _ _ (det4 c)
  intro i j
  simp only [Matrix.of_apply,← scale4]
  exact columns4 ..

lemma integral6 (D E M : ℕ) (c : ℤ) (p : Fin 6 → Point) :
    (Matrix.of (fun i => centered6 c (rescale D E M (p i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^12*(Matrix.of (fun i => row6 (p i))).det := by
  have m : ∏ j, multiplier6 D ↑(M*E:ℕ) j = (↑(M*(D*E):ℕ):ℤ)^12 := by
    simp [multiplier6,Fin.prod_univ_succ];ring
  rw [← m]
  apply det_scale _ _ _ (det6 c)
  intro i j
  simp only [Matrix.of_apply,← scale6]
  exact columns6 ..

end PairBound.Twins

-- TwinZero.lean
/-! Actual vanishing of the two determinants. The relative sizes of
D and E are unrestricted. -/
namespace PairBound.Twins
open Finset Matrix

variable {D E R X M : ℕ} {c : ℤ}

theorem vanish6 {p : Fin 6 → Point}
    (small : ∀ i, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 5760*R^12*X^4 < M^7) :
    (Matrix.of (fun i => row6 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound6 _ small
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 5760*R^12*H^12*M^5*X^4 < (M*H)^12 := by
    calc
      _ = 5760*R^12*X^4*(H^12*M^5) := by ring
      _ < M^7*(H^12*M^5) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  exact strict.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans e)

theorem vanish4 {p : Fin 4 → Point}
    (small : ∀ i, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 192*R^7*X^3 < (D*E)^2*M^3) :
    (Matrix.of (fun i => row4 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound4 _ small
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 192*R^7*H^4*M^3*X^3 < (M*H)^6 := by
    calc
      _ = 192*R^7*X^3*(H^4*M^3) := by ring
      _ < H^2*M^3*(H^4*M^3) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  exact strict.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans e)

variable {ι : Type} {S : Finset ι} {p : ι → Point}

lemma singular6 (small : ∀ i ∈ S, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 5760*R^12*X^4 < M^7) : ShortKernel.singular S (row6 ∘ p) := by
  intro A h
  choose f hf he using h
  have e : A = Matrix.of fun i => row6 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => small _ (hf i)) budget

lemma singular4 (small : ∀ i ∈ S, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 192*R^7*X^3 < (D*E)^2*M^3) : ShortKernel.singular S (row4 ∘ p) := by
  intro A h
  choose f hf he using h
  have e : A = Matrix.of fun i => row4 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => small _ (hf i)) budget

end PairBound.Twins

-- FormBinary.lean
/-! Elementary homogeneous binary forms. The degree is an upper index,
so the zero form is homogeneous of any degree. -/
namespace Binary

abbrev Vec := ℤ × ℤ
abbrev Fn := Vec → ℤ

def Hom : ℕ → Fn → Prop
  | 0, F => ∀ x, F x = F (0,0)
  | n+1, F => ∃ G H : Fn, Hom n G ∧ Hom n H ∧ ∀ x, F x = x.1*G x + x.2*H x

variable {m n : ℕ} {F G : Fn}

lemma constant (c : ℤ) : Hom 0 (fun _ => c) := fun _ => rfl

lemma zero (n : ℕ) : Hom n (fun _ => 0) := by
  induction n with
  | zero => exact constant 0
  | succ _ ih => exact ⟨_,_,ih,ih,fun x => by simp⟩

lemma lin (a b : ℤ) : Hom 1 (fun x => a*x.1+b*x.2) :=
  ⟨_,_,constant a,constant b,fun _ => by ring⟩

lemma fst : Hom 1 Prod.fst := by simpa using lin 1 0
lemma snd : Hom 1 Prod.snd := by simpa using lin 0 1

lemma Hom.add (hf : Hom n F) (hg : Hom n G) : Hom n (fun z => F z + G z) := by
  induction n generalizing F G with
  | zero => exact fun z => by dsimp only; rw [show F z = _ from hf z,show G z = _ from hg z]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := hf
    obtain ⟨u,v,hu,hv,e⟩ := hg
    exact ⟨_,_,ih ha hu,ih hb hv,fun x => by dsimp only; rw [h x,e x];ring⟩

lemma Hom.scale (hf : Hom n F) (b : ℤ) : Hom n (fun z => b*F z) := by
  induction n generalizing F with
  | zero => exact fun z => by dsimp only; rw [show F z = _ from hf z]
  | succ n ih =>
    obtain ⟨a,c,ha,hc,h⟩ := hf
    exact ⟨_,_,ih ha,ih hc,fun x => by dsimp only; rw [h x];ring⟩

lemma Hom.sub (hf : Hom n F) (hg : Hom n G) : Hom n (fun z => F z-G z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Hom.mul (hf : Hom n F) (hg : Hom m G) : Hom (n+m) (fun z => F z * G z) := by
  induction n generalizing F with
  | zero =>
    have e : F = (fun _ => F (0,0)) := funext (fun x => hf x)
    rw [zero_add,e]
    exact hg.scale _
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := hf
    rw [Nat.succ_add]
    exact ⟨_,_,ih ha,ih hb,fun x => by dsimp only; rw [h x];ring⟩

lemma Hom.power (hf : Hom 1 F) (d : ℕ) : Hom d (fun z => F z ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact constant 1
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

def wedge (v x : Vec) : ℤ := v.2*x.1 - v.1*x.2

lemma hom_wedge (v : Vec) : Hom 1 (wedge v) := by
  unfold wedge
  simpa only [neg_mul,sub_eq_add_neg] using lin v.2 (-v.1)

lemma wedge_self (v : Vec) : wedge v v = 0 := by unfold wedge;ring

lemma wedge_sub (v x y : Vec) : wedge v (x-y) = wedge v x - wedge v y := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma const_eq {f : Fn} (hf : Hom 0 f) (x y : Vec) : f x = f y :=
  (hf x).trans (hf y).symm

end Binary

-- FormDivide.lean
/-! A single integral divided-difference identity. Its two versions
respectively use a primitive linear change and the second coordinate. -/
namespace Binary

variable {F L : Fn} {n : ℕ} {v : Vec} {c a b : ℤ}

theorem divide (hf : Hom (n+1) F) (hl : Hom 1 L)
    (u : ∀ z : Vec, c*z.1 = v.1*L z + a*wedge v z)
    (w : ∀ z : Vec, c*z.2 = v.2*L z + b*wedge v z) :
    ∃ G : Fn, Hom n G ∧ ∀ z, c^(n+1)*F z = F v*L z^(n+1) + wedge v z*G z := by
  induction n generalizing F with
  | zero =>
    obtain ⟨P,Q,hp,hq,e⟩ := hf
    refine ⟨_,constant (a*P v+b*Q v),?_⟩
    intro z
    rw [e z,e v,const_eq hp z v,const_eq hq z v]
    linear_combination P v*u z + Q v*w z
  | succ n ih =>
    obtain ⟨P,Q,hp,hq,e⟩ := hf
    obtain ⟨p,ip,ep⟩ := ih hp
    obtain ⟨q,iq,eq⟩ := ih hq
    have h : Hom (n+1) (fun z => z.1*p z + z.2*q z) := ⟨p,q,ip,iq,fun _ => rfl⟩
    refine ⟨_,((hl.power (n+1)).scale (a*P v+b*Q v)).add (h.scale c),?_⟩
    intro z
    rw [e z,e v]
    linear_combination c*z.1*ep z + c*z.2*eq z +
      P v*L z^(n+1)*u z + Q v*L z^(n+1)*w z

theorem primitive_divide (hf : Hom (n+1) F) (hp : IsCoprime v.1 v.2) :
    ∃ L G : Fn, Hom n G ∧ ∀ z, F z = F v*L z^(n+1) + wedge v z*G z := by
  obtain ⟨r,s,h⟩ := hp
  have l := lin r s
  obtain ⟨G,hg,g⟩ := divide (v:=v) (c:=1) (a:=s) (b:=-r) hf l
    (fun z => by unfold wedge; linear_combination -z.1*h)
    (fun z => by unfold wedge; linear_combination -z.2*h)
  exact ⟨_,G,hg,fun z => by simpa only [one_pow,one_mul] using g z⟩

theorem second_divide (hf : Hom (n+1) F) (v : Vec) :
    ∃ G : Fn, Hom n G ∧ ∀ z : Vec,
      v.2^(n+1)*F z = F v*z.2^(n+1) + wedge v z*G z :=
  divide (a:=1) (b:=0) hf snd (fun z => by unfold wedge; ring) (fun z => by ring)

end Binary

-- FormMod.lean
/-! Elementary modular grouping. A primitive zero modulo an arbitrary
modulus can serve as the pivot. Recurse after grouping by a divisor. -/
namespace Binary
open Finset

variable {N : ℕ} {a b : ℤ}

lemma drop_gcd (nz : N ≠ 0) (dv : (N:ℤ) ∣ a*b) :
    (↑(N/N.gcd a.natAbs):ℤ) ∣ b := by
  have pos := Nat.gcd_pos_of_pos_left a.natAbs (Nat.pos_of_ne_zero nz)
  have g := Nat.gcd_dvd_left N a.natAbs
  have h := Nat.gcd_dvd_right N a.natAbs
  have d := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul,Int.natAbs_natCast] at d
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rwa [Nat.mul_div_cancel' g,← mul_assoc,Nat.mul_div_cancel' h]

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn} {n B : ℕ}

theorem arithmetic (hf : Hom n F) (nz : N ≠ 0)
    (pr : ∀ i ∈ S, IsCoprime (p i).1 (p i).2)
    (hit : ∀ i ∈ S, (N:ℤ) ∣ F (p i))
    (cap : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (N:ℤ) ∣ F (p i-p j)) → T.card ≤ B) :
    S.card ≤ B*N.divisors.card^n := by
  induction n generalizing S F N with
  | zero =>
    rw [pow_zero,mul_one]
    exact cap S (Subset.refl S) (fun i hi _ _ => by rw [const_eq hf _ (p i)];exact hit i hi)
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨L,G,hg,e⟩ := primitive_divide hf (pr i hi)
    let d (j : ι) := N.gcd (wedge (p i) (p j)).natAbs
    have maps (j) (_ : j ∈ S) : d j ∈ N.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,nz⟩
    rw [pow_succ,← mul_assoc]
    apply card_le_mul_card_image_of_maps_to maps
    intro g h
    have gn := (Nat.mem_divisors.mp h).1
    let T := S.filter (fun j => d j = g)
    have sub : T ⊆ S := filter_subset ..
    have gnz : N/g ≠ 0 := ne_zero_of_dvd_ne_zero nz (Nat.div_dvd_of_dvd gn)
    have dd (j : ι) (hj : j ∈ T) : (g:ℤ) ∣ wedge (p i) (p j) := by
      rw [← (mem_filter.mp hj).2,← Int.dvd_natAbs,Int.natCast_dvd_natCast]
      exact Nat.gcd_dvd_right ..
    have step (j : ι) (hj : j ∈ T) : (↑(N/g):ℤ) ∣ G (p j) := by
      rw [← (mem_filter.mp hj).2]
      apply drop_gcd nz
      rw [eq_sub_of_add_eq' (e (p j)).symm]
      exact dvd_sub (hit j (sub hj)) (dvd_mul_of_dvd_left (hit i hi) _)
    have z := Nat.divisors_subset_of_dvd nz (Nat.div_dvd_of_dvd gn)
    apply le_trans _ (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (card_le_card z) n))
    apply ih hg gnz (fun j hj => pr j (sub hj)) step
    intro U hu hU
    apply cap U (hu.trans sub)
    intro j hj k hk
    rw [e]
    apply dvd_add (dvd_mul_of_dvd_left (hit i hi) _)
    have dv : (g:ℤ) ∣ wedge (p i) (p j-p k) := by
      rw [wedge_sub];exact dvd_sub (dd j (hu hj)) (dd k (hu hk))
    have m := mul_dvd_mul dv (hU j hj k hk)
    rwa [← Nat.cast_mul,Nat.mul_div_cancel' gn] at m

end Binary

-- FormBuckets.lean
/-! Dyadic labels of signed (integral) determinants and four ordinary
height bins. The zero determinant gets its own label. -/
namespace Binary
open Finset

lemma division {u v b : ℤ} (bp : 0 < b) (eq : u/b = v/b) : (u-v).natAbs < b.natAbs := by
  have bound (x : ℤ) : x < x/b*b+b := by
    rw [show x/b*b+b = (x/b+1)*b by ring]
    exact (Int.ediv_lt_iff_lt_mul bp).mp (by omega)
  have a := bound u
  have c := Int.ediv_mul_le u bp.ne'
  rw [eq] at a c
  have e := Int.ediv_mul_le v bp.ne'
  have h := bound v
  omega

def height (b x : ℤ) := (4*x-1)/b

lemma in_height {x b : ℤ} (xp : 0 < x) (le : x ≤ b) :
    height b x ∈ Icc (0:ℤ) 3 := by
  have bp := xp.trans_le le
  exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) bp.le,by
    have := Int.ediv_lt_of_lt_mul bp (by omega : 4*x-1 < 4*b)
    unfold height;omega⟩

lemma height_diff {x y b : ℤ} (bp : 0 < b) (e : height b x = height b y) :
    4*(x-y).natAbs ≤ b.natAbs := by
  have := division bp e
  omega

def label (J : ℕ) (x : ℤ) : ℕ × ℤ :=
  if x = 0 then (J,0) else (Nat.log 2 x.natAbs,8*x/↑(2^Nat.log 2 x.natAbs:ℕ))

def labels (J : ℕ) := insert (J,(0:ℤ)) (range J ×ˢ Icc (-16:ℤ) 15)

lemma card_labels (J : ℕ) : (labels J).card ≤ 32*J+1 := by
  apply (card_insert_le ..).trans
  rw [card_product,card_range,Int.card_Icc,show ((15:ℤ)+1- -16).toNat = 32 by decide,mul_comm]

variable {J : ℕ} {u v : ℤ} {c : ℕ × ℤ}

lemma in_labels (small : u.natAbs < 2^J) : label J u ∈ labels J := by
  by_cases e : u = 0
  · simp [label,e,labels]
  let k := Nat.log 2 u.natAbs
  have h := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr e) small
  have bound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u.natAbs
  rw [pow_succ] at bound
  simp only [label,ite_eq_right e]
  apply mem_insert_of_mem
  apply mem_product.mpr
  have p : (0:ℤ) < ↑(2^k:ℕ) := by positivity
  have l : u.natAbs < 2^k*2 := bound
  have a := (Int.le_ediv_iff_mul_le p).mpr (by omega : -16*↑(2^k:ℕ) ≤ 8*u)
  have b := (Int.ediv_lt_iff_lt_mul p).mpr (by omega : 8*u < 16*↑(2^k:ℕ))
  exact ⟨mem_range.mpr h,mem_Icc.mpr ⟨a,Int.le_sub_one_of_lt b⟩⟩

lemma at_zero (small : u.natAbs < 2^J) (e : label J u = c) (l : c.1 = J) :
    u = 0 := by
  by_contra ne
  have h := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr ne) small
  rw [← e] at l
  simp only [label,ite_eq_right ne] at l
  exact h.ne l

lemma at_scale (e : label J u = c) (l : c.1 ≠ J) :
    2^c.1 ≤ u.natAbs ∧ 8*u/↑(2^c.1:ℕ) = c.2 := by
  subst c
  have ne : u ≠ 0 := by intro eq; simp [label,eq] at l
  simp only [label,ite_eq_right ne]
  exact ⟨Nat.pow_log_le_self _ (Int.natAbs_ne_zero.mpr ne),trivial⟩

lemma scale_diff (a : label J u = c) (b : label J v = c) (l : c.1 ≠ J) :
    8*(u-v).natAbs ≤ 2^c.1 := by
  have h := division (by positivity : (0:ℤ) < ↑(2^c.1:ℕ))
    ((at_scale a l).2.trans (at_scale b l).2.symm)
  rw [Int.natAbs_natCast] at h
  omega

end Binary

-- FormSmall.lean
/-! The numerical estimates entering one step of the real partition. -/
namespace Binary

variable {F G : Fn} {d w B M : ℕ} {v x z : Vec}

theorem shrink (e : v.2^d*F x = F v*x.2^d + wedge v x*G x)
    (h : w*(F v).natAbs ≤ B) (k : w*(F x).natAbs ≤ B)
    (small : x.2.natAbs ≤ v.2.natAbs) (min : M ≤ (wedge v x).natAbs) :
    w*M*(G x).natAbs ≤ 2*B*v.2.natAbs^d := by
  have eq := eq_sub_of_add_eq' e.symm
  have t := Int.natAbs_sub_le (v.2^d*F x) (F v*x.2^d)
  rw [← eq] at t
  simp only [Int.natAbs_mul,Int.natAbs_pow] at t
  calc
    _ ≤ w*((wedge v x).natAbs*(G x).natAbs) := by rw [mul_assoc]; gcongr
    _ ≤ w*(v.2.natAbs^d*(F x).natAbs+(F v).natAbs*x.2.natAbs^d) := Nat.mul_le_mul_left _ t
    _ = w*(F x).natAbs*v.2.natAbs^d + w*(F v).natAbs*x.2.natAbs^d := by ring
    _ ≤ B*v.2.natAbs^d+B*v.2.natAbs^d := Nat.add_le_add
        (Nat.mul_le_mul_right _ k) (Nat.mul_le_mul h (Nat.pow_le_pow_left small _))
    _ = _ := by ring

lemma narrow_pow {a b d : ℕ} (dp : 0 < d) (le : 4*a ≤ b) :
    4*a^d ≤ b^d := by
  have r := Nat.pow_le_pow_left le d
  rw [mul_pow] at r
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow dp.ne' 4)).trans r

theorem tight (dp : 0 < d) (vp : 0 < v.2)
    (e : v.2^d*F z = F v*z.2^d + wedge v z*G z)
    (h : w*(F v).natAbs ≤ B) (sz : 4*z.2.natAbs ≤ v.2.natAbs)
    (t : wedge v z = 0 ∨
      (8*(wedge v z).natAbs ≤ M ∧ w*M*(G z).natAbs ≤ 2*B*v.2.natAbs^d)) :
    2*w*(F z).natAbs ≤ B := by
  have a : 4*w*((F v).natAbs*z.2.natAbs^d) ≤ B*v.2.natAbs^d := by
    apply le_trans _ (Nat.mul_le_mul h (narrow_pow dp sz))
    exact le_of_eq (by ring)
  have b : 4*w*((wedge v z).natAbs*(G z).natAbs) ≤ B*v.2.natAbs^d := by
    rcases t with r|⟨u,k⟩
    · simp [r]
    have l : 2*(4*w*((wedge v z).natAbs*(G z).natAbs)) ≤ 2*B*v.2.natAbs^d := by
      rw [show 2*(4*w*((wedge v z).natAbs*(G z).natAbs)) =
        w*(8*(wedge v z).natAbs)*(G z).natAbs by ring]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)).trans k
    rw [mul_assoc 2] at l
    omega
  have l := Int.natAbs_add_le (F v*z.2^d) (wedge v z*G z)
  rw [← e] at l
  simp only [Int.natAbs_mul,Int.natAbs_pow] at l
  have r : 4*w*(v.2.natAbs^d*(F z).natAbs) ≤ 2*(B*v.2.natAbs^d) := by
    apply (Nat.mul_le_mul_left _ l).trans
    rw [mul_add,two_mul]
    exact Nat.add_le_add a b
  have bp := Int.natAbs_pos.mpr vp.ne'
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*v.2.natAbs^d)
  convert r using 1 <;> ring

end Binary

-- FormArch.lean
/-! Real partition for any homogeneous binary form, with no height
hypothesis on the coefficients. The multiplier w also permits weight
zero in a class of collinear vectors. -/
namespace Binary
open Finset

def regions (J : ℕ) := 4*(32*J+1)
def factor (d : ℕ) := if d = 0 then 1 else 2

lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; split <;> decide

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn} {n B J w U : ℕ}

def bounded (p : ι → Vec) (S : Finset ι) (J : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, (wedge (p i) (p j)).natAbs < 2^J

theorem arch (hf : Hom n F)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (hit : ∀ i ∈ S, w*(F (p i)).natAbs ≤ B)
    (cap : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T,
      factor n*w*(F (p i-p j)).natAbs ≤ B) → T.card ≤ U) :
    S.card ≤ U*(regions J)^n := by
  induction n generalizing S F w B with
  | zero =>
    rw [pow_zero,mul_one]
    apply cap S (Subset.refl S)
    intro i hi j _
    rw [const_eq hf _ (p i),show factor 0 = 1 by rfl,one_mul]
    exact hit i hi
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨i,hi,top⟩ := S.exists_max_image (fun j => (p j).2) ne
    let v := p i
    have vpos : 0 < v.2 := vp i hi
    obtain ⟨G,hg,eq⟩ := second_divide hf v
    let key (j : ι) := (height v.2 (p j).2,label J (wedge v (p j)))
    let A := Icc (0:ℤ) 3 ×ˢ labels J
    have count : A.card ≤ regions J := by
      unfold A
      rw [card_product,Int.card_Icc]
      exact Nat.mul_le_mul_left 4 (card_labels _)
    have maps (j) (hj : j ∈ S) : key j ∈ A :=
      mem_product.mpr ⟨in_height (vp j hj) (top j hj),in_labels (small i hi j hj)⟩
    rw [pow_succ,← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ count)
    apply card_le_mul_card_image_of_maps_to maps
    rintro ⟨a,c⟩ _
    let T := S.filter (fun j => key j = (a,c))
    have sub : T ⊆ S := filter_subset ..
    have h (j) (hj : j ∈ T) : height v.2 (p j).2 = a :=
      congrArg Prod.fst (mem_filter.mp hj).2
    have l (j) (hj : j ∈ T) : label J (wedge v (p j)) = c :=
      congrArg Prod.snd (mem_filter.mp hj).2
    let M := if c.1 = J then 0 else 2^c.1
    have lower (j) (hj : j ∈ T) : M ≤ (wedge v (p j)).natAbs := by
      unfold M
      split
      · exact Nat.zero_le _
      · exact (at_scale (l j hj) (by assumption)).1
    have red (j) (hj : j ∈ T) :
        w*M*(G (p j)).natAbs ≤ 2*B*v.2.natAbs^(n+1) := by
      have top' : (p j).2 ≤ v.2 := top j (sub hj)
      have pos := vp j (sub hj)
      exact shrink (eq (p j)) (hit i hi) (hit j (sub hj)) (by omega) (lower j hj)
    apply ih hg (fun j hj => vp j (sub hj))
      (fun j hj k hk => small j (sub hj) k (sub hk)) red
    intro U' hu hU
    apply cap U' (hu.trans sub)
    intro j hj k hk
    have bj := hu hj
    have bk := hu hk
    have d := height_diff vpos ((h j bj).trans (h k bk).symm)
    apply tight (M:=M) (by omega) vpos (eq (p j-p k)) (hit i hi) d
    rw [wedge_sub]
    by_cases r : c.1 = J
    · exact Or.inl (by rw [at_zero (small i hi j (sub bj)) (l j bj) r,
        at_zero (small i hi k (sub bk)) (l k bk) r,sub_zero])
    right
    refine ⟨by simpa [M,r] using scale_diff (l j bj) (l k bk) r,?_⟩
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (factor_pos n))).trans
      (hU j hj k hk)

end Binary

-- FormRoots.lean
/-! Projective root counting by removing a linear factor.
The chosen root need not be primitive. -/
namespace Binary
open Finset
open scoped Classical

variable {F : Fn} {n : ℕ} {v : Vec}

lemma remove_root (hf : Hom (n+1) F) (ne : v ≠ 0) (z : F v = 0) :
    ∃ G : Fn, Hom n G ∧ ∀ x, F x = 0 ↔ wedge v x = 0 ∨ G x = 0 := by
  by_cases b : v.2 = 0
  · have a : v.1 ≠ 0 := fun e => ne (Prod.ext e b)
    obtain ⟨G,hg,e⟩ := divide (c:=v.1) (a:=0) (b:=-1) (v:=v) hf fst
      (fun y => by ring) (fun y => by unfold wedge;ring)
    exact ⟨G,hg,fun x => by simpa [z,a,mul_eq_zero] using (iff_of_eq (congrArg (fun k : ℤ => k = 0) (e x)))⟩
  obtain ⟨G,hg,e⟩ := second_divide hf v
  exact ⟨G,hg,fun x => by simpa [z,b,mul_eq_zero] using (iff_of_eq (congrArg (fun k : ℤ => k = 0) (e x)))⟩

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {B : ℕ}

theorem roots (hf : Hom n F) (nz : ∃ x, F x ≠ 0)
    (pr : ∀ i ∈ S, p i ≠ 0) (z : ∀ i ∈ S, F (p i) = 0)
    (line : ∀ i ∈ S, ∀ T ⊆ S, (∀ j ∈ T, wedge (p i) (p j) = 0) → T.card ≤ B) :
    S.card ≤ n*B := by
  induction n generalizing F S with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
      hx ((const_eq hf x (p i)).trans (z i hi)))
    simp [empty]
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨G,hg,f⟩ := remove_root hf (pr i hi) (z i hi)
    let W := fun j => wedge (p i) (p j) = 0
    let T := S.filter fun j => ¬W j
    have sub : T ⊆ S := filter_subset ..
    obtain ⟨x,hx⟩ := nz
    have gn : G x ≠ 0 := fun e => hx ((f x).mpr (.inr e))
    have l : T.card ≤ n*B := ih hg ⟨x,gn⟩ (fun j hj => pr j (sub hj))
      (fun j hj => ((f _).mp (z j (sub hj))).resolve_left (mem_filter.mp hj).2)
      (fun j hj U hu => line j (sub hj) U (hu.trans sub))
    have r : (S.filter W).card ≤ B :=
      line i hi _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    rw [← card_filter_add_card_filter_not (s:=S) W,Nat.succ_mul,add_comm]
    exact Nat.add_le_add l r

def distinct (p : ι → Vec) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, wedge (p i) (p j) = 0 → i = j

theorem identity (hf : Hom n F) (pr : ∀ i ∈ S, p i ≠ 0)
    (z : ∀ i ∈ S, F (p i) = 0) (inj : distinct p S) (many : n < S.card) :
    ∀ x, F x = 0 := by
  by_contra! ne
  have l := roots (B:=1) hf ne pr z (fun i hi T ht h =>
    card_le_one.mpr (fun j hj k hk =>
      (inj i hi j (ht hj) (h j hj)).symm.trans (inj i hi k (ht hk) (h k hk))))
  exact many.not_ge (by simpa using l)

end Binary

-- FormThue.lean
/-! Explicit many-solution test for homogeneous binary forms of
arbitrary positive degree. High multiplicity forces a pure power. -/
namespace Binary
open Finset
open scoped Classical

def Pure (n : ℕ) (F : Fn) (K : ℤ) :=
  ∃ (v : Vec) (t : ℤ), v ≠ 0 ∧ t ≠ 0 ∧ ∀ z : Vec, t^n*F z = K*(wedge v z)^n

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn}
  {n J : ℕ} {K : ℤ}

lemma wedge_eq (x y : Vec) : wedge (y-x) x = wedge y x := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma on_level (hf : Hom n F) (ne : ¬Pure n F K) (inj : distinct p S)
    (pr : ∀ i ∈ S, p i ≠ 0) (level : ∀ i ∈ S, F (p i) = K)
    {v : Vec} {t : ℤ} (vn : v ≠ 0) (tn : t ≠ 0) (line : ∀ i ∈ S, wedge v (p i) = t) :
    S.card ≤ n := by
  by_contra! many
  apply ne
  refine ⟨v,t,vn,tn,?_⟩
  let G := fun z => t^n*F z - K*(wedge v z)^n
  have hg : Hom n G := (hf.scale _).sub (((hom_wedge v).power _).scale _)
  have zero (i) (hi : i ∈ S) : G (p i) = 0 := by
    unfold G
    rw [level i hi,line i hi]
    ring
  exact fun z => sub_eq_zero.mp (identity hg pr zero inj many z)

theorem differences (hf : Hom n F) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (pr : ∀ i ∈ S, p i ≠ 0) (inj : distinct p S)
    (level : ∀ i ∈ S, F (p i) = K)
    (eq : ∀ i ∈ S, ∀ j ∈ S, F (p i-p j) = 0) :
    S.card ≤ 1+n^2 := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  let T := S.erase i
  let q := fun j => p j - p i
  have sub : T ⊆ S := erase_subset ..
  have nz (j) (hj : j ∈ T) : wedge (q j) (p i) ≠ 0 := by
    unfold q
    rw [wedge_eq]
    exact fun e => (mem_erase.mp hj).1 (inj j (sub hj) i hi e)
  have live (j) (hj : j ∈ T) : q j ≠ 0 := by
    intro e
    apply nz j hj
    simp [e,wedge]
  have few : T.card ≤ n*n := by
    apply roots (p:=q) hf ⟨p i,fun e => kn ((level i hi).symm.trans e)⟩ live
      (fun j hj => eq j (sub hj) i hi)
    intro j hj U hu l
    have s := hu.trans sub
    exact on_level hf ne (fun a ha b hb => inj a (s ha) b (s hb))
      (fun a ha => pr a (s ha)) (fun a ha => level a (s ha)) (live j hj)
      (nz j hj) (fun a ha => sub_eq_zero.mp ((wedge_sub ..).symm.trans (l a ha)))
  unfold T at few
  rw [card_erase_of_mem hi] at few
  rw [sq]
  omega

def limit (n J N : ℕ) := (1+n^2)*(regions J)^n*N.divisors.card^n

theorem thue (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (pr : ∀ i ∈ S, IsCoprime (p i).1 (p i).2)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : distinct p S) (level : ∀ i ∈ S, F (p i) = K) :
    S.card ≤ limit n J K.natAbs := by
  apply arithmetic hf (Int.natAbs_ne_zero.mpr kn) pr
    (fun i hi => by rw [level i hi]; simp)
  intro T ht md
  have hit (i) (hi : i ∈ T) : 1*(F (p i)).natAbs ≤ K.natAbs := by
    rw [one_mul,level i (ht hi)]
  apply arch hf (fun i h => vp i (ht h)) (fun i a j b => small i (ht a) j (ht b)) hit
  intro U hu bd
  have sub := hu.trans ht
  apply differences hf ne kn (fun i h => by
    have t := vp i (sub h)
    exact fun e => t.ne' (congrArg Prod.snd e))
    (fun i a j b => inj i (sub a) j (sub b)) (fun i a => level i (sub a))
  intro i hi j hj
  by_contra h
  have d := Int.natAbs_le_of_dvd_ne_zero (md i (hu hi) j (hu hj)) h
  rw [Int.natAbs_natCast] at d
  have e := bd i hi j hj
  rw [factor,ite_eq_right dp.ne',mul_one] at e
  have := Int.natAbs_pos.mpr kn
  omega

end Binary

-- FormContent.lean
/-! Remove common content and recover projective distinctness for
primitive vectors of positive second coordinate. -/
namespace Binary

def content (z : Vec) := z.1.gcd z.2
def divideBy (d : ℕ) (z : Vec) : Vec := (z.1/d,z.2/d)
def mulBy (c : ℤ) (z : Vec) : Vec := (c*z.1,c*z.2)

variable {x y : Vec} {F : Fn} {K : ℤ} {d n : ℕ}

lemma Hom.eval_mul (hf : Hom n F) (c : ℤ) (z : Vec) :
    F (mulBy c z) = c^n*F z := by
  induction n generalizing F with
  | zero => rw [pow_zero,one_mul]; exact const_eq hf _ _
  | succ n ih =>
    obtain ⟨u,v,a,b,e⟩ := hf
    rw [e (mulBy c z),e z,ih a,ih b]
    simp only [mulBy]
    ring

lemma inflate (h : content x = d) : mulBy d (divideBy d x) = x := by
  subst d
  exact Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..))

lemma content_pos (xp : 0 < x.2) : 0 < content x := by
  exact Nat.pos_of_ne_zero (fun e => xp.ne' (Int.gcd_eq_zero_iff.mp e).2)

lemma reduced (h : content x = d) (xp : 0 < x.2) :
    IsCoprime (divideBy d x).1 (divideBy d x).2 ∧ 0 < (divideBy d x).2 := by
  have dp : 0 < d := h ▸ content_pos xp
  constructor
  · subst d
    simp only [Int.isCoprime_iff_nat_coprime,divideBy,content,
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left ..),
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right ..),Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd (content_pos xp)
  exact Int.pos_of_mul_pos_right (by
    change 0 < (mulBy d (divideBy d x)).2
    rwa [inflate h]) (by positivity : 0 < (d:ℤ))

lemma cross_dvd (xp : IsCoprime x.1 x.2) (h : wedge x y = 0) : x.2 ∣ y.2 := by
  apply xp.symm.dvd_of_dvd_mul_left
  rw [← sub_eq_zero.mp h]
  exact dvd_mul_right ..

lemma cross_same (xp : IsCoprime x.1 x.2) (yp : IsCoprime y.1 y.2)
    (vx : 0 < x.2) (vy : 0 < y.2) (h : wedge x y = 0) : x = y := by
  have l := Int.le_of_dvd vy (cross_dvd xp h)
  have r := Int.le_of_dvd vx (cross_dvd yp (by unfold wedge at h ⊢;linear_combination -h))
  have b := l.antisymm r
  apply Prod.ext _ b
  apply mul_left_cancel₀ vx.ne'
  have e := sub_eq_zero.mp h
  rwa [← b,mul_comm x.1,eq_comm] at e

lemma content_level (hf : Hom n F) (h : content x = d) (level : F x = K) :
    (d:ℤ)^n*F (divideBy d x) = K := by
  rw [← hf.eval_mul,inflate h,level]

lemma pure_lift (hp : Pure n F K) (d : ℕ) (dp : 0 < d) : Pure n F ((d:ℤ)^n*K) := by
  obtain ⟨v,t,vn,tn,e⟩ := hp
  refine ⟨v,d*t,vn,mul_ne_zero (by positivity) tn,fun z => ?_⟩
  rw [mul_pow,mul_assoc,e,mul_assoc]

lemma reduce_wedge (a : content x = d) (b : content y = d) :
    (d:ℤ)^2 * wedge (divideBy d x) (divideBy d y) = wedge x y := by
  calc
    _ = wedge (mulBy d (divideBy d x)) (mulBy d (divideBy d y)) := by
      simp only [wedge,mulBy];ring
    _ = _ := by rw [inflate a,inflate b]

end Binary

-- FormAll.lean
/-! Full bounded-height version for arbitrary (possibly imprimitive)
integer solutions. The second coordinate is positive. -/
namespace Binary
open Finset

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn}
  {K : ℤ} {n J d : ℕ}

lemma content_dvd (hf : Hom n F) (dp : 0 < n) {x : Vec} (level : F x = K) :
    content x ∣ K.natAbs := by
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ dp.ne') _ |>.trans
    (dvd_of_eq (content_level hf rfl level))

lemma common (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : Set.InjOn p ↑S) (level : ∀ i ∈ S, F (p i) = K)
    (g : ∀ i ∈ S, content (p i) = d) :
    S.card ≤ limit n J K.natAbs := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have dpos : 0 < d := (content_pos (vp i hi)).trans_eq (g i hi)
  have dn : (d:ℤ) ≠ 0 := by positivity
  let q := divideBy d ∘ p
  let k := F (q i)
  have e (j) (hj : j ∈ S) : (d:ℤ)^n*F (q j) = K :=
    content_level hf (g j hj) (level j hj)
  have l : (d:ℤ)^n*k = K := e i hi
  have nz : k ≠ 0 := right_ne_zero_of_mul (l.symm ▸ kn : (d:ℤ)^n*k ≠ 0)
  have pr (j) (hj : j ∈ S) := reduced (g j hj) (vp j hj)
  have diff : distinct q S := by
    intro a ha b hb h
    have z : q a = q b :=
      cross_same (pr a ha).1 (pr b hb).1 (pr a ha).2 (pr b hb).2 h
    apply inj ha hb
    exact (inflate (g a ha)).symm.trans
      ((congrArg (mulBy d) z).trans (inflate (g b hb)))
  have bd : bounded q S J := by
    intro a ha b hb
    apply lt_of_le_of_lt _ (small a ha b hb)
    rw [← reduce_wedge (g a ha) (g b hb),Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero _ dn))
  have no : ¬Pure n F k := fun h => ne (l ▸ pure_lift h d dpos)
  apply (thue (p:=q) hf dp no nz (fun i h => (pr i h).1) (fun i h => (pr i h).2)
    bd diff (fun j hj => mul_left_cancel₀ (pow_ne_zero _ dn) ((e j hj).trans l.symm))).trans
  have dv : k ∣ K := by rw [← l]; exact dvd_mul_left ..
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card
    (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr kn) (Int.natAbs_dvd_natAbs.mpr dv))) n)

theorem thue_all (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : Set.InjOn p ↑S) (level : ∀ i ∈ S, F (p i) = K) :
    S.card ≤ (1+n^2)*(regions J)^n*K.natAbs.divisors.card^(n+1) := by
  have maps (i) (hi : i ∈ S) : content (p i) ∈ K.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨content_dvd hf dp (level i hi),Int.natAbs_ne_zero.mpr kn⟩
  rw [pow_succ K.natAbs.divisors.card,← mul_assoc]
  apply card_le_mul_card_image_of_maps_to maps
  intro d _
  have sub : (S.filter fun i => content (p i) = d) ⊆ S := filter_subset ..
  exact common hf dp ne kn (fun i hi => vp i (sub hi))
    (fun i hi j hj => small i (sub hi) j (sub hj))
    (fun _ hi _ hj => inj (sub hi) (sub hj)) (fun i hi => level i (sub hi))
    (d:=d) (fun _ h => (mem_filter.mp h).2)

end Binary

-- TwinGraph.lean
/-! Linear and quadratic projective graphs. We count the levels of the
homogeneous form determined by a graph and the shift equation. -/
namespace PairBound.Twins
open Binary

def xy (p : Point) : Vec := (p.u,p.v)
def maps (A B : Fn) (p : Point) := p.r*B (xy p) = p.s*A (xy p)
def derived (A B : Fn) (z : Vec) := z.1^2*B z - z.2^2*A z

lemma hom_derived {A B : Fn} {n : ℕ} (ha : Hom n A) (hb : Hom n B) :
    Hom (2+n) (derived A B) :=
  ((fst.power 2).mul hb).sub ((snd.power 2).mul ha)

lemma values {p : Point} {h : ℤ} {A B : Fn} (m : maps A B p) (e : eqn false p = h) :
    derived A B (xy p)*p.s = h*B (xy p) ∧
    derived A B (xy p)*p.r = h*A (xy p) := by
  change p.u^2*p.s-p.v^2*p.r = h at e
  unfold maps at m
  rw [← e]
  unfold derived
  change (p.u^2*B (xy p)-p.v^2*A (xy p))*p.s = _ ∧
    (p.u^2*B (xy p)-p.v^2*A (xy p))*p.r = _
  constructor
  · linear_combination p.v^2*m
  · linear_combination p.u^2*m

def left (f : Form) (z : Vec) := f.x z.1 z.2
def right (f : Form) (z : Vec) := f.y z.1 z.2
def proper (f : Form) := ¬(f.a = 0 ∧ f.b = 0 ∧ f.c = 0 ∧ f.d = 0)

lemma hom_left (f : Form) : Hom 1 (left f) := lin f.a f.b
lemma hom_right (f : Form) : Hom 1 (right f) := lin f.c f.d

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (f : Quad) (z : Vec) := f.a*z.1^2+f.b*z.1*z.2+f.c*z.2^2

def Quad.small (f : Quad) (Z : ℕ) := f.a.natAbs ≤ Z ∧ f.b.natAbs ≤ Z ∧ f.c.natAbs ≤ Z

lemma Quad.hom (f : Quad) : Hom 2 f.eval := by
  refine ⟨_,_,lin f.a f.b,lin 0 f.c,fun z => ?_⟩
  unfold Quad.eval
  ring

lemma Quad.all_zero {f : Quad} (h : ∀ z, f.eval z = 0) :
    f.a = 0 ∧ f.b = 0 ∧ f.c = 0 := by
  have a := h (1,0)
  have c := h (0,1)
  have b := h (1,1)
  simp [eval] at a b c
  exact ⟨a,by omega,c⟩

def qm (f g : Quad) := maps f.eval g.eval
def graph (f g : Quad) := derived f.eval g.eval
def valid (f g : Quad) := (∃ z, f.eval z ≠ 0) ∨ (∃ z, g.eval z ≠ 0)

lemma reduce4 {p : Point} {f : Form} {h : ℤ} (m : maps (left f) (right f) p)
    (e : eqn false p = h) :
    derived (left f) (right f) (xy p) ∣ h^2*f.det := by
  change p.u^2*f.y p.u p.v - p.v^2*f.x p.u p.v ∣ _
  rw [← direct]
  exact divides_direct m e

lemma any_proper {f : Form} (ne : proper f) :
    (∃ z, left f z ≠ 0) ∨ (∃ z, right f z ≠ 0) := by
  by_contra! all
  apply ne
  simpa [left,right,Form.x,Form.y] using
    And.intro (all.1 (1,0)) (And.intro (all.1 (0,1)) (And.intro (all.2 (1,0)) (all.2 (0,1))))

end PairBound.Twins

-- TwinSylvester.lean
/-! Use the four-row Sylvester matrix in both directions. A nonzero
determinant confines the quartic to a short divisor list. A zero
determinant supplies a linear graph off the common zero directions. -/
namespace PairBound.Twins
open Matrix Binary Finset

def syl (f g : Quad) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![f.a, f.b, f.c, 0;
     0, f.a, f.b, f.c;
     g.a, g.b, g.c, 0;
     0, g.a, g.b, g.c]

def cubes (z : Vec) : Fin 4 → ℤ := ![z.1^3,z.1^2*z.2,z.1*z.2^2,z.2^3]

lemma evaluate (f g : Quad) (z : Vec) :
    syl f g *ᵥ cubes z =
      ![z.1*f.eval z,z.2*f.eval z,z.1*g.eval z,z.2*g.eval z] := by
  ext j
  fin_cases j <;> simp [mulVec,dotProduct,syl,cubes,Quad.eval,Fin.sum_univ_succ] <;> ring

lemma adj_div {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℤ)
    (z : κ → ℤ) {k h : ℤ} (dv : ∀ i, k ∣ h*(A *ᵥ z) i) (j : κ) :
    k ∣ h*A.det*z j := by
  have e := congrFun (mulVec_mulVec z A.adjugate A) j
  rw [adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
  rw [mul_assoc,← e,mulVec,dotProduct,mul_sum]
  apply dvd_sum
  intro b _
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (dv b) _

variable {f g : Quad} {p : Point} {h : ℤ}

theorem fixed_divisor (m : qm f g p) (eq : eqn false p = h) :
    graph f g (xy p) ∣ h^3 * (syl f g).det := by
  let K := graph f g (xy p)
  obtain ⟨a,b⟩ := values m eq
  have u : K ∣ h*g.eval (xy p) := ⟨p.s,a.symm⟩
  have v : K ∣ h*f.eval (xy p) := ⟨p.r,b.symm⟩
  have dv (j) : K ∣ h*(syl f g *ᵥ cubes (xy p)) j := by
    rw [evaluate]
    fin_cases j <;> simp <;>
      rw [mul_left_comm] <;>
      first | exact dvd_mul_of_dvd_right u _ | exact dvd_mul_of_dvd_right v _
  let Z := h*(syl f g).det
  have d1 : K ∣ Z*p.u^3 := adj_div _ _ dv 0
  have d2 : K ∣ Z*(p.u^2*p.v) := adj_div _ _ dv 1
  have d3 : K ∣ Z*p.v^3 := adj_div _ _ dv 3
  have e : h^3*(syl f g).det = Z*p.u^3*(p.u*p.s^2) -
      Z*(p.u^2*p.v)*(2*p.v*p.s*p.r)+Z*p.v^3*(p.v*p.r^2) := by
    change p.u^2*p.s-p.v^2*p.r = h at eq
    unfold Z
    rw [← eq]
    ring
  rw [e]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_left d2 _))
    (dvd_mul_of_dvd_left d3 _)

lemma singular_relation (e : (syl f g).det = 0) :
    ∃ m : Form, proper m ∧ ∀ z, right m z*f.eval z = left m z*g.eval z := by
  obtain ⟨v,vn,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨⟨-v 2,-v 3,v 0,v 1⟩,?_,?_⟩
  · intro bad
    apply vn
    obtain ⟨a,b,c,d⟩ := bad
    ext i
    fin_cases i <;> simp_all
  intro z
  have eq := Matrix.dotProduct_mulVec v (syl f g) (cubes z)
  rw [h,zero_dotProduct,evaluate] at eq
  simp [dotProduct,Fin.sum_univ_succ] at eq
  simp only [left,right,Form.x,Form.y]
  linear_combination eq

lemma reduce_graph (e : (syl f g).det = 0) :
    ∃ m : Form, proper m ∧ ∀ p, qm f g p → g.eval (xy p) ≠ 0 →
      maps (left m) (right m) p := by
  obtain ⟨m,ne,t⟩ := singular_relation e
  refine ⟨m,ne,fun p s nz => ?_⟩
  apply mul_right_cancel₀ nz
  unfold qm maps at s
  linear_combination right m (xy p)*s + p.s*t (xy p)

end PairBound.Twins

-- TripleRows.lean
/-! The column transformation for (m+x)^2 y ≡ z (mod L).
We retain two low powers of y without any divisibility claim. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

abbrev Idx (d : ℕ) := Fin d ⊕ Fin (d+2)
def row (d : ℕ) (x y : ℤ) : Idx d → ℤ
  | .inl a => x^a.val
  | .inr a => x^a.val*y

def upper (d : ℕ) (z : ℤ) : Matrix (Fin d) (Fin (d+2)) ℤ :=
  Matrix.of fun a b => if h : 2 ≤ b.val then
    if a = ⟨b.val-2,by omega⟩ then -z else 0 else 0

def lower (d : ℕ) (m : ℤ) : Matrix (Fin (d+2)) (Fin (d+2)) ℤ :=
  Matrix.of fun a b => (if a = b then 1 else 0) +
    if h : 2 ≤ b.val then
      (if a = ⟨b.val-1,by omega⟩ then 2*m else 0) +
      (if a = ⟨b.val-2,by omega⟩ then m^2 else 0)
    else 0

def change (d : ℕ) (m z : ℤ) : Matrix (Idx d) (Idx d) ℤ :=
  Matrix.fromBlocks 1 (upper d z) 0 (lower d m)

lemma triangular (d : ℕ) (m : ℤ) : (lower d m).IsUpperTriangular := by
  intro a b h
  change b < a at h
  simp only [lower,of_apply,Fin.ext_iff]
  split_ifs <;> omega

lemma unimodular (d : ℕ) (m z : ℤ) : (change d m z).det = 1 := by
  rw [change,det_fromBlocks_zero₂₁,det_one,one_mul,det_of_isUpperTriangular (triangular d m)]
  apply prod_eq_one
  intro a _
  simp only [lower,of_apply,Fin.ext_iff,ite_true]
  split_ifs <;> omega

lemma column (x y m z : ℤ) (b : Fin (d+2)) (h : 2 ≤ b.val) :
    ∑ a, row d x y a * change d m z a (.inr b) =
      x^(b.val-2) * ((m+x)^2*y-z) := by
  simp only [Fintype.sum_sum_type,change,fromBlocks_apply₁₂,fromBlocks_apply₂₂,upper,lower,
    of_apply,row,dite_eq_left h,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,Fintype.sum_ite_eq']
  rw [show x^b.val = x^(b.val-2)*x^2 by rw [← pow_add,Nat.sub_add_cancel h],
    show x^(b.val-1) = x^(b.val-2)*x by rw [← pow_succ,show b.val-2+1 = b.val-1 by omega]]
  ring

end PairBound.Triple

-- TripleDiv.lean
/-! The d transformed columns each contribute one factor L. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

def part (d L : ℕ) : Idx d → ℤ
  | .inl _ => 1
  | .inr b => if 2 ≤ b.val then L else 1

lemma factors (d L : ℕ) : ∏ b, part d L b = (L:ℤ)^d := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [part,Fin.val_succ]

lemma column_dvd {A : Matrix (Idx d) (Idx d) ℤ}
    (obs : ∀ a, ∃ x y, A a = row d x y ∧ (L:ℤ) ∣ (m+x)^2*y-z)
    (a b : Idx d) : part d L b ∣ (A * change d m z) a b := by
  rcases b with u|v
  · exact one_dvd _
  by_cases e : 2 ≤ v.val
  · obtain ⟨x,y,eq,dv⟩ := obs a
    rw [Matrix.mul_apply]
    simp only [eq,part,ite_eq_left e,column x y m z v e]
    exact dvd_mul_of_dvd_right dv _
  simp [part,e]

lemma det_dvd {A : Matrix (Idx d) (Idx d) ℤ}
    (obs : ∀ a, ∃ x y, A a = row d x y ∧ (L:ℤ) ∣ (m+x)^2*y-z) :
    (L:ℤ)^d ∣ A.det := by
  choose f hf using column_dvd obs
  have e : A*change d m z = Matrix.of fun a b => part d L b*Matrix.of f a b :=
    Matrix.ext (fun a b => hf a b)
  have g := congrArg Matrix.det e
  rw [det_mul,unimodular,mul_one,det_mul_row (part d L) (Matrix.of f),factors] at g
  exact ⟨_,g⟩

end PairBound.Triple

-- TripleBound.lean
/-! Absolute size versus modular divisibility. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H X M k j i : ℕ} {m z : ℤ}

def bounds (d U W : ℕ) : Idx d → ℕ
  | .inl i => U^i.val
  | .inr i => U^i.val*W

def tri (d : ℕ) := d*(d-1)/2
def cost (d U W : ℕ) :=
  (d+(d+2)).factorial * (U^(tri d+tri (d+2))*W^(d+2))

lemma product (d U W : ℕ) :
    (∏ i, bounds d U W i) = U^(tri d+tri (d+2))*W^(d+2) := by
  have e (n) : (∏ i : Fin n, U^i.val) = U^tri n := by
    rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,tri]
  rw [Fintype.prod_sum_type]
  simp only [bounds,prod_mul_distrib,e,prod_const,card_univ,Fintype.card_fin,pow_add,mul_assoc]

lemma bound_row {x y : ℤ} (hx : x.natAbs ≤ U) (hy : y.natAbs ≤ W) (b : Idx d) :
    (row d x y b).natAbs ≤ bounds d U W b := by
  rcases b with a|a
  · rw [row,bounds,Int.natAbs_pow]
    exact Nat.pow_le_pow_left hx _
  rw [row,bounds,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) hy

lemma absolute (A : Matrix (Idx d) (Idx d) ℤ)
    (cap : ∀ a b, (A a b).natAbs ≤ bounds d U W b) : A.det.natAbs ≤ cost d U W := by
  have h := ShortKernel.column_bound A (fun j => (bounds d U W j:ℤ))
    (fun a b => by rw [← Int.natCast_natAbs];exact_mod_cast cap a b)
  rw [← Int.natCast_natAbs,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    ← Nat.cast_prod,product] at h
  unfold cost
  exact_mod_cast h

theorem singular (u : ∀ i ∈ S, (x i).natAbs ≤ U) (w : ∀ i ∈ S, (y i).natAbs ≤ W)
    (con : ∀ i ∈ S, (L:ℤ) ∣ (m+x i)^2*y i-z) (small : cost d U W < L^d) :
    ShortKernel.singular S (fun i => row d (x i) (y i)) := by
  intro A f
  have dv : (L:ℤ)^d ∣ A.det := by
    apply det_dvd (m:=m) (z:=z)
    intro a
    obtain ⟨i,hi,e⟩ := f a
    exact ⟨x i,y i,e,con i hi⟩
  have h : A.det.natAbs ≤ cost d U W := by
    apply absolute
    intro a b
    obtain ⟨i,hi,e⟩ := f a
    rw [show A a = row d (x i) (y i) from e]
    exact bound_row (u i hi) (w i hi) b
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero dv ne
  rw [Int.natAbs_pow,Int.natAbs_natCast] at le
  exact small.not_ge (le.trans h)

end PairBound.Triple

-- TriplePoly.lean
/-! Univariate polynomials in coefficient-vector form. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]

abbrev Coeff (d : ℕ) := Fin (d+1) → ℤ

noncomputable def poly (c : Fin (d+1) → K) : K[X] := ∑ j, C (c j)*X^j.val

def val (c : Fin (d+1) → K) (x : K) := ∑ j, x^j.val*c j

lemma poly_degree (c : Fin (d+1) → K) : (poly c).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma poly_coeff (c : Fin (d+1) → K) (i : Fin (d+1)) :
    (poly c).coeff i.val = c i := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow,← Fin.ext_iff,Fintype.sum_ite_eq]

lemma poly_eval (c : Fin (d+1) → K) (x : K) : (poly c).eval x = val c x := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,val,mul_comm]

lemma poly_zero [IsDomain K] {z : ι → K} {F : K[X]}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, F.eval (z i) = 0)
    (many : F.natDegree < S.card) : F = 0 := by
  have one : Function.Injective (fun i : ↥S => z i) :=
    fun i j h => Subtype.ext (inj i.property j.property h)
  exact eq_of_natDegree_lt_card_of_eval_eq F 0 one
    (fun i => (root i i.property).trans (eval_zero.symm))
    (by simpa using many)

lemma identically [IsDomain K] {z : ι → K} {c : Fin (d+1) → K}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, val c (z i) = 0)
    (many : d < S.card) : c = 0 := by
  have e := poly_zero (F:=poly c) inj (fun i hi => (poly_eval ..).trans (root i hi))
    ((poly_degree c).trans_lt many)
  funext i
  rw [← poly_coeff c i,e,coeff_zero,Pi.zero_apply]

lemma constant_value [IsDomain K] {z : ι → K} {c : Fin (d+1) → K} {v : K}
    (inj : Set.InjOn z ↑S) (root : ∀ i ∈ S, val c (z i) = v)
    (many : d < S.card) : ∀ t, val c t = v := by
  have one : Function.Injective (fun i : ↥S => z i) :=
    fun i j h => Subtype.ext (inj i.property j.property h)
  have e := eq_of_natDegree_lt_card_of_eval_eq (poly c) (C v) one
    (fun i => (poly_eval ..).trans ((root i i.property).trans eval_C.symm))
    (by simpa using (poly_degree c).trans_lt many)
  intro t
  rw [← poly_eval,e,eval_C]

end PairBound.Triple

-- TripleFlat.lean
/-! A polynomial cannot agree with the modular inverse square at
more than degree plus two distinct residues. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

lemma cast_zero (q : ℕ) (z : ℤ) : (z : ZMod q) = 0 ↔ (q:ℤ) ∣ z := by
  simpa only [Int.cast_zero,zero_sub,dvd_neg] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub z 0 q)

def reduce (q : ℕ) (G : Coeff d) (i : Fin (d+1)) : ZMod q := G i

lemma reduce_val (q : ℕ) (G : Coeff d) (u : ℤ) :
    val (reduce q G) (u:ZMod q) = (↑(val G u):ZMod q) := by
  simp [val,reduce]

structure Observed (q : ℕ) (m z : ℤ) (x y : ι → ℤ) (S : Finset ι) : Prop where
  pr : q.Prime
  unit : ¬(q:ℤ) ∣ z
  one : Set.InjOn x ↑S
  res : Set.InjOn (fun i => (x i:ZMod q)) ↑S
  hit : ∀ i ∈ S, (q:ℤ) ∣ (m+x i)^2*y i-z

lemma Observed.sub (o : Observed q m z x y S) (s : T ⊆ S) : Observed q m z x y T :=
  ⟨o.pr,o.unit,fun _ h _ g => o.one (s h) (s g),fun _ h _ g => o.res (s h) (s g),
    fun i hi => o.hit i (s hi)⟩

lemma multiple (o : Observed q m z x y S) (line : ∀ i ∈ S, val G (x i) = a*y i)
    (many : d+2 < S.card) : (q:ℤ) ∣ a := by
  let _ : Fact q.Prime := ⟨o.pr⟩
  let B := (C (m:ZMod q)+X)^2*poly (reduce q G)-C ((z:ZMod q)*a)
  have degree : B.natDegree ≤ d+2 := by
    unfold B
    have g : (C (m:ZMod q)+X).natDegree ≤ 1 :=
      natDegree_add_le .. |>.trans (by simp)
    have h := (natDegree_pow_le (p:=C (m:ZMod q)+X) (n:=2)).trans (Nat.mul_le_mul_left _ g)
    apply natDegree_sub_le .. |>.trans
    apply max_le _ (by rw [natDegree_C]; omega)
    apply (natDegree_mul_le ..).trans
    exact (Nat.add_le_add h (poly_degree _)).trans (by omega)
  have root (i) (hi : i ∈ S) : B.eval (x i:ZMod q) = 0 := by
    simp only [B,eval_sub,eval_mul,eval_pow,eval_add,eval_C,eval_X,poly_eval,reduce_val,line i hi]
    have e := (cast_zero ..).mpr (o.hit i hi)
    push_cast at e ⊢
    linear_combination (a:ZMod q)*e
  have e := congrArg (fun P : (ZMod q)[X] => P.eval (-(m:ZMod q)))
    (poly_zero o.res root (degree.trans_lt many))
  have zn : (z:ZMod q) ≠ 0 := mt (cast_zero ..).mp o.unit
  simp [B,zn] at e
  exact (cast_zero ..).mp e

theorem flat (o : Observed q m z x y S) (nz : a ≠ 0) (line : ∀ i ∈ S, val G (x i) = a*y i) :
    S.card ≤ d+2 := by
  let _ : Fact q.Prime := ⟨o.pr⟩
  by_contra! many
  have exist : ∃ n : ℕ, ∃ (b : ℤ) (F : Coeff d), b.natAbs = n ∧ b ≠ 0 ∧
      ∀ i ∈ S, val F (x i) = b*y i := ⟨a.natAbs,a,G,rfl,nz,line⟩
  obtain ⟨b,F,eq,bn,l⟩ := Nat.find_spec exist
  have dv := multiple o l many
  have v : reduce q F = 0 := by
    apply identically o.res _ (by omega)
    intro i hi
    rw [reduce_val,l i hi]
    exact (cast_zero ..).mpr (dvd_mul_of_dvd_left dv _)
  have g (i) : (q:ℤ) ∣ F i := (cast_zero ..).mp (congrFun v i)
  choose H e using g
  obtain ⟨u,bu⟩ := dv
  have un : u ≠ 0 := by intro t;rw [t,mul_zero] at bu;exact bn bu
  have qp := o.pr.pos
  have h (i) (hi : i ∈ S) : val H (x i) = u*y i := by
    apply mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0)
    rw [← mul_assoc,← bu,← l i hi]
    simp only [val,mul_sum,e,mul_left_comm (x i ^ _)]
  have small := Nat.find_min' exist (m:=u.natAbs) ⟨u,H,rfl,un,h⟩
  rw [← eq,bu,Int.natAbs_mul,Int.natAbs_natCast] at small
  have lo := Nat.mul_le_mul_right u.natAbs o.pr.two_le
  have := Int.natAbs_pos.mpr un
  omega

end PairBound.Triple

-- TripleSyl.lean
/-! The univariate Sylvester matrix. Singular matrices give a lower
degree pair of polynomials. Nonsingular ones give a common multiple
of every value taken by the denominator. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]

abbrev Size (d : ℕ) := d+1+(d+1)
abbrev Index (d : ℕ) := Fin (Size d)

def shift (F : Coeff (d+1)) (i : Fin (d+1)) (j : Index d) : ℤ :=
  if e : i.val ≤ j.val ∧ j.val-i.val < d+1+1 then F ⟨j.val-i.val,e.2⟩ else 0

def syl (F G : Coeff (d+1)) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of (Fin.addCases (motive:=fun _ => Index d → ℤ) (shift F) (shift G))

def pw (d : ℕ) (t : ℤ) (i : Index d) := t^i.val

lemma shift_eval (F : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    ∑ j, shift F i j * pw d t j = t^i.val * val F t := by
  let f : Fin (d+1+1) → Index d := fun k => ⟨i.val+k.val,by unfold Size;omega⟩
  have inj : Function.Injective f := by
    intro a b e
    simp only [f,Fin.mk.injEq,Nat.add_left_cancel_iff,Fin.val_inj] at e
    exact e
  let A := univ.image f
  have zero (j : Index d) (_ : j ∈ univ) (hj : j ∉ A) : shift F i j * pw d t j = 0 := by
    unfold shift
    split
    next e =>
      exact False.elim (hj (mem_image.mpr ⟨⟨j.val-i.val,e.2⟩,mem_univ _,Fin.ext
        (Nat.add_sub_of_le e.1)⟩))
    exact zero_mul _
  rw [← sum_subset (subset_univ A) zero]
  unfold A
  rw [sum_image inj.injOn,val,mul_sum]
  apply sum_congr rfl
  intro k _
  have h : shift F i (f k) = F k := by simp [shift,f];omega
  rw [h]
  simp only [pw,f,pow_add]
  ring

lemma eval_left (F G : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    (syl F G *ᵥ pw d t) (Fin.castAdd (d+1) i) = t^i.val*val F t := by
  simpa only [syl,mulVec,of_apply,Fin.addCases_left,dotProduct] using shift_eval F i t

lemma eval_right (F G : Coeff (d+1)) (i : Fin (d+1)) (t : ℤ) :
    (syl F G *ᵥ pw d t) (Fin.natAdd (d+1) i) = t^i.val*val G t := by
  simpa only [syl,mulVec,of_apply,Fin.addCases_right,dotProduct] using shift_eval G i t

lemma divides {F G : Coeff (d+1)} {x y : ℤ} (g : val G x = val F x*y) :
    val F x ∣ (syl F G).det := by
  have v (j : Index d) : val F x ∣ 1*(syl F G *ᵥ pw d x) j := by
    induction j using Fin.addCases with
    | left i => rw [one_mul,eval_left];exact dvd_mul_left ..
    | right i => rw [one_mul,eval_right,g];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  simpa [pw] using Twins.adj_div _ _ v 0

lemma small_syl {F G : Coeff (d+1)} (b : ∀ i, (F i).natAbs ≤ H)
    (c : ∀ i, (G i).natAbs ≤ H) :
    (syl F G).det.natAbs ≤ (Size d).factorial*H^(Size d) := by
  apply le_trans (ShortKernel.determinant _ H ?_)
  · simp only [Index,Fintype.card_fin,le_refl]
  intro i j
  induction i using Fin.addCases with
  | left i =>
    simp only [syl,of_apply,Fin.addCases_left,shift]
    split
    · exact b _
    simp
  | right i =>
    simp only [syl,of_apply,Fin.addCases_right,shift]
    split
    · exact c _
    simp

end PairBound.Triple

-- TripleGraph.lean
/-! Univariate graph relations with degree at most d in the offset x.
When a resultant vanishes one can descend in d on all points where
the old denominator is nonzero. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def Graph (x y : ι → ℤ) (S : Finset ι) (d : ℕ) :=
  ∃ F G : Coeff d, (F ≠ 0 ∨ G ≠ 0) ∧ ∀ i ∈ S, val G (x i) = val F (x i)*y i

lemma descend {F G : Coeff (d+1)} (e : (syl F G).det = 0)
    (line : ∀ i ∈ S, val G (x i) = val F (x i)*y i)
    (nz : ∀ i ∈ S, val F (x i) ≠ 0) : Graph x y S d := by
  obtain ⟨v,vn,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  let A (i : Fin (d+1)) := v (Fin.castAdd (d+1) i)
  let B (i : Fin (d+1)) := -v (Fin.natAdd (d+1) i)
  refine ⟨B,A,?_,?_⟩
  · by_contra! bad
    apply vn
    funext j
    induction j using Fin.addCases with
    | left i => exact congrFun bad.2 i
    | right i => exact neg_eq_zero.mp (congrFun bad.1 i)
  intro i hi
  have r := Matrix.dotProduct_mulVec v (syl F G) (pw d (x i))
  rw [h,zero_dotProduct,dotProduct,Fin.sum_univ_add] at r
  have l : val A (x i)*val F (x i) + -(val B (x i)*val G (x i)) = 0 := by
    refine Eq.trans ?_ r
    simp only [eval_left,eval_right,A,B,val,sum_mul,← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl (fun j _ => by ring)
    exact sum_congr rfl (fun j _ => by ring)
  rw [line i hi] at l
  apply mul_right_cancel₀ (nz i hi)
  linear_combination l

abbrev Sel (d : ℕ) := Fin (d+1) ⊕ Fin (d+1)
def both (d : ℕ) (t u : ℤ) : Sel d → ℤ
  | .inl i => t^i.val
  | .inr i => t^i.val*u

lemma combined (v : Sel d → ℤ) (t u : ℤ) :
    ∑ i, both d t u i*v i =
      val (fun i : Fin (d+1) => v (.inl i)) t -
      val (fun i : Fin (d+1) => -v (.inr i)) t*u := by
  rw [Fintype.sum_sum_type,val,val,sum_mul,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun i _ => by simp only [both]; ring)

lemma Graph.singular (g : Graph x y S d) :
    ShortKernel.singular S (fun i => both d (x i) (y i)) := by
  obtain ⟨F,G,ok,eq⟩ := g
  let v : Sel d → ℤ := Sum.elim G (-F)
  have ne : v ≠ 0 := by
    intro bad
    have f : F = 0 := funext fun i => neg_eq_zero.mp (congrFun bad (.inr i))
    have z : G = 0 := funext fun i => congrFun bad (.inl i)
    exact ok.elim (fun a => a f) (fun a => a z)
  intro A h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,ne,funext fun i => ?_⟩
  obtain ⟨j,hj,e⟩ := h i
  change ∑ a, A i a*v a = 0
  rw [e,combined]
  simp only [v,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_neg,eq j hj,sub_self]

lemma Graph.short (g : Graph x y S d) (hp : 0 < H)
    (bound : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H) :
    ∃ F G : Coeff d, (F ≠ 0 ∨ G ≠ 0) ∧ (∀ i ∈ S, val G (x i) = val F (x i)*y i) ∧
      (∀ i, (F i).natAbs ≤ (Size d).factorial*(H^(d+1))^(Size d)) ∧
      (∀ i, (G i).natAbs ≤ (Size d).factorial*(H^(d+1))^(Size d)) := by
  have b (i) (hi : i ∈ S) (j : Sel d) : (both d (x i) (y i) j).natAbs ≤ H^(d+1) := by
    obtain ⟨u,w⟩ := bound i hi
    rcases j with a|a
    · rw [both,Int.natAbs_pow]
      exact (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right hp a.isLt.le)
    rw [both,Int.natAbs_mul,Int.natAbs_pow,pow_succ]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right hp
      (Nat.le_of_lt_succ a.isLt))) w
  obtain ⟨v,vn,size,zero⟩ := ShortKernel.short (by exact pow_pos hp _) b g.singular
  simp only [Sel,Fintype.card_sum,Fintype.card_fin] at size
  refine ⟨fun i => -v (.inr i),fun i => v (.inl i),?_,?_,?_,fun i => size (.inl i)⟩
  · by_contra! bad
    apply vn
    funext j
    rcases j with i|i
    · exact congrFun bad.2 i
    exact neg_eq_zero.mp (congrFun bad.1 i)
  · intro i hi
    exact sub_eq_zero.mp ((combined v (x i) (y i)).symm.trans (zero i hi))
  intro i
  rw [Int.natAbs_neg];exact size (.inr i)

end PairBound.Triple

-- TripleExtract.lean
/-! Embed the two unequal column blocks in a common degree bound. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def pad {d : ℕ} (g : Fin d → ℤ) (i : Fin (d+2)) :=
  if h : i.val < d then g ⟨i.val,h⟩ else 0

lemma pad_val (g : Fin d → ℤ) (x : ℤ) :
    val (pad g) x = ∑ a, x^a.val*g a := by
  rw [val,Fin.sum_univ_add (a:=d) (b:=2)]
  simp [pad]

lemma extract (hp : 0 < H) (b : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H)
    (sg : ShortKernel.singular S (fun i => row d (x i) (y i))) : Graph x y S (d+1) := by
  have h (i) (hi : i ∈ S) (j : Idx d) : (row d (x i) (y i) j).natAbs ≤ H^(d+2) := by
    obtain ⟨u,w⟩ := b i hi
    apply (bound_row u w j).trans
    rcases j with a|a
    · rw [bounds]
      exact Nat.pow_le_pow_right hp (by omega)
    rw [bounds,← pow_succ]
    exact Nat.pow_le_pow_right hp a.isLt
  obtain ⟨v,vn,_,zero⟩ := ShortKernel.short (pow_pos hp _) h sg
  let g (a : Fin d) := v (.inl a)
  let f (a : Fin (d+2)) := -v (.inr a)
  refine ⟨f,pad g,?_,?_⟩
  · by_contra! bad
    apply vn
    funext j
    rcases j with i|i
    · have e := congrFun bad.2 (Fin.castAdd 2 i)
      simpa [pad,g] using e
    exact neg_eq_zero.mp (congrFun bad.1 i)
  intro i hi
  have t := zero i hi
  rw [Fintype.sum_sum_type] at t
  rw [pad_val]
  apply eq_neg_of_add_eq_zero_left t |>.trans
  rw [val,sum_mul,← sum_neg_distrib]
  exact sum_congr rfl (fun j _ => by simp only [row,f];ring)

end PairBound.Triple

-- PairCubic.lean
/-! Intersect a homogeneous cubic level set with a family of parallel
lines. Only one intercept can have identically zero restriction. -/
namespace PairBound
open Finset Polynomial
open scoped Classical
noncomputable section

def Cubic.pencil (f : Cubic) (a b t k : ℤ) : Polynomial ℤ :=
  let w := C a*X+C t
  let z := C b*X
  C f.a*w^3 + C f.b*w^2*z + C f.c*w*z^2 + C f.d*z^3 - C (b^3*k)

lemma degree_pencil (f : Cubic) (a b t k : ℤ) :
    (f.pencil a b t k).natDegree ≤ 3 := by
  dsimp only [Cubic.pencil]
  compute_degree!

lemma eval_pencil (f : Cubic) (a b t k v : ℤ) :
    (f.pencil a b t k).eval v = f.eval (a*v+t) (b*v) - b^3*k := by
  simp [Cubic.pencil,Cubic.eval]

lemma evaluating (f : Cubic) {a b t k u v : ℤ}
    (line : b*u-a*v = t) (level : f.eval u v = k) :
    (f.pencil a b t k).eval v = 0 := by
  rw [eval_pencil,← line,← level,show a*v+(b*u-a*v) = b*u by ring]
  unfold Cubic.eval
  ring

lemma exceptional (f : Cubic) {a b t k : ℤ} (e : f.pencil a b t k = 0) :
    f.a*t^3 = b^3*k := by
  have h := eval_pencil f a b t k 0
  rw [e] at h
  simpa [Cubic.eval,sub_eq_zero] using h.symm

lemma unique (f : Cubic) {a b t w k : ℤ} (bn : b ≠ 0) (kn : k ≠ 0)
    (et : f.pencil a b t k = 0) (ew : f.pencil a b w k = 0) : t = w := by
  have c := exceptional f et
  have nz : f.a ≠ 0 := left_ne_zero_of_mul (c.symm ▸ mul_ne_zero (pow_ne_zero _ bn) kn :
    f.a * t^3 ≠ 0)
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
  exact mul_left_cancel₀ nz (c.trans (exceptional f ew).symm)

end
end PairBound

-- PairLines.lean
/-! Counting lines of slope a/b for a single cubic value k. -/
namespace PairBound
open Finset Polynomial
open scoped Classical
noncomputable section

def line (a : ℤ) (b : ℕ) (p : Point) := (b:ℤ)*p.u - a*p.v
def simple {ι : Type} (p : ι → Point) (A : Finset ι) :=
  ∀ i ∈ A, ∀ j ∈ A, (p i).u*(p j).v = (p j).u*(p i).v → i = j

variable {ι : Type} {p : ι → Point} {A : Finset ι} {f : Cubic}
  {a t k : ℤ} {b W D : ℕ}

lemma oneline (inj : simple p A) (bp : 0 < b)
    (same : ∀ i ∈ A, line a b (p i) = t) :
    Set.InjOn (fun i => (p i).v) (A : Set ι) := by
  intro i hi j hj eq
  change (p i).v = (p j).v at eq
  have s := (same i hi).trans (same j hj).symm
  rw [line,line,eq] at s
  have e := mul_left_cancel₀ (by positivity : (b:ℤ) ≠ 0) (sub_left_inj.mp s)
  exact inj i hi j hj (by rw [e,eq])

lemma straight (inj : simple p A) (bp : 0 < b)
    (cop : IsCoprime (b:ℤ) a)
    (same : ∀ i ∈ A, line a b (p i) = t)
    (rangeV : ∀ i ∈ A, 0 ≤ (p i).v ∧ (p i).v ≤ W) :
    A.card ≤ W/b+1 := by
  let q (i : ι) := (p i).v / (b:ℤ)
  have pos : 0 < (b:ℤ) := by exact_mod_cast bp
  have maps : Set.MapsTo q (A : Set ι) (↑(Icc (0:ℤ) ↑(W/b))) := by
    intro i hi
    rw [mem_coe,mem_Icc,Int.natCast_ediv]
    exact ⟨Int.ediv_nonneg (rangeV i hi).1 pos.le,Int.ediv_le_ediv pos (rangeV i hi).2⟩
  have one : Set.InjOn q (A : Set ι) := by
    intro i hi j hj eq
    have m : (p i).v ≡ (p j).v [ZMOD (b:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      apply cop.dvd_of_dvd_mul_left
      refine ⟨(p j).u-(p i).u,?_⟩
      have e := (same i hi).trans (same j hj).symm
      unfold line at e
      linear_combination e
    apply oneline inj bp same hi hj
    change (p i).v%(b:ℤ) = (p j).v%(b:ℤ) at m
    unfold q at eq
    calc
      _ = (p i).v%b + b*((p i).v/b) := (Int.emod_add_mul_ediv ..).symm
      _ = _ := by rw [m,eq,Int.emod_add_mul_ediv]
  have h := card_le_card_of_injOn _ maps one
  rw [Int.card_Icc,sub_zero,← Int.natCast_succ,Int.toNat_natCast] at h
  exact h

lemma curved (inj : simple p A) (bp : 0 < b)
    (same : ∀ i ∈ A, line a b (p i) = t)
    (level : ∀ i ∈ A, f.eval (p i).u (p i).v = k)
    (ne : f.pencil a b t k ≠ 0) : A.card ≤ 3 := by
  have sub : (A.image (fun i => (p i).v)).val ⊆ (f.pencil a b t k).roots := by
    intro v hv
    rw [Finset.mem_val,mem_image] at hv
    obtain ⟨i,hi,rfl⟩ := hv
    exact (mem_roots ne).mpr (evaluating f (same i hi) (level i hi))
  have e := (card_le_degree_of_subset_roots sub).trans (degree_pencil f a b t k)
  rwa [card_image_of_injOn (oneline inj bp same)] at e

theorem fiber (inj : simple p A) (bp : 0 < b) (kn : k ≠ 0)
    (cop : IsCoprime (b:ℤ) a)
    (rangeV : ∀ i ∈ A, 0 ≤ (p i).v ∧ (p i).v ≤ W)
    (lines : ∀ i ∈ A, |line a b (p i)| ≤ D)
    (level : ∀ i ∈ A, f.eval (p i).u (p i).v = k) :
    A.card ≤ (2*D+1)*3 + (W/b+1) := by
  let F := fun i => f.pencil a b (line a b (p i)) k ≠ 0
  have lo : (A.filter F).card ≤ (2*D+1)*3 := by
    let g := fun i => line a b (p i)
    have maps : Set.MapsTo g (↑(A.filter F)) (↑(Icc (-(D:ℤ)) D)) :=
      fun i hi => mem_Icc.mpr (abs_le.mp (lines i (mem_filter.mp hi).1))
    rw [card_eq_sum_card_fiberwise maps]
    apply le_trans (b:=∑ _ ∈ Icc (-(D:ℤ)) D, 3)
    · apply sum_le_sum
      intro t _
      let S := (A.filter F).filter (fun i => g i = t)
      have sub : S ⊆ A := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
      rcases S.eq_empty_or_nonempty with empty|ne
      · change S.card ≤ 3
        simp [empty]
      obtain ⟨i,hi⟩ := ne
      have n : f.pencil a b t k ≠ 0 := by
        rw [← (mem_filter.mp hi).2]
        exact (mem_filter.mp (mem_filter.mp hi).1).2
      exact curved (fun i l j r => inj i (sub l) j (sub r)) bp
        (fun _ h => (mem_filter.mp h).2) (fun j h => level j (sub h)) n
    rw [sum_const,smul_eq_mul,Int.card_Icc]
    omega
  let E := A.filter (fun i => ¬F i)
  have hi : E.card ≤ W/b+1 := by
    rcases E.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨j,hj⟩ := ne
    have sub : E ⊆ A := filter_subset ..
    have zero (i : ι) (hi : i ∈ E) : f.pencil a b (line a b (p i)) k = 0 :=
      not_not.mp (mem_filter.mp hi).2
    have m (i : ι) (h : i ∈ E) : line a b (p i) = line a b (p j) :=
      unique f (by positivity) kn (zero i h) (zero j hj)
    exact straight (fun i l j r => inj i (sub l) j (sub r)) bp cop m
      (fun i h => rangeV i (sub h))
  rw [← card_filter_add_card_filter_not (s:=A) F]
  exact Nat.add_le_add lo hi

end
end PairBound

-- PairMap.lean
/-! Cross ratios determine a single integral projective map in a bin.
No assumption on the content of the pairs is required. -/
namespace PairBound
open Finset

def du (p q : Point) := p.u*q.v-q.u*p.v
def dv (p q : Point) := p.r*q.s-q.r*p.s

def cross (z p q r : Point) :=
  du z p * du q r * dv z r * dv q p - du z r * du q p * dv z p * dv q r

lemma cross_swap (z p q r : Point) :
    cross z.swap p.swap q.swap r.swap = -cross z p q r := by
  unfold cross
  change dv z p * dv q r * du z r * du q p - dv z r * dv q p * du z p * du q r = _
  ring

def A₁ (p q r : Point) := du q r * dv q p
def A₂ (p q r : Point) := du q p * dv q r

def linking (p q r : Point) : Form :=
  let M := A₁ p q r
  let N := A₂ p q r
  ⟨M*p.v*r.r-N*r.v*p.r, -M*p.u*r.r+N*r.u*p.r,
    M*p.v*r.s-N*r.v*p.s, -M*p.u*r.s+N*r.u*p.s⟩

lemma linking_det (p q r : Point) :
    (linking p q r).det = A₁ p q r * A₂ p q r * du p r * dv p r := by
  unfold Form.det linking
  dsimp only
  conv => rhs; unfold du dv
  ring

lemma linking_maps {z p q r : Point} (h : cross z p q r = 0) :
    (linking p q r).maps z := by
  have e : A₁ p q r * du z p * dv z r - A₂ p q r * du z r * dv z p = 0 := by
    unfold A₁ A₂
    rw [← h]
    unfold cross
    ring
  unfold Form.maps Form.x Form.y linking
  dsimp only
  unfold du dv at e
  linear_combination e

variable {ι : Type} {p : ι → Point} {S : Finset ι} {Z : ℕ}

def flat (p : ι → Point) (S : Finset ι) :=
  ∀ z ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, cross (p z) (p a) (p b) (p c) = 0

def wedges (p : ι → Point) (S : Finset ι) (Z : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, (du (p i) (p j)).natAbs ≤ Z ∧ (dv (p i) (p j)).natAbs ≤ Z

theorem link (n : 2 < S.card) (inj : simple p S)
    (inj' : simple (Point.swap ∘ p) S) (f : flat p S) (g : wedges p S Z) :
    ∃ m : Form, m.det ≠ 0 ∧ m.det.natAbs ≤ Z^6 ∧ ∀ i ∈ S, m.maps (p i) := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp n
  refine ⟨linking (p a) (p b) (p c),?_,?_,fun i hi => linking_maps (f i hi a ha b hb c hc)⟩
  · have nz {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) :
        du (p i) (p j) ≠ 0 ∧ dv (p i) (p j) ≠ 0 :=
      ⟨fun e => ij (inj i hi j hj (sub_eq_zero.mp e)),
       fun e => ij (inj' i hi j hj (sub_eq_zero.mp e))⟩
    have L := nz hb ha ab.symm
    have M := nz hb hc bc
    have N := nz ha hc ac
    rw [linking_det,A₁,A₂]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero M.1 L.2)
      (mul_ne_zero L.1 M.2)) N.1) N.2
  · have L := g b hb a ha
    have M := g b hb c hc
    have N := g a ha c hc
    simp only [linking_det,A₁,A₂,Int.natAbs_mul]
    rw [show Z^6 = Z*Z*(Z*Z)*Z*Z by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul M.1 L.2)
      (Nat.mul_le_mul L.1 M.2)) N.1) N.2

end PairBound

-- PairLevels.lean
/-! The number of points in a bin, given a rational approximant.
The signed cubic levels are controlled by one integer of bounded size. -/
namespace PairBound
open Finset
open scoped Classical
noncomputable section

def signed (n : ℕ) : Finset ℤ :=
  n.divisors.image (fun i : ℕ => (i:ℤ)) ∪ n.divisors.image (fun i : ℕ => -(i:ℤ))

lemma onlist {n k : ℤ} (hn : n ≠ 0) (h : k ∣ n) : k ∈ signed n.natAbs := by
  have t := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr hn⟩
  rcases (Int.natAbs_eq_iff (a:=k)).mp rfl with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,t,e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,t,e.symm⟩)

lemma signed_card (n : ℕ) : (signed n).card ≤ 2*n.divisors.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

variable {ι : Type} {p : ι → Point} {S : Finset ι} {a h : ℤ} {b W D Z R : ℕ} {rev : Bool}

theorem levels (inj : simple p S) (inj' : simple (Point.swap ∘ p) S)
    (f : flat p S) (g : wedges p S Z) (nz : h ≠ 0) (small : h.natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn rev (p i) = h) (rp : 1 ≤ R) (τ : tauCap (Z^15) R)
    (bp : 0 < b) (cop : IsCoprime (b:ℤ) a)
    (rangeV : ∀ i ∈ S, 0 ≤ (p i).v ∧ (p i).v ≤ W)
    (lines : ∀ i ∈ S, |line a b (p i)| ≤ D) :
    S.card ≤ 2*R*((2*D+1)*3 + (W/b+1)) := by
  by_cases n : 2 < S.card
  · obtain ⟨m,mn,ms,mm⟩ := link n inj inj' f g
    let N := h^3*m.det^2
    have nn : N ≠ 0 := by unfold N; exact mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ mn)
    have smallN : N.natAbs ≤ Z^15 := by
      rw [show Z^15 = Z^3*(Z^6)^2 by ring]
      simp only [N,Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left small _) (Nat.pow_le_pow_left ms _)
    let F := fun i => (m.cubic rev).eval (p i).u (p i).v
    have fd (i : ι) (hi : i ∈ S) : F i ∣ N := divides (mm i hi) (eq i hi)
    have map : Set.MapsTo F ↑S ↑(signed N.natAbs) := fun i hi => onlist nn (fd i hi)
    rw [card_eq_sum_card_fiberwise map]
    apply le_trans (b:=∑ _ ∈ signed N.natAbs, ((2*D+1)*3 + (W/b+1)))
    · apply sum_le_sum
      intro k _
      let T := S.filter (fun i => F i = k)
      rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
      · change T.card ≤ _
        simp [e]
      have sub : T ⊆ S := filter_subset ..
      have kn : k ≠ 0 := by
        rw [← (mem_filter.mp hi).2]
        exact ne_zero_of_dvd_ne_zero nn (fd i (sub hi))
      exact fiber (f:=m.cubic rev) (p:=p) (fun i l j r => inj i (sub l) j (sub r))
        bp kn cop (fun i h => rangeV i (sub h)) (fun i h => lines i (sub h))
        (fun _ h => (mem_filter.mp h).2)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((signed_card _).trans
      (Nat.mul_le_mul_left _ (τ _ (Int.natAbs_ne_zero.mpr nn) smallN)))
  exact (le_of_not_gt n).trans ((Nat.le_mul_of_pos_right 2 rp).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

end
end PairBound

-- TripleCount.lean
/-! Count graphs without any precondition on the factorization or
leading coefficient of the denominator. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def Constant (F : Coeff d) := ∃ a, ∀ t, val F t = a

lemma const_case (o : Observed q m z x y S) (ok : F ≠ 0 ∨ G ≠ 0)
    (l : ∀ i ∈ S, val G (x i) = val F (x i)*y i) (c : Constant F) :
    S.card ≤ d+2 := by
  obtain ⟨a,e⟩ := c
  by_cases nz : a ≠ 0
  · exact flat o nz (G:=G) (fun i hi => by rw [l i hi,e])
  have t : a = 0 := not_not.mp nz
  by_contra! many
  have zero : F = 0 := identically o.one (fun _ _ => (e _).trans t) (by omega)
  have zero' : G = 0 := identically o.one (fun i hi => by rw [l i hi,e,t,zero_mul]) (by omega)
  exact ok.elim (fun h => h zero) (fun h => h zero')

lemma level_size (o : Observed q m z x y S) (nc : ¬ Constant F) (t : ℤ)
    (lev : ∀ i ∈ S, val F (x i) = t) : S.card ≤ d := by
  by_contra! h
  exact nc ⟨t,constant_value o.one lev h⟩

lemma level_count (o : Observed q m z x y S) (nc : ¬ Constant F)
    {N : ℤ} (nn : N ≠ 0) (cp : N.natAbs.divisors.card ≤ R) (dv : ∀ i ∈ S, val F (x i) ∣ N) :
    S.card ≤ d*(2*R) := by
  have maps (i) (hi : i ∈ S) := onlist nn (dv i hi)
  apply (card_le_mul_card_image_of_maps_to (f:=fun i => val F (x i)) maps d ?_).trans
  · exact Nat.mul_le_mul_left _ ((signed_card _).trans (Nat.mul_le_mul_left 2 cp))
  intro t _
  exact level_size (o.sub (filter_subset ..)) nc t (fun _ h => (mem_filter.mp h).2)

def detBound (d H : ℕ) := (Size d).factorial*
  ((Size (d+1)).factorial*(H^(d+1+1))^(Size (d+1)))^(Size d)

def cap (d H R : ℕ) := ∀ e, e < d → tauCap (detBound e H) R

def bill (d R : ℕ) := (d+2)^2*(2*R)

lemma bill_big (d : ℕ) (rp : 0 < R) : d+2 ≤ bill d R :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem graph_count (o : Observed q m z x y S) (g : Graph x y S d) (hp : 0 < H) (rp : 0 < R)
    (b : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H) (cp : cap d H R) :
    S.card ≤ bill d R := by
  induction d generalizing S with
  | zero =>
    obtain ⟨F,G,ok,l⟩ := g
    have c : Constant F := ⟨F 0,fun t => by simp [val]⟩
    exact (const_case o ok l c).trans (bill_big 0 rp)
  | succ d ih =>
    obtain ⟨F,G,ok,l,f,u⟩ := g.short hp b
    by_cases con : Constant F
    · exact (const_case o ok l con).trans (bill_big _ rp)
    by_cases zero : (syl F G).det = 0
    · let P (i) := val F (x i) = 0
      let A := S.filter P
      let B := S.filter (fun i => ¬P i)
      have sub : B ⊆ S := filter_subset ..
      have a : A.card ≤ d+1 := level_size (o.sub (filter_subset ..)) con 0
        (fun _ h => (mem_filter.mp h).2)
      have g' := descend zero (S:=B) (x:=x) (y:=y) (fun i hi => l i (sub hi))
        (fun _ h => (mem_filter.mp h).2)
      have h := ih (o.sub sub) g' (fun i hi => b i (sub hi)) (fun e he => cp e (by omega))
      rw [← card_filter_add_card_filter_not (s:=S) P]
      apply (Nat.add_le_add a h).trans
      unfold bill
      nlinarith [Nat.mul_le_mul_left (d+1) rp]
    have cost := cp d (by omega) _ (Int.natAbs_ne_zero.mpr zero) (small_syl f u)
    apply (level_count o con zero cost (fun i hi => divides (l i hi))).trans
    exact Nat.mul_le_mul_right _ (by nlinarith)

end PairBound.Triple

-- TripleMod.lean
/-! A short-interval estimate on the modular inverse-square graph.
The modulus need only have one suitable prime divisor. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}
open Filter

theorem inverse_square (pr : q.Prime) (ql : q ∣ L) (unit : ¬(q:ℤ) ∣ z)
    (rangeX : ∀ i ∈ S, 0 ≤ x i ∧ (x i).natAbs ≤ U)
    (rangeY : ∀ i ∈ S, (y i).natAbs ≤ W) (uq : U < q)
    (inj : Set.InjOn x ↑S)
    (con : ∀ i ∈ S, (L:ℤ) ∣ (m+x i)^2*y i-z)
    (small : cost d U W < L^d) (rp : 0 < R)
    (hp : 0 < H) (uh : U ≤ H) (wh : W ≤ H)
    (cp : cap (d+1) H R) :
    S.card ≤ bill (d+1) R := by
  have hit (i) (hi : i ∈ S) : (q:ℤ) ∣ (m+x i)^2*y i-z :=
    ((Int.natCast_dvd_natCast.mpr ql)).trans (con i hi)
  have res : Set.InjOn (fun i => (x i:ZMod q)) ↑S := by
    intro i hi j hj e
    apply inj hi hj
    by_contra ne
    have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e
    have le := Int.natAbs_le_of_dvd_ne_zero dv (sub_ne_zero.mpr (Ne.symm ne))
    obtain ⟨a,b⟩ := rangeX i hi
    obtain ⟨c,f⟩ := rangeX j hj
    omega
  have b (i) (hi : i ∈ S) : (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H :=
    ⟨(rangeX i hi).2.trans uh,(rangeY i hi).trans wh⟩
  have g := extract hp b (singular (fun i hi => (rangeX i hi).2) rangeY con small)
  exact graph_count ⟨pr,unit,inj,res,hit⟩ g hp rp b cp

lemma eventual_cap (d M : ℕ) : ∀ᶠ R : ℕ in atTop, cap d (R^M) R := by
  induction d with
  | zero => exact Eventually.of_forall (fun _ e h => by omega)
  | succ d ih =>
    let k := 1+(1+M*(d+1+1)*Size (d+1))*Size d
    filter_upwards [ih,eventually_ge_atTop (Size d).factorial,
      eventually_ge_atTop (Size (d+1)).factorial,divisor_cap k] with R prev f g dc
    intro e he
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ he) with le|rfl
    · exact prev e le
    have bd : detBound e (R^M) ≤ R^k := by
      unfold detBound k
      apply (Nat.mul_le_mul f (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ g) _)).trans_eq
      simp only [pow_add,pow_one,pow_mul]
    exact fun n np nx => dc n np (nx.trans bd)

end PairBound.Triple

-- PairRational.lean
/-! Dirichlet approximation on the rational grid. The error in the
integer line equation is rounded down after controlling it over ℝ. -/
namespace PairBound
open Finset
noncomputable section

def Point.U (p : Point) : ℝ := (p.u:ℝ)/p.v
def Point.V (p : Point) : ℝ := (p.r:ℝ)/p.s
def bucket (Y : ℕ) (p : Point) : ℕ := ⌊(Y:ℝ)^2*p.U⌋₊

def fits (Y i : ℕ) (q : ℚ) : Prop :=
  q.den ≤ Y ∧ |(q.den:ℤ)*i - q.num*(Y:ℤ)^2| ≤ Y

lemma fit_exists (Y i : ℕ) (yp : 0 < Y) : ∃ q : ℚ, fits Y i q := by
  obtain ⟨q,e,d⟩ := Real.exists_rat_abs_sub_le_and_den_le ((i:ℝ)/Y^2) yp
  refine ⟨q,d,?_⟩
  have bp := q.den_pos
  rw [Rat.cast_def,div_sub_div _ _ (by positivity : (Y:ℝ)^2 ≠ 0) (by positivity : (q.den:ℝ) ≠ 0),
    abs_div,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2*q.den)] at e
  have mul := (div_le_div_iff₀ (by positivity) (by positivity)).mp e
  have l : (Y:ℝ)^2*q.den ≤ (Y:ℝ)*((Y+1)*q.den) := by
    nlinarith [show (0:ℝ) ≤ (Y:ℝ)*q.den by positivity]
  have r := le_of_mul_le_mul_right (mul.trans (by simpa using l)) (by positivity)
  rw [mul_comm (i:ℝ),mul_comm ((Y:ℝ)^2) (q.num:ℝ)] at r
  exact_mod_cast r

def approx (Y i : ℕ) : ℚ :=
  if h : 0 < Y then (fit_exists Y i h).choose else 0

lemma good {Y : ℕ} (yp : 0 < Y) (i : ℕ) : fits Y i (approx Y i) := by
  simpa [approx,yp] using (fit_exists Y i yp).choose_spec

lemma reduced (q : ℚ) : IsCoprime (q.den:ℤ) q.num := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact q.reduced.symm

variable {W Y i : ℕ} {q : ℚ} {p : Point}

lemma bucket_close (nonneg : 0 ≤ p.U) (key : bucket Y p = i) :
    |(Y:ℝ)^2*p.U-i| ≤ 1 := by
  rw [← key,bucket]
  have f := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p.U by positivity)
  have d := Nat.lt_floor_add_one ((Y:ℝ)^2*p.U)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma bucket_spread {p' : Point} (yp : 0 < Y) (nonneg : 0 ≤ p.U)
    (nonneg' : 0 ≤ p'.U) (key : bucket Y p = bucket Y p') :
    |p.U-p'.U| ≤ 1/(Y:ℝ)^2 := by
  have l := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p.U by positivity)
  have u := Nat.lt_floor_add_one ((Y:ℝ)^2*p.U)
  have l' := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p'.U by positivity)
  have u' := Nat.lt_floor_add_one ((Y:ℝ)^2*p'.U)
  unfold bucket at key
  rw [key] at l u
  rw [le_div_iff₀ (by positivity)]
  have id : |p.U-p'.U| *(Y:ℝ)^2 = |(p.U-p'.U)*(Y:ℝ)^2| := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2)]
  rw [id]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma line_bound (yp : 0 < Y) (fq : fits Y i q) (vp : 0 < p.v) (v : p.v ≤ W)
    (nonneg : 0 ≤ p.U) (key : bucket Y p = i) :
    |line q.num q.den p| ≤ (↑(2*W/Y:ℕ):ℤ) := by
  have a := bucket_close nonneg key
  have e : |(q.den:ℝ)*i - q.num*(Y:ℝ)^2| ≤ Y := by exact_mod_cast fq.2
  have e₁ := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) q.den)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den),← abs_mul,mul_one,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)] at e₁
  have l := (abs_add_le _ _).trans (add_le_add e₁ e)
  have b : (q.den:ℝ) ≤ Y := by exact_mod_cast fq.1
  have lb : |(Y:ℝ)^2*((q.den:ℝ)*p.U-q.num)| ≤ 2*(Y:ℝ) := by
    rw [show (Y:ℝ)^2*((q.den:ℝ)*p.U-q.num) =
      q.den*((Y:ℝ)^2*p.U-i)+((q.den:ℝ)*i-q.num*(Y:ℝ)^2) by ring]
    linarith
  have g := mul_le_mul_of_nonneg_right lb (show 0 ≤ (p.v:ℝ) by positivity)
  rw [← abs_of_pos (show 0 < (p.v:ℝ) by positivity),← abs_mul] at g
  have id : (Y:ℝ)^2*((q.den:ℝ)*p.U-q.num)*p.v =
      (Y:ℝ)^2*(line q.num q.den p:ℝ) := by
    unfold Point.U line
    push_cast
    field_simp
  rw [id,abs_mul,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2),
    abs_of_pos (show 0 < (p.v:ℝ) by positivity)] at g
  have vw : (p.v:ℝ) ≤ W := by exact_mod_cast v
  have d : |(line q.num q.den p:ℝ)| *Y ≤ 2*(W:ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Y:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left vw (Nat.cast_nonneg (α:=ℝ) Y)]
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  apply (Nat.le_div_iff_mul_le yp).mpr
  have j : |line q.num q.den p| *(Y:ℤ) ≤ 2*(W:ℤ) := by exact_mod_cast d
  rw [← Int.natCast_natAbs] at j
  exact_mod_cast j

end
end PairBound

-- PairSlope.lean
/-! Cancellation for a pair of ratios close to an affine map. -/
namespace PairBound
noncomputable section

structure Near (δ η t x y : ℝ) : Prop where
  small : |x| ≤ δ
  bound : |y| ≤ δ
  approx : |t*x| ≤ δ
  error : |y-t*x| ≤ η

variable {δ η t x y z w : ℝ}

lemma product_error (p : Near δ η t x y) (q : Near δ η t z w) :
    |y*w-(t*x)*(t*z)| ≤ 2*δ*η := by
  rw [show y*w-(t*x)*(t*z) = (y-t*x)*w + (t*x)*(w-t*z) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul p.error q.bound (abs_nonneg _) ((abs_nonneg _).trans p.error))
    (mul_le_mul p.approx q.error (abs_nonneg _) ((abs_nonneg _).trans p.approx))).trans
  exact le_of_eq (by ring)

theorem cancellation {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ}
    (p : Near δ η t x₁ y₁) (q : Near δ η t x₂ y₂)
    (r : Near δ η t x₃ y₃) (s : Near δ η t x₄ y₄) :
    |x₁*x₂*y₃*y₄ - x₃*x₄*y₁*y₂| ≤ 4*δ^3*η := by
  have dp := (abs_nonneg _).trans p.small
  have ep := (abs_nonneg _).trans p.error
  rw [show x₁*x₂*y₃*y₄ - x₃*x₄*y₁*y₂ =
    x₁*x₂*(y₃*y₄-(t*x₃)*(t*x₄)) - x₃*x₄*(y₁*y₂-(t*x₁)*(t*x₂)) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul (x₃*x₄),abs_mul x₁,abs_mul x₃]
  apply (add_le_add (mul_le_mul (mul_le_mul p.small q.small (abs_nonneg _) dp)
    (product_error r s) (abs_nonneg _) (mul_nonneg dp dp))
    (mul_le_mul (mul_le_mul r.small s.small (abs_nonneg _) dp)
    (product_error p q) (abs_nonneg _) (mul_nonneg dp dp))).trans
  exact le_of_eq (by ring)

end
end PairBound

-- PairParabola.lean
/-! Both coordinates give useful bins. These estimates keep track of
the slope even close to the left edge of the scaled parabola. -/
namespace PairBound
noncomputable section

structure Band (R E x y : ℝ) : Prop where
  nn : 0 ≤ x
  lo : 1 ≤ R*x
  hi : x ≤ R
  err : |y-x^2| ≤ E

variable {R E x y z w a u σ : ℝ}

lemma diff_sq (p : Band R E x y) (q : Band R E z w) :
    |(y-w) - (x-z)*(x+z)| ≤ 2*E := by
  rw [show y-w-(x-z)*(x+z) = (y-x^2)-(w-z^2) by ring,two_mul]
  exact (abs_sub ..).trans (add_le_add p.err q.err)

lemma inverse_gap (p : Band R E x y) (q : Band R E z w) :
    |x-z| ≤ R*(2*E + |y-w|) := by
  have rn := p.nn.trans p.hi
  have d := diff_sq p q
  have e : |(x-z)*(x+z)| ≤ 2*E + |y-w| := by
    rw [show (x-z)*(x+z) = (y-w)-((y-w)-(x-z)*(x+z)) by ring,add_comm (2*E)]
    exact (abs_sub ..).trans (add_le_add le_rfl d)
  rw [abs_mul,abs_of_nonneg (add_nonneg p.nn q.nn)] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left e rn)
  have one : 1 ≤ R*(x+z) := by nlinarith [p.lo,mul_nonneg rn q.nn]
  linarith [mul_le_mul_of_nonneg_left one (abs_nonneg (x-z))]

lemma same_box (large : 4 ≤ R) (eps : E ≤ σ) (p : Band R E x y) (q : Band R E z w)
    (bin : |x-z| ≤ σ ∨ |y-w| ≤ σ) : |x-z| ≤ R^2*σ := by
  have sn := (abs_nonneg _).trans (p.err.trans eps)
  have mul : 3*R ≤ R^2 := by nlinarith
  rcases bin with h|h
  · exact h.trans (le_mul_of_one_le_left sn (by nlinarith))
  apply (inverse_gap p q).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right mul sn)
  linarith [mul_le_mul_of_nonneg_left (show 2*E+|y-w| ≤ 3*σ by linarith)
    (show 0 ≤ R by linarith)]

lemma near_band (large : 4 ≤ R) (eps : E ≤ σ) (curv : (R^2*σ)^2 ≤ E)
    (p : Band R E x y) (q : Band R E z w) (r : Band R E a u)
    (pq : |x-z| ≤ R^2*σ) (pr : |x-a| ≤ R^2*σ) (qr : |z-a| ≤ R^2*σ) :
    Near (R^2*(R^2*σ)) (4*E) (2*a) (x-z) (y-w) := by
  let D := R^2*σ
  have dn : 0 ≤ D := (abs_nonneg _).trans pq
  have ad : E ≤ D := eps.trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans (p.err.trans eps)) (by nlinarith))
  have d := diff_sq p q
  have final : 2*E+D*(2*R) ≤ R^2*D := by
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : 2+2*R ≤ R^2) dn]
  refine ⟨pq.trans (le_mul_of_one_le_left dn (by nlinarith)),?_,?_,?_⟩
  · rw [show y-w = (y-w-(x-z)*(x+z)) + (x-z)*(x+z) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (add_nonneg p.nn q.nn)]
    exact (add_le_add d (mul_le_mul pq (by linarith [p.hi,q.hi] : x+z ≤ 2*R)
      (add_nonneg p.nn q.nn) dn)).trans final
  · rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r.nn),mul_comm]
    exact (mul_le_mul pq (by linarith [r.hi] : 2*a ≤ 2*R)
      (mul_nonneg (by norm_num) r.nn) dn).trans
      (le_trans (le_add_of_nonneg_left (by linarith [(abs_nonneg _).trans p.err])) final)
  rw [show y-w-2*a*(x-z) = (y-w-(x-z)*(x+z))+(x-z)*((x-a)+(z-a)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add d (mul_le_mul pq ((abs_add_le ..).trans (add_le_add pr qr))
    (abs_nonneg _) dn)).trans
  linarith

end
end PairBound

-- PairCross.lean
/-! A strict real estimate forces the integral cross product to vanish. -/
namespace PairBound
open Finset
noncomputable section

def Point.base (p : Point) : Prop := 0 < p.v ∧ 0 < p.s
def Point.denom (p : Point) : ℝ := (p.v:ℝ)*p.s

def realCross (z p q r : Point) :=
  (z.U-p.U)*(q.U-r.U)*(z.V-r.V)*(q.V-p.V) -
  (z.U-r.U)*(q.U-p.U)*(z.V-p.V)*(q.V-r.V)

variable {z p q r : Point}

lemma du_eq (hp : p.base) (hq : q.base) :
    (du p q:ℝ) = (p.U-q.U)*(p.v:ℝ)*q.v := by
  have a := hp.1
  have b := hq.1
  unfold du Point.U
  push_cast
  field_simp

lemma dv_eq (hp : p.base) (hq : q.base) :
    (dv p q:ℝ) = (p.V-q.V)*(p.s:ℝ)*q.s :=
  du_eq (p:=p.swap) (q:=q.swap) ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩

lemma cross_eq (hz : z.base) (hp : p.base) (hq : q.base) (hr : r.base) :
    (cross z p q r:ℝ) = realCross z p q r * (z.denom*p.denom*q.denom*r.denom) := by
  unfold cross realCross Point.denom
  push_cast
  rw [du_eq hz hp,du_eq hq hr,dv_eq hz hr,dv_eq hq hp,du_eq hz hr,
    du_eq hq hp,dv_eq hz hp,dv_eq hq hr]
  ring

lemma cast_small {x : ℤ} (h : |(x:ℝ)| < 1) : x = 0 := by
  have a : |x| < 1 := by exact_mod_cast h
  have := abs_lt.mp a
  omega

lemma Point.denom_pos (h : p.base) : 0 < p.denom :=
  mul_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

variable {ι : Type} {P : ι → Point} {S : Finset ι} {δ η t B : ℝ}

theorem force_flat (pos : ∀ i ∈ S, (P i).base)
    (den : ∀ i ∈ S, (P i).denom ≤ B)
    (near : ∀ i ∈ S, ∀ j ∈ S, Near δ η t ((P i).U-(P j).U) ((P i).V-(P j).V))
    (tiny : 4*δ^3*η*B^4 < 1) : flat P S := by
  intro a ha b hb c hc d hd
  apply cast_small
  rw [cross_eq (pos a ha) (pos b hb) (pos c hc) (pos d hd),abs_mul,
    abs_of_pos (mul_pos (mul_pos (mul_pos (Point.denom_pos (pos a ha))
      (Point.denom_pos (pos b hb))) (Point.denom_pos (pos c hc)))
        (Point.denom_pos (pos d hd)))]
  have small : |realCross (P a) (P b) (P c) (P d)| ≤ 4*δ^3*η :=
    cancellation (near a ha b hb) (near c hc d hd) (near a ha d hd) (near c hc b hb)
  have nn (i : ι) (hi : i ∈ S) := (Point.denom_pos (pos i hi)).le
  have bn := (nn a ha).trans (den a ha)
  have big : (P a).denom*(P b).denom*(P c).denom*(P d).denom ≤ B^4 := by
    rw [show B^4 = B*B*B*B by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (den a ha) (den b hb) (nn b hb) bn)
      (den c hc) (nn c hc) (mul_nonneg bn bn)) (den d hd) (nn d hd)
      (mul_nonneg (mul_nonneg bn bn) bn)
  exact lt_of_le_of_lt (mul_le_mul small big
    (mul_nonneg (mul_nonneg (mul_nonneg (nn a ha) (nn b hb)) (nn c hc)) (nn d hd))
    ((abs_nonneg _).trans small)) tiny

end
end PairBound

-- PairScale.lean
/-! The geometric estimates require just four natural-number inequalities.
They will be checked separately for each power range. -/
namespace PairBound
noncomputable section

structure Scale (R X Q V Y : ℕ) : Prop where
  large : 4 ≤ R
  xp : 0 < X
  yp : 0 < Y
  close : R^5*Y^2 ≤ X
  curv : X ≤ Y^4
  tiny : 16*R^17*(Q*V)^4 < X*Y^6
  sep : 2*R^6*Q^2 < X

def err (R X : ℕ) : ℝ := (R:ℝ)^5 / X
def step (Y : ℕ) : ℝ := 1 / (Y:ℝ)^2

variable {R X Q V Y : ℕ}

lemma Scale.real (s : Scale R X Q V Y) : (4:ℝ) ≤ R := by exact_mod_cast s.large

lemma Scale.close' (s : Scale R X Q V Y) : err R X ≤ step Y := by
  have xp := s.xp
  have yp := s.yp
  unfold err step
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast s.close

lemma Scale.curv' (s : Scale R X Q V Y) : ((R:ℝ)^2*step Y)^2 ≤ err R X := by
  have xp := s.xp
  have yp := s.yp
  have le : (R:ℝ)^4 ≤ (R:ℝ)^5 := pow_le_pow_right₀ (by linarith [s.real]) (by decide)
  have hi : (X:ℝ) ≤ (Y:ℝ)^4 := by exact_mod_cast s.curv
  unfold err step
  field_simp
  linarith [mul_le_mul le hi (Nat.cast_nonneg (α:=ℝ) X) (by positivity)]

lemma Scale.tiny' (s : Scale R X Q V Y) :
    4*((R:ℝ)^2*((R:ℝ)^2*step Y))^3*(4*err R X)*((Q:ℝ)*V)^4 < 1 := by
  have xp := s.xp
  have yp := s.yp
  have u : 16*(R:ℝ)^17*((Q:ℝ)*V)^4 < (X:ℝ)*Y^6 := by exact_mod_cast s.tiny
  unfold step err
  field_simp
  linarith

lemma Scale.sep' (s : Scale R X Q V Y) : (R:ℝ)*(2*err R X)*(Q:ℝ)^2 < 1 := by
  have xp := s.xp
  have u : 2*(R:ℝ)^6*(Q:ℝ)^2 < X := by exact_mod_cast s.sep
  unfold err
  field_simp
  linarith

end
end PairBound

-- PairBox.lean
/-! Translate the integer witness equation into the scaled band estimate.
The sign of the shift difference is immaterial. -/
namespace PairBound
noncomputable section

structure Box (R X Q V : ℕ) (p : Point) : Prop where
  up : 0 < p.u
  vp : 0 < p.v
  rp : 0 < p.r
  sp : 0 < p.s
  uq : p.u ≤ Q
  vq : p.v ≤ Q
  rv : p.r ≤ V
  sv : p.s ≤ V
  left : p.v ≤ (R:ℤ)*p.u
  right : p.u ≤ (R:ℤ)*p.v
  high : (X:ℤ) ≤ (R:ℤ)^2*(p.u^2*p.s)
  diff : |eqn false p| ≤ R

variable {R X Q V Y : ℕ} {p q : Point}

lemma Box.base (b : Box R X Q V p) : p.base := ⟨b.vp,b.sp⟩

lemma Box.den (b : Box R X Q V p) : p.denom ≤ (Q:ℝ)*V := by
  unfold Point.denom
  exact mul_le_mul (by exact_mod_cast b.vq) (by exact_mod_cast b.sv)
    (by exact_mod_cast b.sp.le) (by positivity)

lemma Box.lo (b : Box R X Q V p) : (X:ℝ) ≤ (R:ℝ)^4*((p.v:ℝ)^2*p.s) := by
  have k : (X:ℤ) ≤ (R:ℤ)^4*(p.v^2*p.s) := by
    apply b.high.trans
    have le := pow_le_pow_left₀ b.up.le b.right 2
    have t := mul_le_mul_of_nonneg_right le b.sp.le
    apply (mul_le_mul_of_nonneg_left t (sq_nonneg (R:ℤ))).trans
    exact le_of_eq (by ring)
  exact_mod_cast k

lemma Box.toBand (b : Box R X Q V p) (xp : 0 < X) :
    Band R (err R X) p.U p.V := by
  have vp : 0 < (p.v:ℝ) := by exact_mod_cast b.vp
  have sp : 0 < (p.s:ℝ) := by exact_mod_cast b.sp
  have up : 0 < (p.u:ℝ) := by exact_mod_cast b.up
  unfold Point.U Point.V
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ vp,one_mul]
    exact_mod_cast b.left
  · rw [div_le_iff₀ vp]
    exact_mod_cast b.right
  have id : (p.r:ℝ)/p.s-((p.u:ℝ)/p.v)^2 =
      -(eqn false p:ℝ)/((p.v:ℝ)^2*p.s) := by
    simp only [eqn,Bool.false_eq_true,ite_false]
    push_cast
    field_simp
    ring
  have k : |(eqn false p:ℝ)| ≤ R := by exact_mod_cast b.diff
  rw [id,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < (p.v:ℝ)^2*p.s),err,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul k b.lo (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma Box.rangeU (b : Box R X Q V p) (s : Scale R X Q V Y) :
    0 ≤ p.U ∧ p.U ≤ ↑(2*R^2:ℕ) := by
  have t := b.toBand s.xp
  refine ⟨t.nn,t.hi.trans ?_⟩
  push_cast
  nlinarith [s.real]

lemma Box.rangeV (b : Box R X Q V p) (s : Scale R X Q V Y) :
    0 ≤ p.V ∧ p.V ≤ ↑(2*R^2:ℕ) := by
  have t := b.toBand s.xp
  have rp := b.rp
  have sp := b.sp
  refine ⟨by unfold Point.V;positivity,?_⟩
  have yp := s.yp
  have yi : (1:ℝ) ≤ Y := by exact_mod_cast yp
  have e : step Y ≤ 1 := by
    rw [step,div_le_iff₀ (by positivity)]
    nlinarith
  have k := (abs_le.mp (t.err.trans (s.close'.trans e))).2
  push_cast
  nlinarith [s.real,pow_le_pow_left₀ t.nn t.hi 2]

lemma Box.rigid (u : Box R X Q V p) (v : Box R X Q V q)
    (s : Scale R X Q V Y) (same : p.V = q.V) :
    p.u*q.v = q.u*p.v := by
  have d := inverse_gap (u.toBand s.xp) (v.toBand s.xp)
  rw [same,sub_self,abs_zero,add_zero] at d
  have den : (p.v:ℝ)*q.v ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast u.vq) (by exact_mod_cast v.vq)
      (by exact_mod_cast v.vp.le) (by positivity)
  have pos : (0:ℝ) < (p.v:ℝ)*q.v := mul_pos
    (by exact_mod_cast u.vp) (by exact_mod_cast v.vp)
  apply sub_eq_zero.mp
  change du p q = 0
  apply cast_small
  rw [du_eq u.base v.base,mul_assoc,abs_mul,abs_of_pos pos]
  exact (mul_le_mul d den pos.le ((abs_nonneg _).trans d)).trans_lt s.sep'

end
end PairBound

-- PairBins.lean
/-! Counting rational bins with the same denominator. No average
equidistribution of the modular inverses is assumed. -/
namespace PairBound
open Finset
noncomputable section

variable {b Y K i : ℕ} {a : ℤ}

lemma numerator_limit (yp : 0 < Y) (bp : 0 < b) (top : i ≤ K*Y^2)
    (fit : |(b:ℤ)*i-a*(Y:ℤ)^2| ≤ Y) :
    a ∈ Icc (-((↑((K+1)*b:ℕ)):ℤ)) (↑((K+1)*b:ℕ)) := by
  have lt : (1:ℤ) ≤ Y := by exact_mod_cast yp
  have bt : (1:ℤ) ≤ b := by exact_mod_cast bp
  have g : (i:ℤ) ≤ K*(Y:ℤ)^2 := by exact_mod_cast top
  have k : (Y:ℤ) ≤ b*(Y:ℤ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right bt (sq_nonneg (Y:ℤ))]
  have lo := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg i)
  have up := mul_le_mul_of_nonneg_left g (Int.natCast_nonneg b)
  have mid := mul_nonneg (Int.natCast_nonneg K)
    (show 0 ≤ (b:ℤ)*(Y:ℤ)^2 by positivity)
  obtain ⟨t,s⟩ := abs_le.mp fit
  rw [mem_Icc]
  push_cast
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (Y:ℤ)^2)
    linarith
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (Y:ℤ)^2)
    linarith

lemma width_count {T : Finset ℕ} (bp : 0 < b)
    (fit : ∀ i ∈ T, |(b:ℤ)*i-a*(Y:ℤ)^2| ≤ Y) :
    T.card ≤ (2*Y)/b + 1 := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  let j := T.min' ne
  have sub : T ⊆ Icc j (j+2*Y/b) := by
    intro i hi
    have le : j ≤ i := min'_le _ i hi
    have hj := (abs_le.mp (fit j (min'_mem T ne))).1
    have hu := (abs_le.mp (fit i hi)).2
    have d : ((↑(i-j:ℕ)):ℤ)*b ≤ 2*(Y:ℤ) := by
      rw [Nat.cast_sub le]
      linarith
    have k : (i-j)*b ≤ 2*Y := by exact_mod_cast d
    have up := (Nat.le_div_iff_mul_le bp).mpr k
    exact mem_Icc.mpr ⟨le,by omega⟩
  apply (card_le_card sub).trans
  rw [Nat.card_Icc,Nat.add_assoc, Nat.add_sub_cancel_left]

def grid (K Y : ℕ) := Icc 0 (K*Y^2)
def layer (K Y b : ℕ) := (grid K Y).filter (fun i => (approx Y i).den = b)

theorem layer_count (K : ℕ) (bp : 0 < b) (by' : b ≤ Y) :
    (layer K Y b).card ≤ 9*(K+1)*Y := by
  have yp := bp.trans_le by'
  let num := fun i => (approx Y i).num
  have fits' (i : ℕ) (hi : i ∈ layer K Y b) :
      |(b:ℤ)*i-num i*(Y:ℤ)^2| ≤ Y := by
    rw [← (mem_filter.mp hi).2]
    exact (good yp i).2
  let D := (K+1)*b
  have map (i : ℕ) (hi : i ∈ layer K Y b) : num i ∈ Icc (-(D:ℤ)) D :=
    numerator_limit yp bp (mem_Icc.mp (mem_filter.mp hi).1).2 (fits' i hi)
  apply (card_le_mul_card_image_of_maps_to map (2*Y/b+1) ?_).trans
  · rw [Int.card_Icc]
    have c : ((D:ℤ)+1- -D).toNat ≤ 3*D := by
      have dp : 0 < D := by unfold D; positivity
      omega
    apply (Nat.mul_le_mul_left _ c).trans
    have s : (2*Y/b+1)*b ≤ 3*Y := by rw [add_mul,one_mul]; have := Nat.div_mul_le_self (2*Y) b;omega
    calc
      _ = 3*(K+1)*((2*Y/b+1)*b) := by unfold D;ring
      _ ≤ 3*(K+1)*(3*Y) := Nat.mul_le_mul_left _ s
      _ = _ := by ring
  intro a _
  apply width_count (a:=a) bp
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact fits' i (mem_filter.mp hi).1

end
end PairBound

-- PairTotal.lean
/-! Sum the per-level bound over rational bins and denominators.
The dyadic harmonic estimate uses only natural numbers. -/
namespace PairBound
open Finset
open scoped Classical
noncomputable section

lemma dyadic_sum (W m : ℕ) :
    ∑ b ∈ Ioc 0 (2^m:ℕ), W/b ≤ (m+1)*W := by
  induction m with
  | zero => simp [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ m ih =>
    let y := (2:ℕ)^m
    have yp : 0 < y := by unfold y;positivity
    rw [pow_succ,← sum_Ioc_consecutive (fun b => W/b) (Nat.zero_le y) (by omega)]
    apply (Nat.add_le_add ih (show ∑ b ∈ Ioc y (y*2), W/b ≤ W from ?_)).trans
    · rw [add_mul (m+1) 1,one_mul]
    calc
      _ ≤ ∑ _ ∈ Ioc y (y*2), W/y := sum_le_sum
        (fun _ hb => Nat.div_le_div_left (mem_Ioc.mp hb).1.le yp)
      _ = W/y*y := by
        rw [sum_const,smul_eq_mul,Nat.card_Ioc,show y*2-y=y by omega,mul_comm]
      _ ≤ _ := Nat.div_mul_le_self W y

lemma bin_sum {m Y : ℕ} (W : ℕ) (power : Y = 2^m) :
    ∑ b ∈ Ioc 0 Y, ((2*(2*W/Y)+1)*3 + (W/b+1)) ≤ 4*Y+(m+13)*W := by
  have d : ∑ b ∈ Ioc 0 Y, W/b ≤ (m+1)*W := power ▸ dyadic_sum W m
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    Nat.card_Ioc,Nat.sub_zero]
  linarith [Nat.div_mul_le_self (2*W) Y]

variable {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ} {W Y K Z R m : ℕ} {rev : Bool}

def group (Y : ℕ) (p : ι → Point) (S : Finset ι) (i : ℕ) :=
  S.filter (fun j => bucket Y (p j) = i)

theorem total (inj : simple p S) (inj' : simple (Point.swap ∘ p) S)
    (f : ∀ i, flat p (group Y p S i)) (g : wedges p S Z)
    (nz : h ≠ 0) (small : h.natAbs ≤ Z) (eq : ∀ i ∈ S, eqn rev (p i) = h)
    (rp : 1 ≤ R) (τ : tauCap (Z^15) R) (power : Y = 2^m)
    (rangeV : ∀ i ∈ S, 0 < (p i).v ∧ (p i).v ≤ W)
    (rangeU : ∀ i ∈ S, 0 ≤ (p i).U ∧ (p i).U ≤ K) :
    S.card ≤ 9*(K+1)*Y*(2*R)*(4*Y+(m+13)*W) := by
  have yp : 0 < Y := by rw [power];positivity
  have togrid (j : ι) (hj : j ∈ S) : bucket Y (p j) ∈ grid K Y := by
    apply mem_Icc.mpr
    refine ⟨Nat.zero_le _,?_⟩
    have n := (rangeU j hj).1
    have le := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*(p j).U by positivity)
    have t := le.trans (mul_le_mul_of_nonneg_left (rangeU j hj).2 (sq_nonneg _))
    rw [mul_comm _ (K:ℝ)] at t
    unfold bucket
    exact_mod_cast t
  have per (i : ℕ) :
      (group Y p S i).card ≤ 2*R*((2*(2*W/Y)+1)*3 + (W/(approx Y i).den+1)) := by
    let T := group Y p S i
    have sub : T ⊆ S := filter_subset ..
    exact levels (p:=p) (fun a ha b hb => inj a (sub ha) b (sub hb))
      (fun a ha b hb => inj' a (sub ha) b (sub hb)) (f i)
      (fun a ha b hb => g a (sub ha) b (sub hb)) nz small
      (fun a ha => eq a (sub ha)) rp τ (approx Y i).den_pos (reduced _)
      (fun j hj => ⟨(rangeV j (sub hj)).1.le,(rangeV j (sub hj)).2⟩)
      (fun j hj => line_bound yp (good yp i) (rangeV j (sub hj)).1
        (rangeV j (sub hj)).2 (rangeU j (sub hj)).1 (mem_filter.mp hj).2)
  have map (i : ℕ) (_ : i ∈ grid K Y) : (approx Y i).den ∈ Ioc 0 Y :=
    mem_Ioc.mpr ⟨(approx Y i).den_pos,(good yp i).1⟩
  rw [card_eq_sum_card_fiberwise (f:=fun j => bucket Y (p j)) (t:=grid K Y)
    (fun j hj => togrid j hj)]
  change ∑ i ∈ grid K Y, (group Y p S i).card ≤ _
  rw [← sum_fiberwise_of_maps_to map]
  apply le_trans _ (Nat.mul_le_mul_left (9*(K+1)*Y*(2*R)) (bin_sum W power))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have cnt := layer_count K (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2
  apply le_trans (b:=∑ _ ∈ layer K Y b, 2*R*((2*(2*W/Y)+1)*3+(W/b+1)))
  · apply sum_le_sum
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact per i
  rw [sum_const,smul_eq_mul,mul_assoc (9*(K+1)*Y)]
  exact Nat.mul_le_mul_right _ cnt

end
end PairBound

-- PairConfig.lean
/-! Verify the hypotheses of the counting theorem for coordinate boxes
in both orientations. -/
namespace PairBound
open Finset
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι} {R X Q V Y Z : ℕ}

theorem simple_swap (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (inj : simple p S) : simple (Point.swap ∘ p) S := by
  intro i hi j hj e
  have bi := box i hi
  have bj := box j hj
  apply inj i hi j hj
  apply bi.rigid bj s
  unfold Point.V
  have a := bi.sp
  have b := bj.sp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  change (p i).r*(p j).s = (p j).r*(p i).s at e
  exact_mod_cast e

lemma coord_wedge {a b c d : ℤ} {N : ℕ} (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (aa : a ≤ N) (bb : b ≤ N) (cc : c ≤ N)
    (dd : d ≤ N) : (a*b-c*d).natAbs ≤ 2*N^2 := by
  have up {n : ℤ} (h : 0 < n) (hi : n ≤ N) : n.natAbs ≤ N := by omega
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul (up ap aa) (up bp bb))
    (Nat.mul_le_mul (up cp cc) (up dp dd))

lemma all_wedges (box : ∀ i ∈ S, Box R X Q V (p i))
    (qz : 2*Q^2 ≤ Z) (vz : 2*V^2 ≤ Z) : wedges p S Z := by
  intro i hi j hj
  have a := box i hi
  have b := box j hj
  exact ⟨(coord_wedge a.up b.vp b.up a.vp a.uq b.vq b.uq a.vq).trans qz,
    (coord_wedge a.rp b.sp b.rp a.sp a.rv b.sv b.rv a.sv).trans vz⟩

lemma flat_box (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (same : ∀ i ∈ S, ∀ j ∈ S,
      bucket Y (p i) = bucket Y (p j) ∨ bucket Y (p i).swap = bucket Y (p j).swap) :
    flat p S := by
  rcases S.eq_empty_or_nonempty with empty|⟨z,hz⟩
  · simp [empty,flat]
  have close (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      |(p i).U-(p j).U| ≤ (R:ℝ)^2*step Y := by
    have a := box i hi
    have b := box j hj
    apply same_box s.real s.close' (a.toBand s.xp) (b.toBand s.xp)
    rcases same i hi j hj with d|d
    · exact .inl (bucket_spread s.yp (a.rangeU s).1 (b.rangeU s).1 d)
    · exact .inr (bucket_spread (p:=(p i).swap) (p':=(p j).swap)
        s.yp (a.rangeV s).1 (b.rangeV s).1 d)
  exact force_flat (fun i h => (box i h).base) (fun i h => (box i h).den)
    (fun i hi j hj => near_band s.real s.close' s.curv'
      ((box i hi).toBand s.xp) ((box j hj).toBand s.xp) ((box z hz).toBand s.xp)
      (close i hi j hj) (close i hi z hz) (close j hj z hz)) s.tiny'

lemma direct_bins (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i)) (l : ℕ) :
    flat p (group Y p S l) :=
  flat_box s (fun i h => box i (mem_filter.mp h).1)
    (fun _ hi _ hj => .inl ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

lemma reverse_bins (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i)) (l : ℕ) :
    flat (Point.swap ∘ p) (group Y (Point.swap ∘ p) S l) := by
  let T := group Y (Point.swap ∘ p) S l
  have f : flat p T := flat_box s (fun i h => box i (mem_filter.mp h).1)
    (fun _ hi _ hj => .inr ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  intro a ha b hb c hc d hd
  simp only [Function.comp_apply,cross_swap,f a ha b hb c hc d hd,neg_zero]

end
end PairBound

namespace PairBound
open Finset

variable {ι : Type} {p : ι → Point} {S : Finset ι} {R X Q V W Y Z m : ℕ} {h : ℤ}

/-- A finite uniform estimate for the points in the box. The cheaper of
Q and V may always be used for W. -/
theorem points_bound (s : Scale R X Q V Y) (box : ∀ i ∈ S, Box R X Q V (p i))
    (inj : simple p S) (qz : 2*Q^2 ≤ Z) (vz : 2*V^2 ≤ Z)
    (nz : h ≠ 0) (small : h.natAbs ≤ Z) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (τ : tauCap (Z^15) R) (power : Y = 2^m) (choose : W = Q ∨ W = V) :
    S.card ≤ 9*(2*R^2+1)*Y*(2*R)*(4*Y+(m+13)*W) := by
  have g := all_wedges box qz vz
  have rp : 1 ≤ R := le_trans (by decide) s.large
  have inj' := simple_swap s box inj
  rcases choose with rfl|rfl
  · exact total inj inj' (direct_bins s box) g nz small eq rp τ power
      (fun i hi => ⟨(box i hi).vp,(box i hi).vq⟩) (fun i hi => (box i hi).rangeU s)
  exact total (rev:=true) inj' inj (reverse_bins s box)
    (fun i hi j hj => (g i hi j hj).symm) nz small
    (fun i hi => (swapped (p i)).trans (eq i hi)) rp τ power
    (fun i hi => ⟨(box i hi).sp,(box i hi).sv⟩) (fun i hi => (box i hi).rangeV s)

end PairBound

-- PairPowers.lean
/-! Specialization to geometric ranges R^i < q,r ≤ R^(i+1).
The grid can be chosen a little finer than the minimum, with just
four extra powers of the base R. -/
namespace PairBound
open Finset Filter

def gridPower (k i : ℕ) := 10*k+(12*k-i)+4
def widthPower (k i : ℕ) := min (i+1) (36*k-2*i)

variable {R k i j : ℕ}

theorem scale_range (rp : 4 ≤ R) (kp : 2 ≤ k) (lo : 11*k ≤ i) (hi : i ≤ 14*k) :
    Scale R (R^(36*k)) (R^(i+1)) (R^(36*k-2*i)) (R^gridPower k i) := by
  have pos : 0 < R := by omega
  refine ⟨rp,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold gridPower
    omega
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right pos
    unfold gridPower
    omega
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^17)
      (show 16 ≤ R^2 from Nat.pow_le_pow_left rp 2))).trans_lt
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    unfold gridPower
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^6)
    (show 2 ≤ R^1 by simp;omega))).trans_lt
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  omega

lemma width_choice (R k i : ℕ) :
    R^widthPower k i = R^(i+1) ∨ R^widthPower k i = R^(36*k-2*i) := by
  unfold widthPower
  rcases le_total (i+1) (36*k-2*i) with h|h
  · exact .inl (by rw [min_eq_left h])
  · exact .inr (by rw [min_eq_right h])

lemma grid_cost (rp : 0 < R) (lo : 11*k ≤ i) :
    (R^gridPower k i)^2 ≤ R^(22*k+8) ∧
    R^gridPower k i*R^widthPower k i ≤ R^(22*k+8) := by
  rw [← pow_mul,← pow_add]
  constructor <;> apply Nat.pow_le_pow_right rp
  · unfold gridPower
    omega
  · unfold gridPower widthPower
    omega

lemma square_pow (j : ℕ) (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

lemma log_cost (big : 11*k+17 ≤ j) (lo : 11*k ≤ i) : j*gridPower k i+13 ≤ 2^j := by
  apply le_trans _ (square_pow j (by omega))
  have h : gridPower k i+13 ≤ j := by unfold gridPower;omega
  nlinarith [Nat.mul_le_mul_left j h]

lemma point_cost {Y W m : ℕ} (rp : 128 ≤ R) (ml : m+13 ≤ R)
    (yy : Y^2 ≤ R^(22*k+8)) (yw : Y*W ≤ R^(22*k+8)) :
    9*(2*R^2+1)*Y*(2*R)*(4*Y+(m+13)*W) ≤ R^(22*k+13) := by
  have t : 2*R^2+1 ≤ 3*R^2 := by nlinarith
  have g : Y*(4*Y+(m+13)*W) ≤ 2*R*R^(22*k+8) := by
    calc
      _ = 4*Y^2+(m+13)*(Y*W) := by ring
      _ ≤ R*R^(22*k+8)+R*R^(22*k+8) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) yy) (Nat.mul_le_mul ml yw)
      _ = _ := by ring
  calc
    _ = 18*R*(2*R^2+1)*(Y*(4*Y+(m+13)*W)) := by ring
    _ ≤ 18*R*(3*R^2)*(2*R*R^(22*k+8)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ t) g
    _ = 108*R^(22*k+12) := by ring
    _ ≤ R*R^(22*k+12) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ']

end PairBound

-- PairUniform.lean
/-! The divisor threshold is uniform in the shift difference h, the
height of the bin and the prime range index i. -/
namespace PairBound
open Finset Filter

structure Ready (k j R : ℕ) : Prop where
  power : R = 2^j
  large : 128 ≤ R
  big : 11*k+17 ≤ j
  tau : tauCap ((R^(72*k+1))^15) R

variable {R k i j : ℕ}

lemma ready (k : ℕ) : ∀ᶠ j : ℕ in atTop, Ready k j (2^j) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (divisor_cap ((72*k+1)*15))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 128,
    eventually_ge_atTop (11*k+17)] with j le big top
  have t : j < 2^j := Nat.lt_two_pow_self
  refine ⟨rfl,by omega,top,?_⟩
  rw [← pow_mul]
  exact hL _ (by omega)

lemma wedge_power {a b : ℕ} (rp : 2 ≤ R) (h : a ≤ b) : 2*(R^a)^2 ≤ R^(b*2+1) := by
  rw [pow_succ' R (b*2),← pow_mul]
  exact Nat.mul_le_mul rp (Nat.pow_le_pow_right (by omega) (by omega))

theorem uniform {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ}
    (s : Ready k j R) (kp : 2 ≤ k) (lo : 11*k ≤ i) (hi : i ≤ 14*k)
    (box : ∀ t ∈ S, Box R (R^(36*k)) (R^(i+1)) (R^(36*k-2*i)) (p t))
    (inj : simple p S) (nz : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ t ∈ S, eqn false (p t) = h) :
    S.card ≤ R^(22*k+13) := by
  have large := s.large
  have sc := scale_range (by omega : 4 ≤ R) kp lo hi
  have z (a : ℕ) (ha : a ≤ 36*k) : 2*(R^a)^2 ≤ R^(72*k+1) := by
    rw [show 72*k+1 = 36*k*2+1 by omega]
    exact wedge_power (by omega) ha
  have exp : R^gridPower k i = 2^(j*gridPower k i) := by rw [s.power,pow_mul]
  have le : h.natAbs ≤ R^(72*k+1) :=
    small.trans (Nat.le_self_pow (by omega : 72*k+1 ≠ 0) R)
  have a := points_bound sc box inj (z _ (by omega)) (z _ (by omega))
    nz le eq s.tau exp (width_choice R k i)
  have g := grid_cost (by omega : 0 < R) lo
  exact a.trans (point_cost s.large ((log_cost s.big lo).trans_eq s.power.symm) g.1 g.2)

end PairBound

-- PairWitness.lean
/-! Prime square witnesses, with CRT uniqueness when the product of
the two moduli exceeds the entire search range. -/
namespace PairBound
open Finset

structure Witness (L U n a q : ℕ) : Prop where
  prime : q.Prime
  large : L < q
  small : q ≤ U
  hit : a ≡ n [MOD q^2]

def twin (L U a b n : ℕ) := ∃ q r, Witness L U n a q ∧ Witness L U n b r

variable {L U n m a b q r s t R X V : ℕ}

lemma pair_diff (u : Witness L U n a q) (v : Witness L U n b r)
    (ab : a ≠ b) (aL : a ≤ L) (bL : b ≤ L) : q ≠ r := by
  rintro rfl
  have t := u.large.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) q)
  exact ab ((u.hit.trans v.hit.symm).eq_of_lt_of_lt (aL.trans_lt t) (bL.trans_lt t))

lemma pair_mod (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a q) (v' : Witness L U m b r) (qr : q ≠ r) :
    n ≡ m [MOD q^2*r^2] := by
  have cop := (((Nat.coprime_primes u.prime v.prime).mpr qr).pow_left 2).pow_right 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨u.hit.symm.trans u'.hit,v.hit.symm.trans v'.hit⟩

lemma pair_same (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a s) (_v' : Witness L U m b t)
    (qr : q ≠ r) (cross : q*t = s*r) : q = s ∧ r = t := by
  have d : q ∣ s*r := cross ▸ dvd_mul_right q t
  have h : q = s := by
    rcases u.prime.dvd_mul.mp d with f|f
    · exact ((Nat.dvd_prime u'.prime).mp f).resolve_left u.prime.ne_one
    · exact (qr (((Nat.dvd_prime v.prime).mp f).resolve_left u.prime.ne_one)).elim
  exact ⟨h,Nat.mul_left_cancel u'.prime.pos (by rw [h] at cross; exact cross.symm)⟩

lemma pair_unique (u : Witness L U n a q) (v : Witness L U n b r)
    (u' : Witness L U m a s) (v' : Witness L U m b t)
    (qr : q ≠ r) (cross : q*t = s*r) (x : X < L^4) (hn : n ≤ X) (hm : m ≤ X) :
    n = m := by
  obtain ⟨rfl,rfl⟩ := pair_same u v u' v' qr cross
  have high : X < q^2*r^2 := x.trans_le (by
    rw [show L^4 = L^2*L^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left u.large.le 2) (Nat.pow_le_pow_left v.large.le 2))
  exact (pair_mod u v u' v' qr).eq_of_lt_of_lt (hn.trans_lt high) (hm.trans_lt high)

def pt (n a b q r : ℕ) : Point := ⟨q,r,↑((n-b)/r^2:ℕ),↑((n-a)/q^2:ℕ)⟩

lemma Witness.factor (u : Witness L U n a q) (lt : a < n) :
    q^2*((n-a)/q^2) = n-a :=
  Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lt.le).mp u.hit)

lemma Witness.cofactor (u : Witness L U n a q) (lt : a < n)
    (hn : n ≤ X) (le : X ≤ L^2*V) :
    0 < (n-a)/q^2 ∧ (n-a)/q^2 ≤ V := by
  have qp := u.prime.pos
  have e := u.factor lt
  constructor
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
  rw [e]
  exact le_trans (by omega : n-a ≤ X) (le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u.large.le 2)))

lemma int_factor (u : Witness L U n a q) (lt : a < n) :
    (q:ℤ)^2 * ↑((n-a)/q^2:ℕ) = (n:ℤ)-a := by
  rw [← Nat.cast_sub lt.le]
  exact_mod_cast u.factor lt

lemma point_equation (u : Witness L U n a q) (v : Witness L U n b r)
    (an : a < n) (bn : b < n) : eqn false (pt n a b q r) = (b:ℤ)-a := by
  change (q:ℤ)^2 * ↑((n-a)/q^2:ℕ) - (r:ℤ)^2 * ↑((n-b)/r^2:ℕ) = _
  rw [int_factor u an,int_factor v bn]
  ring

end PairBound

-- TripleWitness.lean
/-! Three different shifted integers, each divisible by a prime square
in the same band. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

def Away (Q a b : ℕ) := ∀ q, q.Prime → Q < q → ¬a ≡ b [MOD q]

lemma Away.small (ne : a ≠ b) (al : a ≤ Q) (bl : b ≤ Q) : Away Q a b :=
  fun _ _ l e => ne (e.eq_of_lt_of_lt (al.trans_lt l) (bl.trans_lt l))

lemma Away.pair (h : Away Q a b) (u : Witness Q V n a q) (v : Witness Q V n b r) : q ≠ r := by
  rintro rfl
  exact h q u.prime u.large ((u.hit.trans v.hit.symm).of_dvd (dvd_pow_self q (by decide : 2 ≠ 0)))

structure Off (Q a b c : ℕ) : Prop where
  ab : a ≠ b
  sa : Away Q a b
  sb : Away Q b c
  sc : Away Q a c

lemma Off.small (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (al : a ≤ Q) (bl : b ≤ Q) (cl : c ≤ Q) : Off Q a b c :=
  ⟨ab,.small ab al bl,.small bc bl cl,.small ac al cl⟩

structure Hit (Q V a b c n q r t : ℕ) : Prop where
  first : Witness Q V n a q
  second : Witness Q V n b r
  third : Witness Q V n c t

def triple (Q V a b c n : ℕ) := ∃ q r t, Hit Q V a b c n q r t

lemma Hit.qr (w : Hit Q V a b c n q r t) (f : Off Q a b c) : q ≠ r :=
  f.sa.pair w.first w.second

lemma Hit.unique (w : Hit Q V a b c n q r t) (v : Hit Q V a b c n' q r t)
    (f : Off Q a b c) (low : X < Q^6) (hn : n ≤ X) (hn' : n' ≤ X) : n = n' := by
  have qt := f.sc.pair w.first w.third
  have rt := f.sb.pair w.second w.third
  have co := (((Nat.coprime_primes w.first.prime w.third.prime).mpr qt).pow 2 2).mul_left
    (((Nat.coprime_primes w.second.prime w.third.prime).mpr rt).pow 2 2)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨pair_mod w.first w.second v.first v.second (w.qr f),w.third.hit.symm.trans v.third.hit⟩
  have h : X < q^2*r^2*t^2 := by
    apply low.trans_le
    rw [show Q^6 = Q^2*Q^2*Q^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w.first.large.le _)
      (Nat.pow_le_pow_left w.second.large.le _)) (Nat.pow_le_pow_left w.third.large.le _)
  exact e.eq_of_lt_of_lt (hn.trans_lt h) (hn'.trans_lt h)

lemma Hit.unit (w : Hit Q V a b c n q r t) (f : Off Q a b c) :
    ¬(q:ℤ) ∣ (n:ℤ)-c := by
  intro d
  have s := (Nat.modEq_iff_dvd.mpr d : c ≡ n [MOD q])
  have e := w.first.hit.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
  exact f.sc q w.first.prime w.first.large (e.trans s.symm)

theorem cheap (f : Off Q a b c) (low : X < Q^6) (size : ∀ n ∈ S, n ≤ X)
    (hit : ∀ n ∈ S, triple Q V a b c n) : S.card ≤ V^3 := by
  unfold triple at hit
  choose! u v w o using hit
  let key (n) := (u n,v n,w n)
  have maps : Set.MapsTo key ↑S ↑(Icc 1 V ×ˢ Icc 1 V ×ˢ Icc 1 V) := by
    intro n hn
    obtain ⟨x,y,z⟩ := o n hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨x.prime.pos,x.small⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨y.prime.pos,y.small⟩,mem_Icc.mpr ⟨z.prime.pos,z.small⟩⟩⟩
  have inj : Set.InjOn key ↑S := by
    intro n hn m hm e
    have s := o n hn
    simp only [key,Prod.mk.injEq] at e
    rw [e.1,e.2.1,e.2.2] at s
    exact s.unique (o m hm) f low (size n hn) (size m hm)
  apply (card_le_card_of_injOn key maps inj).trans
  rw [card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

end PairBound.Triple

-- TripleBin.lean
/-! Fix the first two prime witnesses and partition the third.
One representative of the interval provides the common residue. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

structure Parameters (Q V X U W H R d : ℕ) : Prop where
  low : X < Q^6
  width : 0 < U
  lower : U ≤ Q
  high : X ≤ Q^2*W
  det : cost d U W < (Q^4)^d
  rp : 0 < R
  hp : 0 < H
  uh : U ≤ H
  wh : W ≤ H
  cp : cap (d+1) H R

lemma bin (f : Off Q a b c) (s : Parameters Q V X U W H R d)
    (size : ∀ n ∈ S, c < n ∧ n ≤ X) {w : ℕ → ℕ}
    (hit : ∀ n ∈ S, Hit Q V a b c n q r (w n))
    (same : ∀ n ∈ S, w n/U = l) : S.card ≤ bill (d+1) R := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let x (n) : ℤ := ↑(w n%U)
  let y (n) : ℤ := ↑((n-c)/(w n)^2:ℕ)
  let m : ℤ := ↑(U*l)
  have e (n) (hn : n ∈ S) : m+x n = w n := by
    unfold m x
    rw [← Int.natCast_add,← same n hn,add_comm,Nat.mod_add_div]
  have first := hit g hg
  let L := q^2*r^2
  have ge : Q^4 ≤ L := by
    rw [show Q^4 = Q^2*Q^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left first.first.large.le _)
      (Nat.pow_le_pow_left first.second.large.le _)
  have mod (n) (hn : n ∈ S) : (L:ℤ) ∣ (m+x n)^2*y n-(g-c:ℤ) := by
    have h := hit n hn
    rw [e n hn,show y n = ↑((n-c)/(w n)^2:ℕ) from rfl,int_factor h.third (size n hn).1,
      sub_sub_sub_cancel_right]
    exact Nat.modEq_iff_dvd.mp (pair_mod first.first first.second h.first h.second (first.qr f))
  apply inverse_square first.first.prime
    (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) (r^2)) (first.unit f)
    _ _ (s.lower.trans_lt first.first.large) _ mod (s.det.trans_le (Nat.pow_le_pow_left ge _))
    s.rp s.hp s.uh s.wh s.cp
  · intro n _
    simp only [x,Int.natAbs_natCast]
    exact ⟨by positivity,(Nat.mod_lt _ s.width).le⟩
  · intro n hn
    rw [show y n = ↑((n-c)/(w n)^2:ℕ) from rfl,Int.natAbs_natCast]
    exact ((hit n hn).third.cofactor (size n hn).1 (size n hn).2 s.high).2
  intro n hn n' hn' eq
  have wq : w n = w n' := by
    have a := e n hn
    rw [eq,e n' hn'] at a
    exact Int.ofNat_inj.mp a.symm
  have v := hit n hn
  rw [wq] at v
  exact v.unique (hit n' hn') f s.low (size n hn).2 (size n' hn').2

theorem three (f : Off Q a b c) (s : Parameters Q V X U W H R d)
    (size : ∀ n ∈ S, c < n ∧ n ≤ X) (hit : ∀ n ∈ S, triple Q V a b c n) :
    S.card ≤ bill (d+1) R * (V*(V*(V/U+1))) := by
  unfold triple at hit
  choose! p v w o using hit
  let key (n) := (p n,v n,w n/U)
  have maps (n) (hn : n ∈ S) : key n ∈ Icc 1 V ×ˢ Icc 1 V ×ˢ range (V/U+1) := by
    obtain ⟨x,y,z⟩ := o n hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨x.prime.pos,x.small⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨y.prime.pos,y.small⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right z.small))⟩⟩
  apply (card_le_mul_card_image_of_maps_to maps (bill (d+1) R) ?_).trans
  · rw [card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range]
  rintro ⟨q,r,l⟩ _
  apply bin (q:=q) (r:=r) (w:=w) (l:=l) f s (fun n hn => size n (mem_filter.mp hn).1)
  · intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    simp only [key,Prod.mk.injEq] at e
    rw [← e.1,← e.2.1]
    exact o n h
  exact fun _ h => congrArg (fun z => z.2.2) (mem_filter.mp h).2

end PairBound.Triple

-- TriplePowers.lean
/-! Resolve the narrow transition at Q close to the fifth root of X.
The optimal column count for this particular family is 26. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

def width (k i : ℕ) := 3*i-(423*k+1)

structure Ready (k R : ℕ) : Prop where
  kp : 1 ≤ k
  large : (26:ℕ).factorial ≤ R
  tau : cap 13 (R^(709*k)) R

lemma Ready.big (s : Ready k R) : 5760 ≤ R :=
  le_trans (by decide) s.large

lemma Ready.pos (s : Ready k R) : 0 < R := lt_of_lt_of_le (by decide) s.big

lemma triple_high (rp : 2 ≤ R) (kp : 1 ≤ k) (lo : 137*k ≤ i) :
    R^(709*k) < (R^i)^6 := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right rp (by omega)

lemma tuned (s : Ready k R) (lo : 423*k+1 ≤ 3*i) (hi : i ≤ 143*k) :
    Parameters (R^i) (R^(i+1)) (R^(709*k)) (R^width k i) (R^(709*k-2*i))
      (R^(709*k)) R 12 := by
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  refine ⟨triple_high (by omega) kp (by omega),by positivity,
    Nat.pow_le_pow_right rp (by unfold width;omega),?_,?_,rp,by positivity,
    Nat.pow_le_pow_right rp (by unfold width;omega),Nat.pow_le_pow_right rp (by omega),s.tau⟩
  · rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  change (26:ℕ).factorial*((R^width k i)^157 * (R^(709*k-2*i))^14) < _
  apply (Nat.mul_le_mul_right _ (show (26:ℕ).factorial ≤ R^1 by simpa using s.large)).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by unfold width;omega)

theorem low (s : Ready k R) (lo : 137*k ≤ i) (hi : i ≤ 143*k) (f : Off (R^i) a b c)
    (size : ∀ n ∈ S, c < n ∧ n ≤ R^(709*k)) (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+7) := by
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  by_cases enough : 423*k+1 ≤ 3*i
  · have t := tuned s enough hi
    have p : bill 13 R ≤ R^2 := by
      rw [bill,show (13+2)^2*(2*R) = 450*R by ring,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    have l : R^(i+1)/R^width k i ≤ R^(i+1-width k i) := by
      apply Nat.div_le_of_le_mul
      rw [← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    have e : R^(i+1)/R^width k i + 1 ≤ R^(i+1-width k i+1) := by
      rw [pow_succ' R (i+1-width k i)]
      have g := Nat.mul_le_mul_right (R^(i+1-width k i)) (show 2 ≤ R by omega)
      have z : 0 < R^(i+1-width k i) := by positivity
      omega
    apply (three f t size hit).trans
    apply (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by unfold width;omega)
  apply (cheap f (triple_high (by omega) kp lo) (fun n hn => (size n hn).2) hit).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Triple

-- TwinExtract.lean
/-! Extract bounded integral coefficients. A graph obtained by
eliminating the common factor may initially have arbitrary height.
A second kernel computation restores a uniform bound. -/
namespace PairBound.Twins
open Finset Matrix Binary ShortKernel

variable {ι : Type} {p : ι → Point} {S : Finset ι} {Y : ℕ}

lemma linear_singular {f : Form} (ok : proper f) (m : ∀ i ∈ S, maps (left f) (right f) (p i)) :
    singular S (row4 ∘ p) := by
  intro A hs
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let v : Fin 4 → ℤ := ![-f.b,-f.a,f.d,f.c]
  refine ⟨v,?_,?_⟩
  · intro e
    apply ok
    have a := congrFun e 1
    have b := congrFun e 0
    have c := congrFun e 3
    have d := congrFun e 2
    simp [v] at a b c d
    exact ⟨a,b,c,d⟩
  ext j
  obtain ⟨i,hi,e⟩ := hs j
  have r := m i hi
  simp only [maps,xy,left,right,Form.x,Form.y] at r
  simp [mulVec,dotProduct,e,row4,v,Fin.sum_univ_succ]
  linear_combination r

lemma pick_linear (hy : 1 ≤ Y) (small : ∀ i ∈ S, ∀ j, (row4 (p i) j).natAbs ≤ Y)
    (h : singular S (row4 ∘ p)) :
    ∃ f : Form, proper f ∧ f.det.natAbs ≤ 2*(24*Y^4)^2 ∧
      ∀ i ∈ S, maps (left f) (right f) (p i) := by
  obtain ⟨v,vn,bd,z⟩ := short hy small h
  simp only [Fintype.card_fin,show Nat.factorial 4 = 24 by decide] at bd
  refine ⟨⟨-v 1,-v 0,v 3,v 2⟩,?_,?_,?_⟩
  · rintro ⟨a,b,c,d⟩
    apply vn
    ext i
    fin_cases i <;> simp_all
  · unfold Form.det
    apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_neg,sq,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (bd _) (bd _)) (Nat.mul_le_mul (bd _) (bd _))
  intro i hi
  have e := z i hi
  simp only [maps,left,right,xy,Form.x,Form.y]
  simp [row4,Fin.sum_univ_succ] at e
  linear_combination e

lemma pick_quadratic (hy : 1 ≤ Y) (small : ∀ i ∈ S, ∀ j, (row6 (p i) j).natAbs ≤ Y)
    (h : singular S (row6 ∘ p)) :
    ∃ f g : Quad, valid f g ∧ (syl f g).det.natAbs ≤ 24*(720*Y^6)^4 ∧
      ∀ i ∈ S, qm f g (p i) := by
  obtain ⟨v,vn,bd,z⟩ := short hy small h
  simp only [Fintype.card_fin,show Nat.factorial 6 = 720 by decide] at bd
  let f : Quad := ⟨-v 2,-v 1,-v 0⟩
  let g : Quad := ⟨v 5,v 4,v 3⟩
  refine ⟨f,g,?_,?_,?_⟩
  · unfold valid
    by_contra! all
    obtain ⟨a,b,c⟩ := Quad.all_zero all.1
    obtain ⟨d,e,k⟩ := Quad.all_zero all.2
    apply vn
    simp [f,g] at a b c d e k
    ext i
    fin_cases i <;> simp [a,b,c,d,e,k]
  · have k (i j) : (syl f g i j).natAbs ≤ 720*Y^6 := by
      fin_cases i <;> fin_cases j <;> simp [syl,f,g,bd]
    simpa [Nat.factorial] using determinant (syl f g) _ k
  intro i hi
  have e := z i hi
  simp only [qm,maps,xy,Quad.eval,f,g]
  simp [row6,Fin.sum_univ_succ] at e
  linear_combination e

end PairBound.Twins

-- TwinLevels.lean
/-! Summation over all nonzero signed levels in one graph. The
pure-power input concerns only the specified level, not the whole box. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure Limits (R J Z : ℕ) : Prop where
  large : 32 ≤ R
  log : regions J ≤ R
  tau : tauCap Z R

structure Positions (p : ι → Point) (S : Finset ι) (J : ℕ) : Prop where
  vp : ∀ i ∈ S, 0 < (p i).v
  small : bounded (xy ∘ p) S J
  one : Set.InjOn (xy ∘ p) ↑S

def sparse_pure (p : ι → Point) (S : Finset ι) (n : ℕ) (F : Fn) : Prop :=
  ∀ K : ℤ, K ≠ 0 → Pure n F K → ∀ T ⊆ S,
    (∀ i ∈ T, F (xy (p i)) = K) → T.card ≤ 2

lemma Positions.sub (l : Positions p S J) (s : T ⊆ S) : Positions p T J :=
  ⟨fun i hi => l.vp i (s hi),fun i a j b => l.small i (s a) j (s b),
    fun _ a _ b => l.one (s a) (s b)⟩

lemma sparse_pure.sub (l : sparse_pure p S n F) (s : T ⊆ S) : sparse_pure p T n F :=
  fun K k h U hu => l K k h U (hu.trans s)

lemma small_level (b : Limits R J Z) (a : Positions p S J) (hf : Hom n F)
    (np : 0 < n) (d : n ≤ 4) (reg : sparse_pure p S n F) (kn : K ≠ 0)
    (ks : K.natAbs ≤ Z) (level : ∀ i ∈ S, F (xy (p i)) = K) :
    S.card ≤ R^10 := by
  have rp := b.large
  by_cases u : Pure n F K
  · exact (reg K kn u S (Subset.refl _) level).trans
      ((show 2 ≤ R by omega).trans (Nat.le_self_pow (by decide) _))
  have pos : 0 < R := by omega
  apply (thue_all hf np u kn a.vp a.small a.one level).trans
  have l : 1+n^2 ≤ R :=
    (Nat.add_le_add_left (Nat.pow_le_pow_left d 2) 1).trans (by omega)
  have t := b.tau _ (Int.natAbs_ne_zero.mpr kn) ks
  calc
    _ ≤ R*R^n*R^(n+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul l (Nat.pow_le_pow_left b.log _)) (Nat.pow_le_pow_left t _)
    _ = R^(n+1+(n+1)) := by rw [← pow_succ' R n,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)

theorem divisor_levels (b : Limits R J Z) (a : Positions p S J) (hf : Hom n F)
    (np : 0 < n) (d : n ≤ 4) (reg : sparse_pure p S n F) (nn : N ≠ 0)
    (ns : N.natAbs ≤ Z) (dv : ∀ i ∈ S, F (xy (p i)) ∣ N) :
    S.card ≤ R^12 := by
  have maps (i) (hi : i ∈ S) : F (xy (p i)) ∈ signed N.natAbs := onlist nn (dv i hi)
  apply (card_le_mul_card_image_of_maps_to maps (R^10) ?_).trans
  · have le : 2 ≤ R := le_trans (by decide) b.large
    have card := (signed_card _).trans (Nat.mul_le_mul le
      (b.tau _ (Int.natAbs_ne_zero.mpr nn) ns))
    exact (Nat.mul_le_mul_left _ card).trans_eq (by ring)
  intro k hk
  let U := S.filter fun i => F (xy (p i)) = k
  have sub : U ⊆ S := filter_subset ..
  rcases U.eq_empty_or_nonempty with e|⟨i,hi⟩
  · change U.card ≤ _
    simp [e]
  have kd : k ∣ N := by rw [← (mem_filter.mp hi).2]; exact dv _ (sub hi)
  exact small_level b (a.sub sub) hf np d (reg.sub sub) (ne_zero_of_dvd_ne_zero nn kd)
    ((Int.natAbs_le_of_dvd_ne_zero kd nn).trans ns) (fun _ q => (mem_filter.mp q).2)

end PairBound.Twins

-- TwinFixed.lean
/-! Indefinite quadratic forms cover both the large cofactor range
and all constant projective graphs. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

def conic (s r : ℤ) (z : Vec) := z.1^2*s - z.2^2*r

lemma hom_conic (s r : ℤ) : Hom 2 (conic s r) :=
  hom_derived (constant r) (constant s)

lemma conic_regular {s r : ℤ} (a : 0 < s) (b : 0 < r) :
    sparse_pure p S 2 (conic s r) := by
  rintro K _ ⟨v,t,_,tn,e⟩
  have x := e (1,0)
  have y := e (0,1)
  simp [conic,wedge] at x y
  have tp := sq_pos_of_ne_zero tn
  rcases le_total K 0 with k|k
  · have f := mul_nonpos_of_nonpos_of_nonneg k (sq_nonneg v.2)
    exact False.elim (by nlinarith [mul_pos tp a])
  have f := mul_nonneg k (sq_nonneg v.1)
  exact False.elim (by nlinarith [mul_pos tp b])

theorem fixed_ratio (b : Limits R J Z) (pos : Positions p S J)
    {s r : ℤ} (sp : 0 < s) (rp : 0 < r) (hn : h ≠ 0)
    (size : (h*s).natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, (p i).r*s = (p i).s*r) :
    S.card ≤ R^12 := by
  apply divisor_levels b pos (hom_conic s r) (by decide) (by decide)
    (conic_regular sp rp) (mul_ne_zero hn sp.ne') size
  exact fun i hi => ⟨(p i).s,(values (A:=fun _ => r) (B:=fun _ => s) (p:=p i)
    (same i hi) (eq i hi)).1.symm⟩

theorem fixed_cofactors (b : Limits R J Z) (pos : Positions p S J)
    {s r : ℤ} (sp : 0 < s) (rp : 0 < r) (hn : h ≠ 0) (size : h.natAbs ≤ Z)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, (p i).s = s ∧ (p i).r = r) : S.card ≤ R^10 := by
  apply small_level b pos (hom_conic s r) (by decide) (by decide)
    (conic_regular sp rp) hn size
  intro i hi
  rw [← (same i hi).1,← (same i hi).2]
  exact eq i hi

lemma flat_ratio {f : Form} {x y : Point} (d : f.det = 0)
    (a : maps (left f) (right f) x) (b : maps (left f) (right f) y)
    (l : right f (xy x) ≠ 0) (r : right f (xy y) ≠ 0) :
    x.r*y.s = x.s*y.r := by
  have e : left f (xy x)*right f (xy y) - right f (xy x)*left f (xy y) = 0 := by
    simp only [left,right,Form.x,Form.y,xy]
    unfold Form.det at d
    linear_combination (x.u*y.v-y.u*x.v)*d
  apply mul_right_cancel₀ (mul_ne_zero l r)
  unfold maps at a b
  linear_combination y.s*right f (xy y)*a - x.s*right f (xy x)*b + x.s*y.s*e

end PairBound.Twins

-- TwinDirections.lean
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
  obtain ⟨a,b⟩ := Binary.reduced d xp
  obtain ⟨c,l⟩ := Binary.reduced rfl yp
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

-- TwinRegular.lean
/-! Uniform regular-bin estimates with the two algebraic degeneracies
kept separate. The only remaining input concerns pure levels. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure BudgetAt (R J Z Y M : ℕ) : Prop extends Limits R J Z where
  yp : 1 ≤ Y
  max_shift : M ≤ Z
  direct : M^2*(2*(24*Y^4)^2) ≤ Z
  quartic : M^3*(24*(720*Y^6)^4) ≤ Z

abbrev Budget (R J Z Y : ℕ) := BudgetAt R J Z Y R

structure Data (p : ι → Point) (S : Finset ι) (R J Z Y : ℕ) (h : ℤ) : Prop
    extends Positions p S J where
  hn : h ≠ 0
  hr : h.natAbs ≤ R
  eq : ∀ i ∈ S, eqn false (p i) = h
  sp : ∀ i ∈ S, 0 < (p i).s
  rp : ∀ i ∈ S, 0 < (p i).r
  sz : ∀ i ∈ S, (h*(p i).s).natAbs ≤ Z
  small4 : ∀ i ∈ S, ∀ j, (row4 (p i) j).natAbs ≤ Y
  small6 : ∀ i ∈ S, ∀ j, (row6 (p i) j).natAbs ≤ Y

lemma Data.sub (a : Data p S R J Z Y h) (t : T ⊆ S) : Data p T R J Z Y h :=
  ⟨a.toPositions.sub t,a.hn,a.hr,fun i hi => a.eq i (t hi),
    fun i hi => a.sp i (t hi),fun i hi => a.rp i (t hi),fun i hi => a.sz i (t hi),
    fun i hi => a.small4 i (t hi),fun i hi => a.small6 i (t hi)⟩

def regular3 (p : ι → Point) (S : Finset ι) :=
  ∀ f : Form, ∀ T ⊆ S, (∀ i ∈ T, maps (left f) (right f) (p i)) →
    sparse_pure p T 3 (derived (left f) (right f))

def regular4 (p : ι → Point) (S : Finset ι) :=
  ∀ f g : Quad, ∀ T ⊆ S, (∀ i ∈ T, qm f g (p i)) →
    sparse_pure p T 4 (graph f g)

lemma plus {U V : ℕ} (rp : 32 ≤ R) (x : U ≤ 2*R) (y : V ≤ R^n) (np : 1 ≤ n) :
    U+V ≤ R^(n+1) := by
  have le : R ≤ R^n := Nat.le_self_pow (by omega : n ≠ 0) _
  apply le_trans (b:=3*R^n) (by omega)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem linear_count (b : BudgetAt R J Z Y M) (a : Data p S M J Z Y h) (reg : regular3 p S)
    (s : ShortKernel.singular S (row4 ∘ p)) : S.card ≤ R^13 := by
  obtain ⟨f,ok,size,m⟩ := pick_linear b.yp a.small4 s
  by_cases zero : f.det = 0
  · let P := fun i => right f (xy (p i)) = 0
    let T := S.filter P
    let U := S.filter fun i => ¬P i
    have ts : T ⊆ S := filter_subset ..
    have us : U ⊆ S := filter_subset ..
    have d := a.sub ts
    have lo : T.card ≤ 1*R :=
      joint d.toPositions a.hn (b.tau _ (Int.natAbs_ne_zero.mpr a.hn)
        (a.hr.trans b.max_shift)) d.eq d.sp (hom_left f) (hom_right f) (any_proper ok)
        (fun i hi => m i (ts hi)) (fun _ h => (mem_filter.mp h).2)
    have up : U.card ≤ R^12 := by
      rcases U.eq_empty_or_nonempty with e|⟨j,hj⟩
      · simp [e]
      have u := a.sub us
      exact fixed_ratio b.toLimits u.toPositions (u.sp j hj) (u.rp j hj) a.hn (u.sz j hj)
        u.eq (fun i hi => flat_ratio zero (m i (us hi)) (m j (us hj))
          (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact plus b.large (lo.trans (by omega)) up (by decide)
  have cap : (h^2*f.det).natAbs ≤ Z := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left a.hr 2) size).trans b.direct
  have u := divisor_levels b.toLimits a.toPositions (hom_derived (hom_left f) (hom_right f))
    (by decide) (by decide) (reg f S (Subset.refl S) m)
    (mul_ne_zero (pow_ne_zero _ a.hn) zero) cap (fun i hi => reduce4 (m i hi) (a.eq i hi))
  exact u.trans (Nat.pow_le_pow_right (by have := b.large; omega) (by decide))

theorem quadratic_count (b : BudgetAt R J Z Y M) (a : Data p S M J Z Y h)
    (reg : regular3 p S) (reg' : regular4 p S)
    (s : ShortKernel.singular S (row6 ∘ p)) : S.card ≤ R^14 := by
  obtain ⟨f,g,ok,size,m⟩ := pick_quadratic b.yp a.small6 s
  by_cases zero : (syl f g).det = 0
  · let P := fun i => g.eval (xy (p i)) = 0
    let T := S.filter P
    let U := S.filter fun i => ¬P i
    have ts : T ⊆ S := filter_subset ..
    have us : U ⊆ S := filter_subset ..
    have d := a.sub ts
    have lo : T.card ≤ 2*R :=
      joint d.toPositions a.hn (b.tau _ (Int.natAbs_ne_zero.mpr a.hn)
        (a.hr.trans b.max_shift)) d.eq d.sp f.hom g.hom ok
        (fun i hi => m i (ts hi)) (fun _ h => (mem_filter.mp h).2)
    obtain ⟨w,wn,lin⟩ := reduce_graph zero
    have up : U.card ≤ R^13 := linear_count b (a.sub us)
      (fun f V hv => reg f V (hv.trans us))
      (linear_singular wn (fun i hi => lin _ (m i (us hi)) (mem_filter.mp hi).2))
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact plus b.large lo up (by decide)
  have cap : (h^3*(syl f g).det).natAbs ≤ Z := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left a.hr 3) size).trans b.quartic
  have u := divisor_levels b.toLimits a.toPositions (hom_derived f.hom g.hom)
    (by decide) (by decide) (reg' f g S (Subset.refl S) m)
    (mul_ne_zero (pow_ne_zero _ a.hn) zero) cap (fun i hi => fixed_divisor (m i hi) (a.eq i hi))
  exact u.trans (Nat.pow_le_pow_right (by have := b.large; omega) (by decide))

end PairBound.Twins

-- TwinWeight.lean
/-! Cost of summing over the absolute product of a primitive direction.
Cauchy and the elementary divisor identity avoid real integration. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

lemma divisor_sum (H Z : ℕ) :
    ∑ m ∈ Icc 1 Z, H/m ≤ ∑ i ∈ Icc 1 H, i.divisors.card := by
  let S := (Icc 1 Z).sigma (fun m => Icc 1 (H/m))
  let T := (Icc 1 H).sigma Nat.divisors
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2*z.1,z.1⟩
  have maps : Set.MapsTo f ↑S ↑T := by
    intro x hx
    obtain ⟨h,g⟩ := mem_sigma.mp hx
    have a : 0 < x.1 := (mem_Icc.mp h).1
    have b : 0 < x.2 := (mem_Icc.mp g).1
    have c := Nat.mul_pos b a
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨c,(Nat.le_div_iff_mul_le a).mp (mem_Icc.mp g).2⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left ..,c.ne'⟩⟩
  have one : Set.InjOn f ↑S := by
    rintro ⟨m,u⟩ hm ⟨n,v⟩ _ e
    have a : 0 < m := (mem_Icc.mp (mem_sigma.mp hm).1).1
    have w : u*m = v*n := congrArg Sigma.fst e
    have l : m = n := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) e
    rw [← l] at w
    have t := Nat.eq_of_mul_eq_mul_right a w
    exact by rw [l,t]
  have d := card_le_card_of_injOn _ maps one
  simpa only [S,T,card_sigma,Nat.card_Icc,Nat.add_sub_cancel] using d

lemma divisor_weight (cap : tauCap H R) (Z : ℕ) :
    (∑ m ∈ Icc 1 Z, Nat.sqrt (H/m))^2 ≤ Z*(H*R) := by
  have d : ∑ m ∈ Icc 1 Z, Nat.sqrt (H/m)^2 ≤ H*R := by
    apply le_trans _ ((divisor_sum H Z).trans ?_)
    · exact sum_le_sum (fun i _ => by rw [sq];exact Nat.sqrt_le _)
    apply le_trans (b:=∑ _ ∈ Icc 1 H, R)
    · apply sum_le_sum
      intro i hi
      exact cap i (Nat.ne_of_gt (mem_Icc.mp hi).1) (mem_Icc.mp hi).2
    rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have e := sum_mul_sq_le_sq_mul_sq (Icc 1 Z) (fun _ => 1) (fun m => Nat.sqrt (H/m))
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at e
  exact e.trans (Nat.mul_le_mul_left _ d)

end PairBound.Twins

-- TwinPure.lean
/-! Extracting a primitive direction and a signed, nonzero intercept
from a pure-power level. This step does not require primitive points. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

def constantLine (F : Fn) (n : ℕ) (K : ℤ) (v : Vec) (t : ℤ) :=
  ∀ z, t^n * F z = K * wedge v z^n

lemma normalize_line {x v : Vec} {w : ℤ} (np : 0 < n) (kn : K ≠ 0)
    (level : F x = K) (vn : v ≠ 0) (wn : w ≠ 0)
    (e : constantLine F n K v w) :
    let u := divideBy (content v) v
    IsCoprime u.1 u.2 ∧ wedge u x ≠ 0 ∧ constantLine F n K u (wedge u x) := by
  let d := content v
  let u := divideBy d v
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => vn (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  have cp : IsCoprime u.1 u.2 := by
    simp only [u,d,Int.isCoprime_iff_nat_coprime,divideBy,content,
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left ..),
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right ..),Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd dp
  have m (z) : wedge v z = d * wedge u z := by
    calc
      _ = wedge (mulBy d u) z := by rw [show mulBy d u = v from inflate rfl]
      _ = _ := by simp only [wedge,mulBy]; ring
  have c : w^n = (↑d*wedge u x)^n := by
    have j := e x
    rw [level,m x,mul_comm (w^n)] at j
    exact mul_left_cancel₀ kn j
  have tn : wedge u x ≠ 0 := by
    intro t
    rw [t,mul_zero,zero_pow np.ne'] at c
    exact pow_ne_zero n wn c
  refine ⟨cp,tn,fun z => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n (by positivity : (d:ℤ) ≠ 0))
  have k := e z
  rw [c,m z,mul_pow,mul_pow] at k
  change (d:ℤ)^n * (wedge u x^n*F z) = (d:ℤ)^n * (K*wedge u z^n)
  linear_combination k

lemma line_direction {v : Vec} {t : ℤ}
    (p : ι → Point) (e : constantLine F n K v t) (kn : K ≠ 0) (np : 0 < n)
    (level : ∀ i ∈ S, F (xy (p i)) = K)
    (many : 2 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ wedge v (xy (p i)) = wedge v (xy (p j)) := by
  let g (i) := wedge v (xy (p i))
  have maps (i) (hi : i ∈ S) : g i ∈ ({t,-t} : Finset ℤ) := by
    have k := e (xy (p i))
    rw [level i hi,mul_comm (t^n)] at k
    have eq := congrArg Int.natAbs (mul_left_cancel₀ kn k)
    rw [Int.natAbs_pow,Int.natAbs_pow] at eq
    have a := (Nat.pow_left_injective np.ne') eq
    change t.natAbs = (g i).natAbs at a
    simp only [mem_insert,mem_singleton]
    omega
  exact exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt (le_trans (card_insert_le ..) (by simp)) many) (fun i h => maps i h)

end PairBound.Twins

-- TwinCubic.lean
/-! Identities and the arithmetic restriction on a cubic pure level.
The two large coordinates need not be prime. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {f : Form} {t a b : ℤ} {x : Point}

lemma cubic_coeff (e : constantLine (derived (left f) (right f)) 3 K (a,b) t) :
    t^3*f.c = K*b^3 ∧ t^3*f.d = -3*K*b^2*a ∧
    t^3*f.a = -3*K*b*a^2 ∧ t^3*f.b = K*a^3 := by
  have j := e (1,0)
  have k := e (0,1)
  have l := e (1,1)
  have m := e (1,-1)
  simp [derived,left,right,Form.x,Form.y,wedge] at j k l m
  refine ⟨by linear_combination j,?_,?_,by linear_combination -k⟩
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination l - m - 2*k
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination 2*j - l - m

lemma cubic_eval (kn : K ≠ 0)
    (e : constantLine (derived (left f) (right f)) 3 K (a,b) t)
    (m : maps (left f) (right f) x) (eq : eqn false x = h)
    (lev : derived (left f) (right f) (xy x) = K) (line : b*x.u-a*x.v = t) :
    t^3*x.s = h*b^2*(3*t-2*b*x.u) ∧
    t^3*x.r = h*a^2*(a*x.v-3*b*x.u) := by
  obtain ⟨c,d,r,s⟩ := cubic_coeff e
  obtain ⟨y,z⟩ := values m eq
  rw [lev] at y z
  simp only [xy,right,left,Form.x,Form.y] at y z
  constructor <;> apply mul_left_cancel₀ kn
  · linear_combination t^3*y + h*x.u*c + h*x.v*d + 3*h*K*b^2*line
  linear_combination t^3*z + h*x.u*r + h*x.v*s

theorem cubic_intercept (cop : IsCoprime a b)
    (eq : eqn false x = h) (line : b*x.u-a*x.v = t)
    (y : t^3*x.s = h*b^2*(3*t-2*b*x.u))
    (z : t^3*x.r = h*a^2*(a*x.v-3*b*x.u)) :
    t ∣ 2*h^2*a*b := by
  have l : t ∣ b^2*(2*h*b*x.u) := by
    refine ⟨3*h*b^2-t^2*x.s,?_⟩
    linear_combination y
  have r : t ∣ a^2*(2*h*b*x.u) := by
    refine ⟨-h*a^2-t^2*x.r,?_⟩
    linear_combination z - h*a^2*line
  have u : t ∣ 2*h*b*x.u := by
    obtain ⟨i,j,k⟩ : IsCoprime (a^2) (b^2) := cop.pow_left.pow_right
    rw [← one_mul (2*h*b*x.u),← k,add_mul,mul_assoc i,mul_assoc j]
    exact dvd_add (dvd_mul_of_dvd_right r _) (dvd_mul_of_dvd_right l _)
  have v : t ∣ 2*h*a*x.v := by
    rw [show 2*h*a*x.v = 2*h*b*x.u - (2*h)*t by rw [← line];ring]
    exact dvd_sub u (dvd_mul_left ..)
  change x.u^2*x.s - x.v^2*x.r = h at eq
  rw [show 2*h^2*a*b = (2*h*b*x.u)*(a*x.u*x.s) - (2*h*a*x.v)*(b*x.v*x.r) by
    rw [← eq];ring]
  exact dvd_sub (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_left v _)

end PairBound.Twins

-- TwinQuartic.lean
/-! A pure quartic leaves an undetermined middle coefficient.
Taking two points on the same line eliminates it exactly. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {f g : Quad} {t a b : ℤ} {x y : Point}

lemma quartic_coeff (e : constantLine (graph f g) 4 K (a,b) t) :
    t^4*g.a = K*b^4 ∧ t^4*g.b = -4*K*b^3*a ∧
    t^4*f.b = 4*K*b*a^3 ∧ t^4*f.c = -K*a^4 := by
  have j := e (1,0)
  have k := e (0,1)
  have l := e (1,1)
  have m := e (1,-1)
  have r := e (2,1)
  have s := e (2,-1)
  simp [graph,derived,Quad.eval,wedge] at j k l m r s
  refine ⟨by linear_combination j,?_,?_,by linear_combination -k⟩
  · apply mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0)
    linear_combination r - s - 2*l + 2*m
  apply mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0)
  linear_combination r - s - 8*l + 8*m

def pairDiff (w x r v : ℤ) := w*v^2-x*r^2
def divided (t a r v : ℤ) := (v-r)*(t*(r+v)-2*a*r*v)

lemma eliminate {C u v r s a b t : ℤ} (tn : t ≠ 0) (kn : K ≠ 0)
    (l : K*t^4*u = h*K*b^2*t*(t-2*a*r)+C*r^2)
    (m : K*t^4*v = h*K*b^2*t*(t-2*a*s)+C*s^2) :
    t^3*pairDiff u v r s = h*b^2*divided t a r s := by
  apply mul_left_cancel₀ (mul_ne_zero kn tn)
  unfold pairDiff divided
  linear_combination s^2*l-r^2*m

lemma quartic_point (e : constantLine (graph f g) 4 K (a,b) t)
    (m : qm f g x) (eq : eqn false x = h)
    (lev : graph f g (xy x) = K) (line : b*x.u-a*x.v = t) :
    K*t^4*x.s = h*K*b^2*t*(t-2*a*x.v) +
      h*(t^4*g.c-3*K*a^2*b^2)*x.v^2 ∧
    K*(-t)^4*x.r = (-h)*K*a^2*(-t)*(-t-2*b*x.u) +
      h*(t^4*f.a+3*K*a^2*b^2)*x.u^2 := by
  obtain ⟨d,j,l,c⟩ := quartic_coeff e
  obtain ⟨r,s⟩ := values m eq
  unfold graph at lev
  rw [lev] at r s
  simp only [xy,Quad.eval] at r s
  constructor
  · linear_combination t^4*r + h*x.u^2*d + h*x.u*x.v*j +
      h*K*b^2*(b*x.u-3*a*x.v+t)*line
  linear_combination t^4*s + h*x.u*x.v*l + h*x.v^2*c +
    h*K*a^2*(-t-3*b*x.u+a*x.v)*line

theorem quartic_pair (tn : t ≠ 0) (kn : K ≠ 0)
    (e : constantLine (graph f g) 4 K (a,b) t)
    (m : qm f g x) (m' : qm f g y) (eq : eqn false x = h) (eq' : eqn false y = h)
    (l : graph f g (xy x) = K) (l' : graph f g (xy y) = K)
    (line : b*x.u-a*x.v = t) (line' : b*y.u-a*y.v = t) :
    t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v ∧
    (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u := by
  obtain ⟨u,v⟩ := quartic_point e m eq l line
  obtain ⟨u',v'⟩ := quartic_point e m' eq' l' line'
  exact ⟨eliminate tn kn u u',eliminate (neg_ne_zero.mpr tn) kn v v'⟩

end PairBound.Twins

-- TwinLine.lean
/-! Geometry and divisibility of a line through two distinct points. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure Range (D E R X : ℕ) (p : Point) : Prop where
  up : 0 < p.u
  vp : 0 < p.v
  sp : 0 < p.s
  rp : 0 < p.r
  du : D ≤ p.u.natAbs
  ev : E ≤ p.v.natAbs
  ud : p.u.natAbs ≤ R*D
  ve : p.v.natAbs ≤ R*E
  ds : D^2*p.s.natAbs ≤ X
  er : E^2*p.r.natAbs ≤ X

variable {x y : Point} {a b t : ℤ} {W : ℕ}

def cross (x y : Point) := x.u*y.v-y.u*x.v

lemma parallel (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) : ∃ k : ℤ, k ≠ 0 ∧ a*k = y.u-x.u ∧ b*k = y.v-x.v ∧
      k*t = cross x y := by
  obtain ⟨c,d,e⟩ := cop
  let k := c*(y.u-x.u)+d*(y.v-x.v)
  have u : a*k = y.u-x.u := by
    unfold k
    linear_combination (y.u-x.u)*e+d*l-d*m
  have v : b*k = y.v-x.v := by
    unfold k
    linear_combination (y.v-x.v)*e-c*l+c*m
  refine ⟨k,?_,u,v,?_⟩
  · intro z
    simp only [z,mul_zero] at u v
    exact ne (Prod.ext (sub_eq_zero.mp u.symm).symm (sub_eq_zero.mp v.symm).symm)
  unfold cross
  linear_combination -k*l + x.u*v - x.v*u

structure Link (D E R X W : ℕ) (x y : Point) (a b t : ℤ) : Prop where
  rx : Range D E R X x
  ry : Range D E R X y
  cop : IsCoprime a b
  l : b*x.u-a*x.v = t
  m : b*y.u-a*y.v = t
  tn : t ≠ 0
  tw : t.natAbs ≤ W
  td : 4*W ≤ D
  te : 4*W ≤ E
  an : a ≠ 0
  bn : b ≠ 0
  au : a.natAbs ≤ (y.u-x.u).natAbs
  bv : b.natAbs ≤ (y.v-x.v).natAbs

lemma linked (rx : Range D E R X x) (ry : Range D E R X y)
    (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) (tn : t ≠ 0)
    (ww : (cross x y).natAbs ≤ W) (td : 4*W ≤ D) (te : 4*W ≤ E) :
    Link D E R X W x y a b t := by
  obtain ⟨k,kn,u,v,h⟩ := parallel cop l m ne
  have tw : t.natAbs ≤ W := by
    rw [← h,Int.natAbs_mul] at ww
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr kn)).trans ww
  have z := Int.natAbs_pos.mpr tn
  refine ⟨rx,ry,cop,l,m,tn,tw,td,te,?_,?_,?_,?_⟩
  · intro eq
    rw [eq,zero_mul,sub_zero] at l
    have u := (Int.natAbs_le_of_dvd_ne_zero (show x.u ∣ t by rw [← l];exact dvd_mul_left ..) tn)
    have := rx.du
    omega
  · intro eq
    rw [eq,zero_mul,zero_sub] at l
    have u := Int.natAbs_le_of_dvd_ne_zero (show x.v ∣ t by
      rw [← l]; exact dvd_neg.mpr (dvd_mul_left ..)) tn
    have := rx.ev
    omega
  · rw [← u,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
  rw [← v,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)

lemma Link.directions (z : Link D E R X W x y a b t) :
    a.natAbs ≤ R*D ∧ b.natAbs ≤ R*E := by
  obtain ⟨xu,xv,_,_,_,_,ux,vx,_⟩ := z.rx
  obtain ⟨yu,yv,_,_,_,_,uy,vy,_⟩ := z.ry
  exact ⟨z.au.trans (by omega),z.bv.trans (by omega)⟩

end PairBound.Twins

-- TwinCubicSize.lean
/-! A product bound and a short divisor list for cubic intercepts. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {x y : Point} {a b t u s : ℤ} {W : ℕ}

lemma cubic_size (hn : h ≠ 0) (bn : b ≠ 0) (td : 4*W ≤ D)
    (tw : t.natAbs ≤ W) (du : D ≤ u.natAbs) (ds : D^2*s.natAbs ≤ X)
    (e : t^3*s = h*b^2*(3*t-2*b*u)) :
    b.natAbs^3 * D^3 ≤ W^3*X := by
  have bb := Int.natAbs_pos.mpr bn
  have low := Nat.mul_le_mul_left b.natAbs du
  have up := Nat.le_mul_of_pos_left D bb
  have lt : b.natAbs*D ≤ (3*t-2*b*u).natAbs := by
    have r := Int.natAbs_sub_le (3*t) (3*t-2*b*u)
    rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
      show (2:ℤ).natAbs = 2 by decide,show (3:ℤ).natAbs = 3 by decide,
      mul_assoc] at r
    omega
  have z := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow] at z
  have a := Nat.le_mul_of_pos_left (b.natAbs^2) (Int.natAbs_pos.mpr hn)
  calc
    _ = D^2*(b.natAbs^2*(b.natAbs*D)) := by ring
    _ ≤ D^2*(h.natAbs*b.natAbs^2*(3*t-2*b*u).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul a lt)
    _ = t.natAbs^3*(D^2*s.natAbs) := by rw [← z]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left tw _) ds

lemma Link.cubic_product (q : Link D E R X W x y a b t) (hn : h ≠ 0)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) (m : t^3*x.r = h*a^2*(a*x.v-3*b*x.u))
    (cost : W^6*X^2 ≤ Z^3*(D*E)^3) : (a*b).natAbs ≤ Z := by
  have wp := (Int.natAbs_pos.mpr q.tn).trans_le q.tw
  have dp := q.td
  have ep := q.te
  have z : (-t)^3*x.r = (-h)*a^2*(3*(-t)-2*a*x.v) := by
    linear_combination -m + 3*h*a^2*q.l
  have l1 := cubic_size hn q.bn dp q.tw q.rx.du q.rx.ds l
  have l2 := cubic_size (neg_ne_zero.mpr hn) q.an ep
    (by rw [Int.natAbs_neg];exact q.tw) q.rx.ev q.rx.er z
  have k : (a*b).natAbs^3*(D*E)^3 ≤ Z^3*(D*E)^3 := by
    apply le_trans _ cost
    rw [Int.natAbs_mul]
    convert Nat.mul_le_mul l1 l2 using 1 <;> ring
  have ge := Nat.le_of_mul_le_mul_right k (Nat.pow_pos (Nat.mul_pos
    (by omega : 0 < D) (by omega : 0 < E)))
  exact le_of_not_gt fun gt => ge.not_gt (Nat.pow_lt_pow_left gt (by decide))

end PairBound.Twins

-- TwinQuarticSize.lean
/-! A bound uniform over the free middle coefficient. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {x y : Point} {a b t r v s u : ℤ} {W : ℕ}

lemma divided_large (an : a ≠ 0) (rt : 4*W ≤ r.natAbs) (vt : 4*W ≤ v.natAbs)
    (tw : t.natAbs ≤ W) (bv : b.natAbs ≤ (v-r).natAbs) :
    b.natAbs*(a.natAbs*r.natAbs*v.natAbs) ≤ (divided t a r v).natAbs := by
  rw [divided,Int.natAbs_mul]
  apply Nat.mul_le_mul bv
  have u := Int.natAbs_sub_le (t*(r+v)) (t*(r+v)-2*a*r*v)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    show (2:ℤ).natAbs = 2 by decide,mul_assoc 2,mul_assoc 2] at u
  have z := Nat.mul_le_mul tw (Int.natAbs_add_le r v)
  rw [mul_add] at z
  have a1 := Nat.mul_le_mul_right r.natAbs vt
  have a2 := Nat.mul_le_mul_right v.natAbs rt
  rw [mul_assoc,mul_comm v.natAbs r.natAbs] at a1
  rw [mul_assoc] at a2
  have lo := Nat.le_mul_of_pos_left (r.natAbs*v.natAbs) (Int.natAbs_pos.mpr an)
  rw [mul_assoc] at u ⊢
  omega

lemma quartic_size (hn : h ≠ 0) (an : a ≠ 0) (ep : 0 < E)
    (ve : v.natAbs ≤ R*E) (re : r.natAbs ≤ R*E)
    (er : E ≤ r.natAbs) (ev : E ≤ v.natAbs) (te : 4*W ≤ E)
    (tw : t.natAbs ≤ W) (ds : D^2*s.natAbs ≤ X) (du : D^2*u.natAbs ≤ X)
    (bv : b.natAbs ≤ (v-r).natAbs)
    (eq : t^3*pairDiff s u r v = h*b^2*divided t a r v) :
    a.natAbs*b.natAbs^3*D^2 ≤ 2*R^2*W^3*X := by
  have d := divided_large an (te.trans er) (te.trans ev) tw bv
  have p : D^2*(pairDiff s u r v).natAbs ≤ X*(R*E)^2 + X*(R*E)^2 := by
    apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow,mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul ds (Nat.pow_le_pow_left ve 2))
      (Nat.mul_le_mul du (Nat.pow_le_pow_left re 2))
  have c := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at c
  have hh := Nat.le_mul_of_pos_left (b.natAbs^2) (Int.natAbs_pos.mpr hn)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < E^2)
  calc
    _ ≤ a.natAbs*b.natAbs^3*D^2*(r.natAbs*v.natAbs) := by
      rw [sq E];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul er ev)
    _ = D^2*(b.natAbs^2*(b.natAbs*(a.natAbs*r.natAbs*v.natAbs))) := by ring
    _ ≤ D^2*(h.natAbs*b.natAbs^2*(divided t a r v).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hh d)
    _ = t.natAbs^3*(D^2*(pairDiff s u r v).natAbs) := by rw [← c];ring
    _ ≤ W^3*(X*(R*E)^2 + X*(R*E)^2) := Nat.mul_le_mul (Nat.pow_le_pow_left tw 3) p
    _ = _ := by ring

lemma Link.quartic_product (q : Link D E R X W x y a b t) (hn : h ≠ 0)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v)
    (m : (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u)
    (cost : (2*R^2*W^3*X)^2 ≤ Z^4*(D*E)^2) : (a*b).natAbs ≤ Z := by
  have wp := (Int.natAbs_pos.mpr q.tn).trans_le q.tw
  have dp : 0 < D := by have := q.td;omega
  have ep : 0 < E := by have := q.te;omega
  have i := quartic_size hn q.an ep q.ry.ve q.rx.ve q.rx.ev q.ry.ev q.te q.tw
    q.rx.ds q.ry.ds q.bv l
  have j := quartic_size (neg_ne_zero.mpr hn) q.bn dp q.ry.ud q.rx.ud q.rx.du q.ry.du
    q.td (by rw [Int.natAbs_neg];exact q.tw) q.rx.er q.ry.er q.au m
  have z : (a*b).natAbs^4*(D*E)^2 ≤ Z^4*(D*E)^2 := by
    apply le_trans _ cost
    rw [Int.natAbs_mul]
    convert Nat.mul_le_mul i j using 1 <;> ring
  have ge := Nat.le_of_mul_le_mul_right z (by positivity)
  exact le_of_not_gt fun gt => ge.not_gt (Nat.pow_lt_pow_left gt (by decide))

end PairBound.Twins

-- ModIdentity.lean
/-! A cubic taking a nonzero constant value at four distinct projective
points on a line must be a scalar multiple of the cube of that line's
homogeneous part. We keep the resulting equations integral. -/
namespace PairBound.Modular
open Finset Polynomial
open scoped Classical
noncomputable section

def project (g : Cubic) : Polynomial ℚ :=
  C (g.a:ℚ)*X^3 + C (g.b:ℚ)*X^2 + C (g.c:ℚ)*X + C (g.d:ℚ)

lemma project_zero {g : Cubic} (h : project g = 0) :
    g.a = 0 ∧ g.b = 0 ∧ g.c = 0 ∧ g.d = 0 := by
  have z (i : ℕ) := congrArg (fun P : Polynomial ℚ => P.coeff i) h
  refine ⟨?_,?_,?_,?_⟩
  · have e := z 3
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 2
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 1
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e
  · have e := z 0
    simp only [project,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e
    simpa using e

variable {ι : Type} {p : ι → Point} {S : Finset ι} {g : Cubic}

theorem homogeneous (inj : simple p S) (many : 3 < S.card)
    (vp : ∀ i ∈ S, 0 < (p i).v)
    (z : ∀ i ∈ S, g.eval (p i).u (p i).v = 0) :
    g.a = 0 ∧ g.b = 0 ∧ g.c = 0 ∧ g.d = 0 := by
  apply project_zero
  by_contra ne
  let slope (i : ι) : ℚ := (p i).u / ((p i).v:ℚ)
  have v (i : ι) (hi : i ∈ S) : (0:ℚ) < (p i).v := by exact_mod_cast vp i hi
  have one : Set.InjOn slope ↑S := by
    intro i hi j hj e
    have a := (div_eq_div_iff (v i hi).ne' (v j hj).ne').mp e
    exact inj i hi j hj (by exact_mod_cast a)
  have sub : (S.image slope).val ⊆ (project g).roots := by
    intro w hw
    rw [Finset.mem_val,mem_image] at hw
    obtain ⟨i,hi,rfl⟩ := hw
    apply (mem_roots ne).mpr
    have vi := v i hi
    have eq := z i hi
    unfold Cubic.eval at eq
    change (project g).eval (slope i) = 0
    simp only [project,eval_add,eval_mul,eval_C,eval_pow,eval_X,slope]
    field_simp
    have ec : (g.a:ℚ)*(p i).u^3 + g.b*(p i).u^2*(p i).v +
      g.c*(p i).u*(p i).v^2 + g.d*(p i).v^3 = 0 := by exact_mod_cast eq
    linear_combination ec
  have d : (project g).natDegree ≤ 3 := by unfold project; compute_degree!
  have e := (card_le_degree_of_subset_roots sub).trans d
  rw [card_image_of_injOn one] at e
  exact many.not_ge e

variable {f : Form} {a b t K h : ℤ}

theorem on_line (inj : simple p S) (many : 3 < S.card)
    (vp : ∀ i ∈ S, 0 < (p i).v) (kn : K ≠ 0)
    (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (same : ∀ i ∈ S, b*(p i).u - a*(p i).v = t)
    (mm : ∀ i ∈ S, f.maps (p i))
    (eq : ∀ i ∈ S, eqn false (p i) = h) (i : ι) (hi : i ∈ S) :
    t^3*(p i).s = h*b^2*(3*t-2*b*(p i).u) ∧
    t^3*(p i).r = h*a^2*(a*(p i).v-3*b*(p i).u) := by
  let g : Cubic := ⟨t^3*f.c - K*b^3,t^3*f.d + 3*K*b^2*a,
     -t^3*f.a - 3*K*b*a^2,-t^3*f.b + K*a^3⟩
  have z (j : ι) (hj : j ∈ S) : g.eval (p j).u (p j).v = 0 := by
    have e := level j hj
    simp only [Form.cubic,Bool.false_eq_true,ite_false,Cubic.eval] at e
    simp only [g,Cubic.eval,← same j hj]
    linear_combination ((b*(p j).u - a*(p j).v)^3)*e
  obtain ⟨A,B,C,D⟩ := homogeneous inj many vp z
  simp only [g] at A B C D
  have s := same i hi
  have m := mm i hi
  have l := level i hi
  rw [direct] at l
  have e := eq i hi
  change (p i).u^2*(p i).s - (p i).v^2*(p i).r = h at e
  unfold Form.maps at m
  have y : K*(p i).s = h*f.y (p i).u (p i).v := by
    rw [← e,← l]
    linear_combination (p i).v^2*m
  have x : K*(p i).r = h*f.x (p i).u (p i).v := by
    rw [← e,← l]
    linear_combination (p i).u^2*m
  unfold Form.y at y
  unfold Form.x at x
  constructor <;> apply mul_left_cancel₀ kn
  · linear_combination t^3*y + h*(p i).u*A + h*(p i).v*B + 3*h*K*b^2*s
  · linear_combination t^3*x - h*(p i).u*C - h*(p i).v*D

end
end PairBound.Modular

-- ModDirection.lean
/-! Recover a primitive, short integral direction on a long line. -/
namespace PairBound.Modular
open Finset
open scoped Classical

def area (x y z : Point) : ℤ :=
  (y.u-x.u)*(z.v-x.v) - (z.u-x.u)*(y.v-x.v)

lemma close {L : ℕ} {u v : ℤ} (lp : 0 < L) (up : 0 ≤ u) (vp : 0 ≤ v)
    (same : u.natAbs/L = v.natAbs/L) : (u-v).natAbs < L := by
  have h := Nat.lt_div_mul_add (a:=u.natAbs) lp
  have i := Nat.lt_div_mul_add (a:=v.natAbs) lp
  have j := Nat.div_mul_le_self u.natAbs L
  rw [same] at h j
  have k := Nat.div_mul_le_self v.natAbs L
  omega

lemma primitive {u v : ℤ} (ne : ¬(u = 0 ∧ v = 0)) :
    ∃ a b d : ℤ, d ≠ 0 ∧ IsCoprime a b ∧ a*d = u ∧ b*d = v ∧
      a.natAbs ≤ u.natAbs ∧ b.natAbs ≤ v.natAbs := by
  have pos : 0 < u.gcd v := Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp ne)
  have l := Int.gcd_dvd_left u v
  have r := Int.gcd_dvd_right u v
  refine ⟨u/↑(u.gcd v),v/↑(u.gcd v),↑(u.gcd v),by positivity,?_,
    Int.ediv_mul_cancel l,Int.ediv_mul_cancel r,?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_ediv_of_dvd l,
      Int.natAbs_ediv_of_dvd r,Int.natAbs_natCast,Int.gcd_eq_natAbs]
    exact Nat.coprime_div_gcd_div_gcd pos
  · rw [Int.natAbs_ediv_of_dvd l]; exact Nat.div_le_self ..
  · rw [Int.natAbs_ediv_of_dvd r]; exact Nat.div_le_self ..

variable {ι : Type} {p : ι → Point} {S : Finset ι} {R L : ℕ}

theorem short_line (inj : simple p S) (lots : (R+1)^2 < S.card) (lp : 0 < L)
    (box : ∀ i ∈ S, 0 ≤ (p i).u ∧ 0 ≤ (p i).v ∧
      (p i).u ≤ ↑(R*L) ∧ (p i).v ≤ ↑(R*L))
    (col : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, area (p i) (p j) (p k) = 0) :
    ∃ a b t : ℤ, IsCoprime a b ∧ a.natAbs < L ∧ b.natAbs < L ∧ t ≠ 0 ∧
      ∀ i ∈ S, b*(p i).u-a*(p i).v = t := by
  let u (i : ι) := (p i).u
  let v (i : ι) := (p i).v
  let cell (i : ι) := ((u i).natAbs/L,(v i).natAbs/L)
  let B := range (R+1) ×ˢ range (R+1)
  have small : B.card < S.card := by simpa [B,sq] using lots
  have maps : Set.MapsTo cell ↑S ↑B := by
    intro i hi
    obtain ⟨a,b,c,d⟩ := box i hi
    have bound {x : ℤ} (hx : 0 ≤ x) (ex : x ≤ ↑(R*L:ℕ)) :
        x.natAbs/L < R+1 := by
      rw [Nat.div_lt_iff_lt_mul lp,add_mul,one_mul]
      omega
    exact mem_product.mpr ⟨mem_range.mpr (bound a c),mem_range.mpr (bound b d)⟩
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  have unc : u i*v j ≠ u j*v i := fun e => ne (inj i hi j hj e)
  have diff : ¬(u j-u i = 0 ∧ v j-v i = 0) := by
    rintro ⟨a,b⟩
    exact unc (by rw [sub_eq_zero.mp a,sub_eq_zero.mp b])
  obtain ⟨a,b,d,dn,ab,au,bv,da,db⟩ := primitive diff
  have l := box i hi
  have r := box j hj
  refine ⟨a,b,b*u i-a*v i,ab,
    da.trans_lt (close lp r.1 l.1 (congrArg Prod.fst eq.symm)),
    db.trans_lt (close lp r.2.1 l.2.1 (congrArg Prod.snd eq.symm)),?_,?_⟩
  · intro e
    apply unc
    linear_combination d*e - u i*bv + v i*au
  · intro k hk
    apply mul_right_cancel₀ dn
    change (b*u k-a*v k)*d = _
    have z : (u j-u i)*(v k-v i)-(u k-u i)*(v j-v i) = 0 := col i hi j hj k hk
    linear_combination (u k-u i)*bv - (v k-v i)*au - z

end PairBound.Modular

-- TwinCost.lean
/-! Summing over exceptional lines globally. The main loss from directions
is the square root of the product bound. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

lemma spread {C : ℕ} (f : ι → ℤ) (n0 : 0 < n) (cap : n ≤ C)
    (pos : ∀ i ∈ S, 0 < f i) (hi : ∀ i ∈ S, (f i).natAbs ≤ C)
    (step : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → n ≤ (f j-f i).natAbs) :
    S.card*n ≤ 2*C := by
  let g := fun i => (f i).natAbs/n
  have maps : Set.MapsTo g ↑S ↑(range (C/n+1)) :=
    fun i a => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hi i a)))
  have inj : Set.InjOn g ↑S := by
    intro i a j b e
    by_contra ne
    exact (step i a j b ne).not_gt
      (Modular.close n0 (pos j b).le (pos i a).le e.symm)
  have c := card_le_card_of_injOn g maps inj
  rw [card_range] at c
  apply (Nat.mul_le_mul_right n c).trans
  rw [add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self C n) cap

variable {a b t : ℤ}

structure Direction (D E R : ℕ) (a b : ℤ) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  cop : IsCoprime a b
  da : a.natAbs ≤ R*D
  eb : b.natAbs ≤ R*E

lemma line_cost (inj : Set.InjOn (xy ∘ p) ↑S) (ar : ∀ i ∈ S, Range D E R X (p i))
    (z : Direction D E R a b) (l : ∀ i ∈ S, b*(p i).u-a*(p i).v = t) :
    S.card ≤ Nat.sqrt (4*R^2*D*E/(a*b).natAbs) := by
  have step (i) (u : i ∈ S) (j) (v : j ∈ S) (ne : i ≠ j) :=
    parallel z.cop (l i u) (l j v) (fun e => ne (inj u v e))
  have r := spread (fun i => (p i).u) (Int.natAbs_pos.mpr z.an) z.da
    (fun i hi => (ar i hi).up) (fun i hi => (ar i hi).ud)
    (by
      intro i hi j hj ne
      obtain ⟨k,kn,uk,_⟩ := step i hi j hj ne
      rw [← uk,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn))
  have s := spread (fun i => (p i).v) (Int.natAbs_pos.mpr z.bn) z.eb
    (fun i hi => (ar i hi).vp) (fun i hi => (ar i hi).ve)
    (by
      intro i hi j hj ne
      obtain ⟨k,kn,_,vk,_⟩ := step i hi j hj ne
      rw [← vk,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn))
  rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr (mul_ne_zero z.an z.bn)),
    Int.natAbs_mul]
  calc
    _ = S.card*a.natAbs*(S.card*b.natAbs) := by ring
    _ ≤ _ := (Nat.mul_le_mul r s).trans_eq (by ring)

def Bad (x : Point) (D E R Z : ℕ) (tt : ℕ → Finset ℤ) :=
  ∃ a b t : ℤ, Direction D E R a b ∧ (a*b).natAbs ≤ Z ∧ t ∈ tt (a*b).natAbs ∧
    b*x.u-a*x.v = t

end PairBound.Twins

-- TwinSum.lean
/-! Count the exceptional set once for the entire rectangle. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

theorem bad_sum {L : ℕ} {tt : ℕ → Finset ℤ} (inj : Set.InjOn (xy ∘ p) ↑S)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (bad : ∀ i ∈ S, Bad (p i) D E R Z tt)
    (c : tauCap Z R) (c' : tauCap (4*R^2*D*E) R)
    (size : ∀ m ∈ Icc 1 Z, (tt m).card ≤ L) :
    S.card^2 ≤ Z*(4*R^2*D*E*R)*((2*R)^2*L)^2 := by
  unfold Bad at bad
  choose! a b t info using bad
  let m (i) := (a i*b i).natAbs
  have nz (i) (hi : i ∈ S) := mul_ne_zero (info i hi).1.an (info i hi).1.bn
  have maps : Set.MapsTo m ↑S ↑(Icc 1 Z) :=
    fun i hi => mem_Icc.mpr ⟨Int.natAbs_pos.mpr (nz i hi),(info i hi).2.1⟩
  let W := 4*R^2*D*E
  let C := (2*R)^2*L
  have main : S.card ≤ (∑ d ∈ Icc 1 Z, Nat.sqrt (W/d))*C := by
    rw [card_eq_sum_card_fiberwise maps,sum_mul]
    apply sum_le_sum
    intro d hd
    let U := S.filter (fun i => m i = d)
    let key (i) := (a i,b i,t i)
    let box := signed d ×ˢ signed d ×ˢ tt d
    have mk (i) (hi : i ∈ U) : key i ∈ box := by
      obtain ⟨hs,he⟩ := mem_filter.mp hi
      unfold box
      rw [← he]
      exact mem_product.mpr ⟨onlist (nz i hs) (dvd_mul_right ..),mem_product.mpr
        ⟨onlist (nz i hs) (dvd_mul_left ..),(info i hs).2.2.1⟩⟩
    apply (card_le_mul_card_image_of_maps_to mk (Nat.sqrt (W/d)) ?_).trans
    · have z := mem_Icc.mp hd
      have e := (signed_card d).trans (Nat.mul_le_mul_left 2 (c d (by omega) z.2))
      unfold box C
      rw [card_product,card_product,← mul_assoc (signed d).card,sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul e e) (size d hd))
    rintro ⟨x,y,z⟩ _
    let T := U.filter (fun i => key i = (x,y,z))
    have sub : T ⊆ S := (filter_subset ..).trans (filter_subset ..)
    have eq (i) (hi : i ∈ T) : a i = x ∧ b i = y ∧ t i = z := by
      simpa only [key,Prod.mk.injEq] using (mem_filter.mp hi).2
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · simp [empty]
    have dir := (info i (sub hi)).1
    have e : (a i*b i).natAbs = d := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [(eq i hi).1,(eq i hi).2.1] at dir e
    rw [← e]
    apply line_cost (p:=p) (fun _ hu _ hv => inj (sub hu) (sub hv))
      (fun j h => ar j (sub h)) dir (t:=z)
    intro j hj
    rw [← (eq j hj).1,← (eq j hj).2.1,← (eq j hj).2.2]
    exact (info j (sub hj)).2.2.2
  apply (Nat.pow_le_pow_left main 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (divisor_weight c' Z)

end PairBound.Twins

-- TwinPrune.lean
/-! Remove pure levels which contain three or more points. A single
exceptional set covers all possible choices of the auxiliary graph. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {W : ℕ}

structure Close (p : ι → Point) (S : Finset ι) (D E R X W : ℕ) : Prop where
  inj : Set.InjOn (xy ∘ p) ↑S
  ar : ∀ i ∈ S, Range D E R X (p i)
  near : ∀ i ∈ S, ∀ j ∈ S, (cross (p i) (p j)).natAbs ≤ W
  td : 4*W ≤ D
  te : 4*W ≤ E

lemma pure_link (r : Close p S D E R X W) (sub : T ⊆ S) (np : 0 < n)
    (kn : K ≠ 0) (pure : Pure n F K) (lev : ∀ i ∈ T, F (xy (p i)) = K)
    (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ a b t : ℤ,
      Link D E R X W (p i) (p j) a b t ∧ constantLine F n K (a,b) t := by
  obtain ⟨v,w,vn,wn,e⟩ := pure
  obtain ⟨i,hi,j,hj,ne,same⟩ := line_direction p (v:=v) (t:=w) e kn np lev many
  let d := content v
  let u := divideBy d v
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => vn (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨cp,tn,eq⟩ := normalize_line np kn (lev i hi) vn wn e
  have m (z) : wedge v z = d * wedge u z := by
    calc
      _ = wedge (mulBy d u) z := by rw [show mulBy d u = v from inflate rfl]
      _ = _ := by simp only [wedge,mulBy]; ring
  rw [m,m] at same
  have same' := mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) same.symm
  have e1 := sub hi
  have e2 := sub hj
  exact ⟨i,hi,j,hj,u.1,u.2,_,linked (r.ar i e1) (r.ar j e2) cp rfl same'
    (fun e => ne (r.inj e1 e2 e)) tn (r.near i e1 j e2) r.td r.te,eq⟩

lemma Link.dir {x y : Point} {a b t : ℤ} (q : Link D E R X W x y a b t) :
    Direction D E R a b :=
  ⟨q.an,q.bn,q.cop,q.directions.1,q.directions.2⟩

noncomputable def intercept3 (h : ℤ) (m : ℕ) := signed (2*h.natAbs^2*m)
def intercept4 (W : ℕ) (_m : ℕ) := Icc (-(W:ℤ)) W

theorem prune3 (r : Close p S D E R X W) (hn : h ≠ 0)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : W^6*X^2 ≤ Z^3*(D*E)^3)
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept3 h)) : regular3 p S := by
  intro f U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,_,_,a,b,t,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 3) kn pure lev many
  have eqi := eq i (us (tu hi))
  obtain ⟨l,j⟩ := cubic_eval kn e (m i (tu hi)) eqi (lev i hi) q.l
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.cubic_product hn l j cost,?_,q.l⟩
  have k := onlist (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0)
    (pow_ne_zero 2 hn)) q.an) q.bn) (cubic_intercept q.cop eqi q.l l j)
  rw [mul_assoc (2*h^2) a b,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at k
  exact k

theorem prune4 (r : Close p S D E R X W) (hn : h ≠ 0)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : (2*R^2*W^3*X)^2 ≤ Z^4*(D*E)^2)
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept4 W)) : regular4 p S := by
  intro f g U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,j,hj,a,b,t,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 4) kn pure lev many
  obtain ⟨l,u⟩ := quartic_pair q.tn kn e (m i (tu hi)) (m j (tu hj))
    (eq i (us (tu hi))) (eq j (us (tu hj))) (lev i hi) (lev j hj) q.l q.m
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.quartic_product hn l u cost,mem_Icc.mpr ?_,q.l⟩
  have := q.tw
  omega

end PairBound.Twins

-- TwinDivide.lean
/-! Integer slope bins. All changes of scale are exact. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

def index (x : Point) := x.u.natAbs / x.v.natAbs
def cell (D E M : ℕ) (x : Point) := index (rescale D E M x)

variable {x y : Point} {c : ℤ} {W : ℕ}

lemma del_bound (up : 0 ≤ x.u) (vp : 0 < x.v) :
    (delta (index x) x).natAbs ≤ x.v.natAbs := by
  have a := Nat.div_mul_le_self x.u.natAbs x.v.natAbs
  have b := Nat.lt_div_mul_add (a:=x.u.natAbs) (Int.natAbs_pos.mpr vp.ne')
  have e : delta (index x) x =
      (x.u.natAbs : ℤ) - ↑(x.u.natAbs / x.v.natAbs*x.v.natAbs) := by
    simp only [delta,index,Nat.cast_mul,Int.natAbs_of_nonneg up,Int.natAbs_of_nonneg vp.le]
  rw [e]
  omega

lemma narrow (r : Range D E R X x) (rp : 0 < R) (hp : 0 < D*E) (lo : M ≤ X)
    (hi : X ≤ M^2) (eq : eqn false x = h) (hr : h.natAbs ≤ R) :
    Narrow R X (D*E) M (cell D E M x) (rescale D E M x) := by
  let w := rescale D E M x
  have low : D*E ≤ w.v.natAbs := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ r.ev
  have high : w.v.natAbs ≤ R*(D*E) := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left D r.ve).trans_eq (by ring)
  have dp := Nat.pos_of_mul_pos_right hp
  have up := r.up
  have vp := r.vp
  refine ⟨rp,hp,lo,hi,low,high,?_,del_bound ?_ ?_,?_,?_⟩
  · simpa only [rescale,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using r.ds
  · simp only [rescale]; positivity
  · simp only [rescale]; positivity
  · rw [Int.natAbs_natCast]
    change w.u.natAbs / w.v.natAbs ≤ _
    apply le_of_mul_le_mul_right _ (hp.trans_le low)
    apply (Nat.div_mul_le_self ..).trans
    apply le_trans _ (Nat.mul_le_mul_left (M*R) low)
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ r.ud).trans_eq (by ring)
  have e : err (rescale D E M x) = -h * (↑(M*(D*E)):ℤ)^2 := by
    rw [← eq]
    simp only [eqn,Bool.false_eq_true,ite_false,rescale,err,Nat.cast_mul]
    ring
  rw [e,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ hr

lemma close_cross (a : Narrow R X (D*E) M c (rescale D E M x))
    (b : Narrow R X (D*E) M c (rescale D E M y))
    (size : 2*R^2*(D*E) ≤ M*W) (mp : 0 < M) :
    (cross x y).natAbs ≤ W := by
  let u := rescale D E M x
  let v := rescale D E M y
  have e : (↑(M*(D*E)):ℤ)*cross x y = delta c u*v.v-delta c v*u.v := by
    simp only [u,v,delta,rescale,Nat.cast_mul,cross]
    ring
  have d := a.hp
  apply le_of_mul_le_mul_left _ (Nat.mul_pos mp d)
  rw [← Int.natAbs_natCast (M*(D*E)),← Int.natAbs_mul,e,Int.natAbs_natCast]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul a.delta_bound b.vq)
    (Nat.mul_le_mul b.delta_bound a.vq)).trans
  calc
    _ = 2*R^2*(D*E)*(D*E) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ size).trans_eq (by ring)

end PairBound.Twins

-- TwinBins.lean
/-! Determinant bounds after removal of the exceptional lines. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {W U V : ℕ}

structure Partition (R D E X M W U : ℕ) : Prop where
  hp : 0 < D*E
  mp : 0 < M
  low : M ≤ X
  high : X ≤ M^2
  size : 2*R^2*(D*E) ≤ M*W
  td : 4*W ≤ D
  te : 4*W ≤ E
  cubic : W^6*X^2 ≤ U^3*(D*E)^3

def short4 (R D E X M : ℕ) := 192*R^7*X^3 < (D*E)^2*M^3
def short6 (R X M : ℕ) := 5760*R^12*X^4 < M^7

def clean3 (x : Point) (D E R U : ℕ) (h : ℤ) := ¬Bad x D E R U (intercept3 h)
def clean4 (x : Point) (D E R V W : ℕ) := ¬Bad x D E R V (intercept4 W)

theorem binned (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Partition R D E X M W U)
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : short4 R D E X M ∨
      (short6 R X M ∧ (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ ∀ i ∈ S, clean4 (p i) D E R V W)) :
    S.card ≤ R^14*(M*R+1) := by
  let key (i) := cell D E M (p i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have n (i) (hi : i ∈ S) := narrow (ar i hi) rp l.hp l.low l.high (a.eq i hi) a.hr
  have m (i) (hi : i ∈ S) : key i ∈ range (M*R+1) := by
    apply mem_range.mpr
    have z := (n i hi).l
    rw [Int.natAbs_natCast] at z
    exact Nat.lt_succ_of_le z
  apply (card_le_mul_card_image_of_maps_to m (R^14) ?_).trans
  · rw [card_range]
  intro c _
  let T := S.filter (fun i => key i = c)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have nr (i) (hi : i ∈ T) : Narrow R X (D*E) M c (rescale D E M (p i)) := by
    rw [← show key i = c from (mem_filter.mp hi).2]
    exact n i (sub hi)
  have close : Close p T D E R X W :=
    ⟨d.one,fun i hi => ar i (sub hi),fun i hi j hj =>
      close_cross (nr i hi) (nr j hj) l.size l.mp,l.td,l.te⟩
  have reg := prune3 close a.hn d.eq l.cubic (fun i hi => good i (sub hi))
  rcases mode with u|⟨u,cost,g⟩
  · exact (linear_count b d reg (singular4 nr u)).trans (Nat.pow_le_pow_right rp (by decide))
  exact quadratic_count b d reg (prune4 close a.hn d.eq cost (fun i hi => g i (sub hi)))
    (singular6 nr u)

end PairBound.Twins

-- TwinMiddle.lean
/-! Complete two-dimensional bound, given numerical inequalities only.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {W U V L : ℕ}

def price (R D E U C : ℕ) := U*(4*R^2*D*E*R)*((2*R)^2*C)^2

structure Costs (R Z D E X M W U V L : ℕ) : Prop extends Partition R D E X M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*R^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  bins : R^14*(M*R+1) ≤ L
  mode : short4 R D E X M ∨ (short6 R X M ∧
    (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ price R D E V (2*W+1) ≤ L^2)

lemma bad_cost {C : ℕ} {tt : ℕ → Finset ℤ} (b : Limits R J Z)
    (inj : Set.InjOn (xy ∘ p) ↑S) (ar : ∀ i ∈ S, Range D E R X (p i))
    (ca : 4*R^2*D*E ≤ Z) (cu : U ≤ Z)
    (size : ∀ m ∈ Icc 1 U, (tt m).card ≤ C) (pr : price R D E U C ≤ L^2) :
    (S.filter (fun i => Bad (p i) D E R U tt)).card ≤ L := by
  let T := S.filter (fun i => Bad (p i) D E R U tt)
  have sub : T ⊆ S := filter_subset ..
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_trans _ pr
  exact bad_sum (p:=p) (S:=T) (tt:=tt) (fun _ u _ v => inj (sub u) (sub v))
    (fun i hi => ar i (sub hi)) (fun _ h => (mem_filter.mp h).2)
    (fun m nz le => b.tau m nz (le.trans cu)) (fun m nz le => b.tau m nz (le.trans ca)) size

theorem middle (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Costs R Z D E X M W U V L) :
    S.card ≤ 3*L := by
  let P (i) := Bad (p i) D E R U (intercept3 h)
  have bad3 : (S.filter P).card ≤ L := by
    have uz : U ≤ Z :=
      (Nat.le_mul_of_pos_left _ (by have := b.large; positivity : 0 < 2*R^2)).trans c.cap3
    apply bad_cost (tt:=intercept3 h) b.toLimits a.one ar c.cap uz _ c.sum3
    intro m hm
    have pm : 0 < m := (mem_Icc.mp hm).1
    have hh : 0 < h.natAbs := Int.natAbs_pos.mpr a.hn
    exact (signed_card _).trans (Nat.mul_le_mul_left _ (b.tau _ (by positivity)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left a.hr _))
        (mem_Icc.mp hm).2).trans c.cap3)))
  let T := S.filter (fun i => ¬P i)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have good (i) (hi : i ∈ T) : clean3 (p i) D E R U h := (mem_filter.mp hi).2
  suffices w : T.card ≤ 2*L by
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact (Nat.add_le_add bad3 w).trans_eq (by omega)
  rcases c.mode with z|⟨z,u,pr⟩
  · have e := binned (V:=V) b d (fun i hi => ar i (sub hi)) c.toPartition good (.inl z)
    exact (e.trans c.bins).trans (by omega)
  let Q (i) := Bad (p i) D E R V (intercept4 W)
  have bad4 : (T.filter Q).card ≤ L := by
    apply bad_cost (tt:=intercept4 W) b.toLimits d.one (fun i hi => ar i (sub hi))
      c.cap c.cap4 _ pr
    intro m _
    rw [intercept4,Int.card_Icc];omega
  let A := T.filter (fun i => ¬Q i)
  have asub : A ⊆ T := filter_subset ..
  have ok : A.card ≤ L :=
    (binned b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toPartition
      (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Twins

-- TwinPowers.lean
/-! Power bookkeeping for the middle rectangles. Here R grows slowly,
X = R^(42k), M = R^(24k+6), and D E = R^(i+m). -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma pay {C c z : ℕ} (rp : 32 ≤ R) (small : C ≤ R^c)
    (enough : u+i+m+13+2*c ≤ z*2) :
    price R (R^i) (R^m) (R^u) C ≤ (R^z)^2 := by
  have pos : 0 < R := by omega
  have b : 4*R^2*R^i*R^m*R ≤ R^(4+i+m) := by
    calc
      _ = 4*R^3*(R^i*R^m) := by ring
      _ ≤ R^1*R^3*(R^i*R^m) := by gcongr; simp; omega
      _ = _ := by simp only [← pow_add];congr 1;omega
  have d : (2*R)^2*C ≤ R^4*R^c := by
    rw [show (2*R)^2 = 4*R^2 by ring,show R^4 = R^2*R^2 by ring]
    have t : 4 ≤ R^2 := le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) R)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ t) small
  unfold price
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.pow_le_pow_left d 2)).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) :
    Partition R (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k)) := by
  have pos : 0 < R := by omega
  have bound {e n : ℕ} (le : e+1 ≤ n) : 4*R^e ≤ R^n := by
    apply (Nat.mul_le_mul_right _ (by simp; omega : 4 ≤ R^1)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  refine ⟨by positivity,by positivity,Nat.pow_le_pow_right pos (by omega),?_,?_,
    bound (by omega),bound (by omega),?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma det4_sizes (rp : 5760 ≤ R) (lo : 27*k ≤ i+m) :
    short4 R (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) := by
  unfold short4
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 192 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma det6_sizes (rp : 5760 ≤ R) :
    short6 R (R^(42*k)) (R^(24*k+6)) := by
  unfold short6
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using rp : 5760 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma quartic_sizes (rp : 32 ≤ R) (lo : 24*k ≤ i+m) :
    (2*R^2*(R^(i+m-24*k))^3*R^(42*k))^2 ≤ (R^(i+m-15*k+2))^4*(R^i*R^m)^2 := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1)))) 2).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end PairBound.Twins

-- TwinCosts.lean
/-! The 4/7 exponent in the critical range. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma costs (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) :
    Costs R (R^(4200*k)) (R^i) (R^m) (R^(42*k)) (R^(24*k+6)) (R^(i+m-24*k))
      (R^(i+m-20*k)) (R^(i+m-15*k+2)) (R^(24*k+22)) := by
  have pos : 0 < R := by omega
  have r : 32 ≤ R := by omega
  refine ⟨split_sizes r kp a b lo,?_,?_,Nat.pow_le_pow_right pos (by omega),?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp;omega : 4 ≤ R^1)))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · have e : R^(24*k+6)*R + 1 ≤ R^(24*k+8) := by
      rw [← pow_succ,show 24*k+8 = 24*k+6+1+1 by omega,pow_succ' R (24*k+6+1)]
      have d : 0 < R^(24*k+6+1) := by positivity
      have t := Nat.mul_le_mul_right (R^(24*k+6+1)) (show 2 ≤ R by omega)
      omega
    apply (Nat.mul_le_mul_left (R^14) e).trans
    rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  by_cases big : 27*k ≤ i+m
  · exact Or.inl (det4_sizes rp big)
  refine Or.inr ⟨det6_sizes rp,quartic_sizes r lo,?_⟩
  have e : 2*R^(i+m-24*k)+1 ≤ R^(i+m-24*k+1) := by
    rw [pow_succ']
    have d : 0 < R^(i+m-24*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-24*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

theorem critical (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) (bu : Budget R J (R^(4200*k)) Y)
    (data : Data p S R J (R^(4200*k)) Y h)
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  apply (middle bu data ar (costs rp kp a b lo hi)).trans
  rw [show 24*k+23 = 24*k+22+1 by omega,pow_succ' R (24*k+22)]
  exact Nat.mul_le_mul_right _ (by omega)

end PairBound.Twins

-- TwinSetup.lean
/-! Fix the slack parameter k and pass to a large power R of two. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
open Filter

def bits (k j : ℕ) := 100*k*j
structure Setup (k j R : ℕ) : Prop where
  kp : 1 ≤ k
  power : R = 2^j
  large : 5760 ≤ R
  log : regions (bits k j) ≤ R
  tau : tauCap (R^(4200*k)) R

lemma prepare (kp : 1 ≤ k) : ∀ᶠ j : ℕ in atTop, Setup k j (2^j) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (divisor_cap (4200*k))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (12800*k+4)] with j l b
  have a : j < 2^j := Nat.lt_two_pow_self
  refine ⟨kp,rfl,by omega,?_,hL _ (by omega)⟩
  apply le_trans _ (square_pow j (by omega))
  unfold regions bits
  nlinarith [Nat.mul_le_mul_right j b]

lemma Setup.limit (s : Setup k j R) : Limits R (bits k j) (R^(4200*k)) :=
  ⟨le_trans (by decide) s.large,s.log,s.tau⟩

lemma Setup.pos (s : Setup k j R) : 0 < R := lt_of_lt_of_le (by decide) s.large

lemma Setup.budget (s : Setup k j R) : Budget R (bits k j) (R^(4200*k)) ((R^(42*k))^3) := by
  have rp := s.pos
  have large := s.large
  have kp := s.kp
  have t : 24 ≤ R^1 := by simp;omega
  refine ⟨s.limit,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.le_self_pow (by omega) R,?_,?_⟩
  · apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp;omega : 2 ≤ R^1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ t) 2))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul t
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by simp;omega : 720 ≤ R^1)) 4))).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma Setup.wedge (s : Setup k j R) : 2*(R^(42*k))^2 < 2^bits k j := by
  have l := s.large
  have kp := s.kp
  rw [bits,Nat.mul_comm (100*k),pow_mul 2 j,← s.power]
  apply (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1)).trans_lt
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma Setup.index_bound (s : Setup k j R) : 21*k+1 ≤ R := by
  have g := s.log
  have jp : 0 < j := Nat.pos_of_ne_zero (fun a => by
    have p := s.power
    have l := s.large
    rw [a,pow_zero] at p;omega)
  have e := Nat.le_mul_of_pos_right (100*k) jp
  unfold regions bits at g
  omega

end PairBound.Twins

-- TwinVolume.lean
/-! Positive solutions in the full box, including all common factors. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w : ℕ}

structure Volume (X : ℕ) (x : Point) : Prop where
  up : 0 < x.u
  vp : 0 < x.v
  sp : 0 < x.s
  rp : 0 < x.r
  left : x.u.natAbs^2*x.s.natAbs ≤ X
  right : x.v.natAbs^2*x.r.natAbs ≤ X

variable {x y : Point}

lemma parts {a b : ℤ} (ap : 0 < a) (bp : 0 < b) (ab : a.natAbs^2*b.natAbs ≤ X) :
    a.natAbs^2 ≤ X ∧ a.natAbs ≤ X ∧ b.natAbs ≤ X := by
  have u := Int.natAbs_pos.mpr ap.ne'
  have v := Int.natAbs_pos.mpr bp.ne'
  have e := (Nat.le_mul_of_pos_right _ v).trans ab
  exact ⟨e,(Nat.le_self_pow (by decide : 2 ≠ 0) a.natAbs).trans e,
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < a.natAbs^2)).trans ab⟩

lemma Volume.u (v : Volume X x) : x.u.natAbs^2 ≤ X ∧ x.u.natAbs ≤ X ∧
    x.s.natAbs ≤ X := parts v.up v.sp v.left
lemma Volume.v (v : Volume X x) : x.v.natAbs^2 ≤ X ∧ x.v.natAbs ≤ X ∧
    x.r.natAbs ≤ X := parts v.vp v.rp v.right

lemma Volume.diff (a : Volume X x) (b : Volume X y) :
    (wedge (xy x) (xy y)).natAbs ≤ 2*X^2 := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul a.v.2.1 b.u.2.1) (Nat.mul_le_mul a.u.2.1 b.v.2.1)

lemma Volume.rows (a : Volume X x) :
    (∀ i, (row4 x i).natAbs ≤ X^3) ∧ (∀ i, (row6 x i).natAbs ≤ X^3) := by
  have u := a.u.2.1
  have v := a.v.2.1
  have s := a.u.2.2
  have r := a.v.2.2
  have e : X^2 ≤ X^3 := Nat.pow_le_pow_right
    ((Int.natAbs_pos.mpr a.up.ne').trans_le u) (by decide)
  constructor
  · intro i
    apply le_trans _ e
    fin_cases i <;> simp [row4,Int.natAbs_mul,sq] <;> gcongr
  intro i
  rw [pow_succ X 2,sq]
  fin_cases i <;> simp [row6,Int.natAbs_mul,sq] <;> gcongr

lemma Volume.coords (a : Volume (R^(42*k)) x) :
    x.u.natAbs ≤ R^(21*k) ∧ x.v.natAbs ≤ R^(21*k) := by
  have c : R^(42*k) = (R^(21*k))^2 := by rw [← pow_mul];congr 1;omega
  exact ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (a.u.1.trans_eq c),
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (a.v.1.trans_eq c)⟩

lemma make_data (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (inj : Set.InjOn (xy ∘ p) ↑S) :
    Data p S R (bits k j) (R^(4200*k)) ((R^(42*k))^3) h := by
  refine ⟨⟨fun i hi => (vol i hi).vp,
    fun i hi a ha => ((vol i hi).diff (vol a ha)).trans_lt w.wedge,inj⟩,
    hn,hr,eq,fun i hi => (vol i hi).sp,fun i hi => (vol i hi).rp,?_,
    fun i hi => (vol i hi).rows.1,fun i hi => (vol i hi).rows.2⟩
  intro i hi
  have kp := w.kp
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul hr (vol i hi).u.2.2).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right w.pos (by omega)

end PairBound.Twins

-- TwinRepeat.lean
/-! Separate solutions having the same ordered pair q,r. The modulus
(qr)^2 divides h times the difference, without a coprimality hypothesis. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
variable {x y : Point}

def mass (h : ℤ) (x : Point) := (↑h.natAbs:ℤ)*x.u^2*x.s
def band (h : ℤ) (x : Point) := (mass h x).natAbs / (x.u*x.v).natAbs^2

lemma repeat_dvd (ex : eqn false x = h) (ey : eqn false y = h) (same : xy x = xy y) :
    (x.u*x.v)^2 ∣ mass h x-mass h y := by
  have a : x.u = y.u := congrArg Prod.fst same
  have b : x.v = y.v := congrArg Prod.snd same
  change x.u^2*x.s - x.v^2*x.r = h at ex
  change y.u^2*y.s - y.v^2*y.r = h at ey
  unfold mass
  rw [← a,← b] at ey
  rw [← a]
  have e : h*x.u^2*x.s - h*x.u^2*y.s =
      (x.u*x.v)^2 * (x.r*y.s-x.s*y.r) := by
    linear_combination x.u^2*y.s*ex - x.u^2*x.s*ey
  rcases (Int.natAbs_eq_iff (a:=h)).mp rfl with w|w
  · rw [← w]; exact ⟨_,e⟩
  refine ⟨-(x.r*y.s-x.s*y.r),?_⟩
  rw [show (↑h.natAbs:ℤ) = -h by omega]
  linear_combination -e

lemma same_point (vx : Volume X x) (vy : Volume X y) (hn : h ≠ 0)
    (ex : eqn false x = h) (ey : eqn false y = h) (same : xy x = xy y)
    (tag : band h x = band h y) : x = y := by
  have a : x.u = y.u := congrArg Prod.fst same
  have b : x.v = y.v := congrArg Prod.snd same
  have u := vx.up
  have v := vx.vp
  have hp := Int.natAbs_pos.mpr hn
  have nonneg (z : Point) (w : Volume X z) : 0 ≤ mass h z := by
    have sp := w.sp
    unfold mass
    positivity
  unfold band at tag
  rw [← a,← b] at tag
  have close := Modular.close (by positivity : 0 < (x.u*x.v).natAbs^2)
    (nonneg x vx) (nonneg y vy) tag
  have e : mass h x = mass h y := by
    by_contra ne
    have le := Int.natAbs_le_of_dvd_ne_zero (repeat_dvd ex ey same) (sub_ne_zero.mpr ne)
    rw [Int.natAbs_pow] at le
    exact close.not_ge le
  unfold mass at e
  rw [← a] at e
  have s := mul_left_cancel₀ (by positivity : (↑h.natAbs:ℤ)*x.u^2 ≠ 0) e
  change x.u^2*x.s - x.v^2*x.r = h at ex
  change y.u^2*y.s - y.v^2*y.r = h at ey
  rw [← a,← b,← s] at ey
  have r : x.r = y.r := by
    apply mul_left_cancel₀ (by positivity : x.v^2 ≠ 0)
    linear_combination ey - ex
  cases x
  cases y
  simp_all only

lemma band_bound (vx : Volume X x) (hr : h.natAbs ≤ R)
    (big : X ≤ (R*(x.u*x.v).natAbs)^2) : band h x ≤ R^3 := by
  unfold band mass
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,mul_assoc]
  apply Nat.div_le_of_le_mul
  apply (Nat.mul_le_mul hr vx.left).trans
  rw [Int.natAbs_mul] at big
  exact (Nat.mul_le_mul_left R big).trans_eq (by ring)

end PairBound.Twins

-- TwinOuter.lean
/-! Complete the lower range by counting q,r and the upper range
by counting s,v and invoking the uniform binary quadratic bound. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

def span (D E : ℕ) := Icc (1:ℤ) ↑D ×ˢ Icc (1:ℤ) ↑E

lemma span_card (D E : ℕ) : (span D E).card = D*E := by
  simp [span,card_product,Int.card_Icc]

lemma lower (one : Set.InjOn (xy ∘ p) ↑S) (r : ∀ i ∈ S, Range D E R X (p i)) :
    S.card ≤ R*D*(R*E) := by
  rw [← span_card]
  apply card_le_card_of_injOn (xy ∘ p) _ one
  intro i hi
  obtain ⟨up,vp,_,_,_,_,du,ev,_⟩ := r i hi
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨up,show (p i).u ≤ ↑(R*D) by omega⟩,
    mem_Icc.mpr ⟨vp,show (p i).v ≤ ↑(R*E) by omega⟩⟩

lemma upper (b : Limits R J Z) (a : Data p S M J Z Y h) (rz : M ≤ Z)
    (dp : 0 < D) (ep : 0 < E) (r : ∀ i ∈ S, Range D E R X (p i)) :
    S.card ≤ R^10*(X/D^2*(X/E^2)) := by
  let key (i) := ((p i).s,(p i).r)
  have u (i) (hi : i ∈ S) : key i ∈ span (X/D^2) (X/E^2) := by
    have z := r i hi
    have l := (Nat.le_div_iff_mul_le (by positivity : 0 < D^2)).mpr
      ((mul_comm _ _).trans_le z.ds)
    have j := (Nat.le_div_iff_mul_le (by positivity : 0 < E^2)).mpr
      ((mul_comm _ _).trans_le z.er)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨z.sp,show (p i).s ≤ ↑(X/D^2) by omega⟩,
      mem_Icc.mpr ⟨z.rp,show (p i).r ≤ ↑(X/E^2) by omega⟩⟩
  apply (card_le_mul_card_image_of_maps_to u (R^10) ?_).trans
  · rw [span_card]
  rintro ⟨s,v⟩ hv
  obtain ⟨hs,ht⟩ := mem_product.mp hv
  have sub : (S.filter fun i => key i = (s,v)) ⊆ S := filter_subset ..
  exact fixed_cofactors b (a.toPositions.sub sub) (s:=s) (r:=v) (mem_Icc.mp hs).1
    (mem_Icc.mp ht).1 a.hn (a.hr.trans rz) (fun i hi => a.eq i (sub hi))
    (fun i hi => Prod.mk.inj (mem_filter.mp hi).2)

lemma rectangle (w : Setup k j R) (a : Data p S R (bits k j) (R^(4200*k)) ((R^(42*k))^3) h)
    (u : i ≤ 21*k) (v : m ≤ 21*k) (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  have rp := w.pos
  have kp := w.kp
  by_cases lo : 24*k ≤ i+m
  · by_cases hi : i+m ≤ 30*k
    · exact critical w.large kp u v lo hi w.budget a ar
    apply (upper w.limit a (Nat.le_self_pow (by omega) _) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*k) : R^(42*k)/(R^i)^2 ≤ R^(42*k-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Twins

-- TwinTotal.lean
/-! Uniform count of all ordered pairs of large square witnesses,
with multiplicity, at power cutoffs. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
variable {x : Point}

def loc (R : ℕ) (x : Point) := (Nat.log R x.u.natAbs,Nat.log R x.v.natAbs)

lemma box (rp : 1 < R) (v : Volume X x) (e : loc R x = (i,m)) :
    Range (R^i) (R^m) R X x := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have u := Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr v.up.ne')
  have w := Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr v.vp.ne')
  rw [← a,← b]
  refine ⟨v.up,v.vp,v.sp,v.rp,u,w,?_,?_,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u _)).trans v.left,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w _)).trans v.right⟩
  · rw [← pow_succ'];exact (Nat.lt_pow_succ_log_self rp _).le
  rw [← pow_succ'];exact (Nat.lt_pow_succ_log_self rp _).le

lemma logs (rp : 1 < R) (v : Volume (R^(42*k)) x) :
    loc R x ∈ range (21*k+1) ×ˢ range (21*k+1) := by
  have l (a : ℤ) (ap : 0 < a) (hi : a.natAbs ≤ R^(21*k)) :
      Nat.log R a.natAbs ∈ range (21*k+1) := by
    apply mem_range.mpr
    by_contra! hn
    have t := (Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr ap.ne')).trans hi
    exact t.not_gt (Nat.pow_lt_pow_right rp hn)
  exact mem_product.mpr ⟨l _ v.up v.coords.1,l _ v.vp v.coords.2⟩

theorem full (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R)
    (inj : Set.InjOn p ↑S) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (big : ∀ i ∈ S, R^(42*k) ≤ (R*((p i).u*(p i).v).natAbs)^2) :
    S.card ≤ R^(24*k+29) := by
  have large := w.large
  have rp : 1 < R := by omega
  let f (i) := (band h (p i),loc R (p i))
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (R^3+1) ×ˢ range (21*k+1) ×ˢ range (21*k+1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band_bound (vol i hi) hr (big i hi))),
      logs rp (vol i hi)⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^(24*k+23)) ?_).trans
  · rw [card_product,card_product,card_range,card_range]
    have hi : R^3+1 ≤ R^4 := by
      rw [pow_succ' R 3]
      have c := Nat.mul_le_mul_right (R^3) (show 2 ≤ R by omega)
      have d : 0 < R^3 := by positivity
      omega
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi
      (Nat.mul_le_mul w.index_bound w.index_bound))).trans
    rw [← sq,← pow_add,← pow_add]
  rintro ⟨c,i,m⟩ ha
  have hb := (mem_product.mp ha).2
  obtain ⟨hi,hm⟩ := mem_product.mp hb
  let T := S.filter fun q => f q = (c,i,m)
  have sub : T ⊆ S := filter_subset ..
  have e (q) (hq : q ∈ T) : band h (p q) = c ∧ loc R (p q) = (i,m) :=
    Prod.mk.inj (mem_filter.mp hq).2
  have one : Set.InjOn (xy ∘ p) ↑T := by
    intro u a v b z
    exact inj (sub a) (sub b) (same_point (vol u (sub a)) (vol v (sub b)) hn
      (eq u (sub a)) (eq v (sub b)) z ((e u a).1.trans (e v b).1.symm))
  have d := make_data w hn hr (fun q hq => eq q (sub hq)) (fun q hq => vol q (sub hq)) one
  exact rectangle w d (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (e q hq).2)

end PairBound.Twins

-- ModPrime.lean
/-! A controlled auxiliary prime avoiding a single integer.
Only Bertrand's postulate is needed. -/
namespace PairBound.Modular

variable {A N t B : ℕ} {K : ℤ}

theorem avoid (ap : 0 < A) (nn : 0 < N) (bound : N ≤ A^t) :
    ∃ P, Nat.Prime P ∧ A < P ∧ P ≤ 2^(t+1)*A ∧ ¬P ∣ N := by
  induction t generalizing A N with
  | zero =>
    have n : N = 1 := by rw [pow_zero] at bound; omega
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    exact ⟨p,pr,l,h,n.symm ▸ pr.not_dvd_one⟩
  | succ t ih =>
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    by_cases d : p ∣ N
    · obtain ⟨M,rfl⟩ := d
      have ms : M ≤ (2*A)^t := by
        apply le_trans (b:=A^t)
        · apply Nat.le_of_mul_le_mul_left _ pr.pos
          rw [pow_succ'] at bound
          exact bound.trans (Nat.mul_le_mul_right _ l.le)
        exact Nat.pow_le_pow_left (by omega) _
      obtain ⟨q,qr,lo,hi,nq⟩ := ih (by omega) (Nat.pos_of_mul_pos_left nn) ms
      refine ⟨q,qr,by omega,?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact hi
      intro dv
      exact nq ((qr.dvd_mul.mp dv).resolve_left
        (fun d' => (h.trans_lt lo).not_ge (Nat.le_of_dvd pr.pos d')))
    exact ⟨p,pr,l,h.trans (Nat.mul_le_mul_right _
      (Nat.le_self_pow (by omega : t+1+1 ≠ 0) 2)),d⟩

theorem auxiliary (ap : 0 < A) (budget : 2^(t+1)*A ≤ B)
    (kn : K ≠ 0) (ks : (3*K).natAbs ≤ A^t) :
    ∃ P, Nat.Prime P ∧ A < P ∧ P ≤ B ∧ IsCoprime (P:ℤ) (3*K) ∧ (K:ZMod P) ≠ 0 := by
  have nn := Int.natAbs_pos.mpr (mul_ne_zero (by decide : (3:ℤ) ≠ 0) kn)
  obtain ⟨p,pr,lo,hi,d⟩ := avoid ap nn ks
  refine ⟨p,pr,lo,hi.trans budget,?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact pr.coprime_iff_not_dvd.mpr d
  intro e
  apply d
  have k := (ZMod.intCast_zmod_eq_zero_iff_dvd K p).mp e
  simpa only [Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_right k (3:ℤ))

end PairBound.Modular

-- ModExceptional.lean
/-! Exceptional lines have a short intercept. This uses primality of
both coordinates, and lets us encode the first cofactor globally. -/
namespace PairBound.Modular
open Finset
open scoped Classical

structure Primes (L : ℕ) (x : Point) : Prop where
  pu : x.u.natAbs.Prime
  pv : x.v.natAbs.Prime
  uv : x.u.natAbs ≠ x.v.natAbs
  lu : L < x.u.natAbs
  lv : L < x.v.natAbs

def code (h b t : ℤ) (x : Point) :=
  t^3*x.s = h*b^2*(3*t-2*b*x.u)

def special (h : ℤ) (R D : ℕ) (x : Point) :=
  ∃ b t : ℤ, b.natAbs ≤ D ∧ t.natAbs ≤ 2*R ∧ t ≠ 0 ∧ code h b t x

variable {R X Q V D L : ℕ} {x : Point} {h a b t : ℤ}

lemma small_coprime {q u : ℤ} (prime : q.natAbs.Prime)
    (nz : u ≠ 0) (lt : u.natAbs < q.natAbs) : IsCoprime u q := by
  apply IsCoprime.symm
  rw [Int.isCoprime_iff_nat_coprime,prime.coprime_iff_not_dvd]
  exact fun d => lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d)

lemma intercept (pr : Primes L x) (cop : IsCoprime a b)
    (al : a.natAbs < L) (bl : b.natAbs < L)
    (an : a ≠ 0) (bn : b ≠ 0)
    (line : b*x.u - a*x.v = t) (c : code h b t x) : t ∣ 2*h := by
  have ab : IsCoprime (a*x.v) b :=
    cop.mul_left (small_coprime pr.pv bn (bl.trans pr.lv)).symm
  have au : IsCoprime (a*x.v) x.u :=
    (small_coprime pr.pu an (al.trans pr.lu)).mul_left
      (Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes pr.pu pr.pv).mpr pr.uv)).symm
  have cb : IsCoprime t b := by
    rw [← line,sub_eq_neg_add,IsCoprime.add_mul_left_left_iff]
    exact ab.neg_left
  have cu : IsCoprime t x.u := by
    rw [← line,sub_eq_neg_add,IsCoprime.add_mul_right_left_iff]
    exact au.neg_left
  apply (cb.pow_right (n:=3) |>.mul_right cu).dvd_of_dvd_mul_left
  refine ⟨3*h*b^2-t^2*x.s,?_⟩
  unfold code at c
  linear_combination c

theorem short_code (box : Box R X Q V x) (pr : Primes L x)
    (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (enough : (2*R)^3*V ≤ D^2) (cop : IsCoprime a b)
    (al : a.natAbs < L) (bl : b.natAbs < L)
    (tn : t ≠ 0) (line : b*x.u-a*x.v = t)
    (c : code h b t x) (d : t^3*x.r = h*a^2*(a*x.v-3*b*x.u)) :
    special h R D x := by
  have sn := mul_ne_zero (pow_ne_zero 3 tn) box.sp.ne'
  have rn := mul_ne_zero (pow_ne_zero 3 tn) box.rp.ne'
  have an : a ≠ 0 := by rintro rfl; simp [d] at rn
  have bn : b ≠ 0 := by rintro rfl; apply sn; simp [show t^3*x.s = _ from c]
  have tl := Int.natAbs_le_of_dvd_ne_zero (intercept pr cop al bl an bn line c)
    (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hn)
  rw [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide] at tl
  have tt := tl.trans (Nat.mul_le_mul_left 2 small)
  refine ⟨b,t,?_,tt,tn,c⟩
  have div : b^2 ∣ t^3*x.s := by
    unfold code at c
    rw [c]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have k := Int.natAbs_le_of_dvd_ne_zero div sn
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at k
  have sv : x.s.natAbs ≤ V := by have := box.sp; have := box.sv; omega
  have ge := k.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left tt 3) sv).trans enough)
  exact le_of_not_gt (fun lt => ge.not_gt (Nat.pow_lt_pow_left lt (by decide)))

end PairBound.Modular

-- ModSpecial.lean
/-! The exceptional points cost one short code per integer over the
whole band. Remove them once, before splitting into bins or levels. -/
namespace PairBound.Modular
open Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L : ℕ} {h K : ℤ} {f : Form}

/-- The user of this lemma only needs that u and s determine the index. -/
theorem special_count (box : ∀ i ∈ S, Box R X Q V (p i))
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j)
    (all : ∀ i ∈ S, special h R D (p i)) :
    S.card ≤ (2*D+1)*(4*R+1)*Q := by
  unfold special at all
  choose! b t hb ht tn c using all
  let key (i : ι) := ((b i,t i),(p i).u)
  let A := (Icc (-(D:ℤ)) D ×ˢ Icc (-(↑(2*R):ℤ)) ↑(2*R)) ×ˢ Icc (1:ℤ) Q
  have maps : Set.MapsTo key ↑S ↑A := by
    intro i hi
    have a := hb i hi
    have d := ht i hi
    have u := (box i hi).up
    have v := (box i hi).uq
    simp only [mem_coe,A,key,mem_product,mem_Icc]
    omega
  have inj : Set.InjOn key ↑S := by
    intro i hi j hj eq
    obtain ⟨⟨bb,tt⟩,uu⟩ : (b i = b j ∧ t i = t j) ∧ (p i).u = (p j).u := by
      simpa [key] using eq
    apply one i hi j hj uu
    apply mul_left_cancel₀ (pow_ne_zero 3 (tn j hj))
    have e := c i hi
    unfold code at e
    rw [bb,tt,uu] at e
    exact e.trans (c j hj).symm
  apply (card_le_card_of_injOn _ maps inj).trans
  simp only [A,card_product,Int.card_Icc]
  gcongr <;> omega

theorem regular_line (inj : simple p S) (rp : 1 ≤ R) (lp : 0 < L) (ql : Q ≤ R*L)
    (box : ∀ i ∈ S, Box R X Q V (p i)) (pr : ∀ i ∈ S, Primes L (p i))
    (enough : (2*R)^3*V ≤ D^2) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (reg : ∀ i ∈ S, ¬special h R D (p i))
    (kn : K ≠ 0) (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (mm : ∀ i ∈ S, f.maps (p i)) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (col : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, area (p i) (p j) (p k) = 0) :
    S.card ≤ (R+1)^2 := by
  by_contra! lots
  have many : 3 < S.card :=
    lt_of_lt_of_le (by decide : 3 < (1+1)^2)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right rp 1) 2).trans lots.le)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨a,b,t,cop,al,bl,tn,line⟩ := short_line inj lots lp (fun j hj =>
    ⟨(box j hj).up.le,(box j hj).vp.le,(box j hj).uq.trans (Int.ofNat_le.mpr ql),
     (box j hj).vq.trans (Int.ofNat_le.mpr ql)⟩) col
  have d := on_line inj many (fun j hj => (box j hj).vp) kn level line mm eq i hi
  exact reg i hi (short_code (box i hi) (pr i hi) hn small enough cop al bl tn
    (line i hi) d.1 d.2)

end PairBound.Modular

-- ModTangent.lean
/-! Three congruent points on a homogeneous cubic level. The gradient
controls both differences modulo P². Euler's identity then gives a
P³ divisor of the signed area whenever P is coprime to 3K. -/
namespace PairBound.Modular

def sx (g : Cubic) (x : Point) := 3*g.a*x.u^2 + 2*g.b*x.u*x.v + g.c*x.v^2
def sy (g : Cubic) (x : Point) := g.b*x.u^2 + 2*g.c*x.u*x.v + 3*g.d*x.v^2

lemma euler (g : Cubic) (x : Point) :
    x.u*sx g x + x.v*sy g x = 3*g.eval x.u x.v := by
  unfold sx sy Cubic.eval
  ring

variable {g : Cubic} {P K : ℤ} {x y z : Point}

def near (P : ℤ) (x y : Point) := P ∣ y.u-x.u ∧ P ∣ y.v-x.v

lemma tangent (l : g.eval x.u x.v = g.eval y.u y.v) (n : near P x y) :
    P^2 ∣ sx g x*(y.u-x.u) + sy g x*(y.v-x.v) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := n
  refine ⟨-(g.a*u^2*(3*x.u+P*u)
    +g.b*(u^2*x.v+2*u*v*x.u+P*u^2*v)
    +g.c*(v^2*x.u+2*u*v*x.v+P*u*v^2)
    +g.d*v^2*(3*x.v+P*v)),?_⟩
  have a := sub_eq_iff_eq_add.mp hu
  have b := sub_eq_iff_eq_add.mp hv
  rw [a,b] at l ⊢
  unfold Cubic.eval at l
  unfold sx sy
  linear_combination -l

lemma wedge_tangent {A B d e f h : ℤ} (d₁ : P ∣ d) (e₁ : P ∣ e)
    (f₁ : P ∣ f) (h₁ : P ∣ h) (j : P^2 ∣ A*d+B*e) (k : P^2 ∣ A*f+B*h) :
    P^3 ∣ A*(d*h-f*e) ∧ P^3 ∣ B*(d*h-f*e) := by
  constructor
  · rw [show A*(d*h-f*e) = (A*d+B*e)*h-(A*f+B*h)*e by ring,pow_succ]
    exact dvd_sub (mul_dvd_mul j h₁) (mul_dvd_mul k e₁)
  · rw [show B*(d*h-f*e) = (A*f+B*h)*d-(A*d+B*e)*f by ring,pow_succ]
    exact dvd_sub (mul_dvd_mul k d₁) (mul_dvd_mul j f₁)

theorem area_dvd (cop : IsCoprime P (3*K)) (a : g.eval x.u x.v = K)
    (b : g.eval y.u y.v = K) (c : g.eval z.u z.v = K)
    (n : near P x y) (m : near P x z) : P^3 ∣ area x y z := by
  obtain ⟨l,r⟩ := wedge_tangent n.1 n.2 m.1 m.2
    (tangent (a.trans b.symm) n) (tangent (a.trans c.symm) m)
  apply (cop.pow_left (m:=3)).dvd_of_dvd_mul_left
  rw [← a,← euler,add_mul,mul_assoc,mul_assoc x.v]
  exact dvd_add (dvd_mul_of_dvd_right l x.u) (dvd_mul_of_dvd_right r x.v)

end PairBound.Modular

-- ModArea.lean
/-! Turn the divisibility statement into honest collinearity using
a narrow real bin, uniformly in the coefficients of the cubic. -/
namespace PairBound.Modular

variable {R X Q V Y A P : ℕ} {x y z : Point} {K : ℤ} {g : Cubic}

lemma narrow (s : Scale R X Q V Y) (a : Box R X Q V x) (b : Box R X Q V y)
    (same : bucket Y x = bucket Y y) : (du x y).natAbs*Y^2 ≤ Q^2 := by
  have xv : (0:ℝ) < x.v := by exact_mod_cast a.vp
  have yv : (0:ℝ) < y.v := by exact_mod_cast b.vp
  have d := bucket_spread s.yp (a.rangeU s).1 (b.rangeU s).1 same
  rw [Point.U,Point.U,div_sub_div _ _ xv.ne' yv.ne',abs_div,
    abs_of_pos (mul_pos xv yv),div_le_div_iff₀ (by positivity)
    (by have := s.yp; positivity),one_mul] at d
  have le : (x.v:ℝ)*y.v ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast a.vq) (by exact_mod_cast b.vq) yv.le (by positivity)
  have e : |du x y| *(Y:ℤ)^2 ≤ (Q:ℤ)^2 := by
    rw [du,mul_comm y.u]
    exact_mod_cast d.trans le
  rw [← Int.natCast_natAbs] at e
  exact_mod_cast e

lemma area_small (s : Scale R X Q V Y) (a : Box R X Q V x)
    (b : Box R X Q V y) (c : Box R X Q V z)
    (xy : bucket Y x = bucket Y y) (xz : bucket Y x = bucket Y z) :
    (area x y z).natAbs*Y^2 ≤ 3*Q^2 := by
  rw [show area x y z = (du x y + du y z) + du z x by unfold area du;ring]
  apply (Nat.mul_le_mul_right _ (Int.natAbs_add_le ..)).trans
  rw [add_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Int.natAbs_add_le ..))
    (narrow s c a xz.symm)).trans
  rw [add_mul]
  have l := narrow s a b xy
  have r := narrow s b c (xy.symm.trans xz)
  omega

theorem collinear (s : Scale R X Q V Y) (a : Box R X Q V x)
    (b : Box R X Q V y) (c : Box R X Q V z)
    (xy : bucket Y x = bucket Y y) (xz : bucket Y x = bucket Y z)
    (tiny : 3*Q^2 ≤ A^3*Y^2) (more : A < P) (cop : IsCoprime (P:ℤ) (3*K))
    (lx : g.eval x.u x.v = K) (ly : g.eval y.u y.v = K) (lz : g.eval z.u z.v = K)
    (n : near P x y) (m : near P x z) : area x y z = 0 := by
  by_contra h
  have le := Int.natAbs_le_of_dvd_ne_zero (area_dvd cop lx ly lz n m) h
  rw [Int.natAbs_pow,Int.natAbs_natCast] at le
  have k := (area_small s a b c xy xz).trans tiny
  have p := s.yp
  exact k.not_gt (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_lt_pow_left more (by decide : 3 ≠ 0)).trans_le le) (by positivity))

end PairBound.Modular

-- ModResidue.lean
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

-- ModLevel.lean
/-! Sum the residue classes in a single bin, for one nonzero level. -/
namespace PairBound.Modular
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L Y Z A B t : ℕ} {h K : ℤ} {f : Form}

structure Parameters (R X Q V D L Y Z A B t : ℕ) : Prop where
  scale : Scale R X Q V Y
  lp : 0 < L
  ql : Q ≤ R*L
  enough : (2*R)^3*V ≤ D^2
  qz : 2*Q^2 ≤ Z
  vz : 2*V^2 ≤ Z
  rz : R ≤ Z
  tau : tauCap (Z^15) R
  tiny : 3*Q^2 ≤ A^3*Y^2
  ap : 0 < A
  budget : 2^(t+1)*A ≤ B
  ks : 3*Z^15 ≤ A^t

theorem mod_level (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (reg : ∀ i ∈ S, ¬special h R D (p i)) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, ∀ j ∈ S, bucket Y (p i) = bucket Y (p j))
    (kn : K ≠ 0) (ks : K.natAbs ≤ Z^15)
    (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (mm : ∀ i ∈ S, f.maps (p i)) :
    S.card ≤ (R+1)^2*(4*B) := by
  have good : (3*K).natAbs ≤ A^t := by
    rw [Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide]
    exact (Nat.mul_le_mul_left _ ks).trans s.ks
  obtain ⟨P,prime,lo,hi,cop,nz⟩ := auxiliary s.ap s.budget kn good
  let : Fact (Nat.Prime P) := ⟨prime⟩
  let key := residue P ∘ p
  have card : (S.image key).card ≤ 4*P := by
    apply residue_count (g:=f.cubic false) nz
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact agrees (level i hi)
  apply (card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem key hi)
    ((R+1)^2) ?_).trans
  · exact Nat.mul_le_mul_left _ (card.trans (Nat.mul_le_mul_left _ hi))
  intro x _
  let T := S.filter fun i => key i = x
  have sub : T ⊆ S := filter_subset ..
  have n (i) (hi : i ∈ T) (j) (hj : j ∈ T) : near P (p i) (p j) :=
    neighbors (P:=P) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have rp : 1 ≤ R := le_trans (by decide) s.scale.large
  apply regular_line (p:=p) (S:=T) (fun i a j b => inj i (sub a) j (sub b))
    rp s.lp s.ql (fun i hi => box i (sub hi)) (fun i hi => pr i (sub hi))
    s.enough hn small (fun i hi => reg i (sub hi)) kn
    (f:=f) (fun i hi => level i (sub hi)) (fun i hi => mm i (sub hi))
    (fun i hi => eq i (sub hi))
  intro i a j b k c
  exact collinear s.scale (box i (sub a)) (box j (sub b)) (box k (sub c))
    (same i (sub a) j (sub b)) (same i (sub a) k (sub c)) s.tiny lo cop
    (level i (sub a)) (level j (sub b)) (level k (sub c)) (n i a j b) (n i a k c)

end
end PairBound.Modular

-- ModBins.lean
/-! After removing special points the level and bin sums are uniform
in both offsets. The special points cost only one global count. -/
namespace PairBound.Modular
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L Y Z A B t : ℕ} {h K : ℤ} {f : Form}

theorem mod_bin (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (reg : ∀ i ∈ S, ¬special h R D (p i))
    (same : ∀ i ∈ S, ∀ j ∈ S, bucket Y (p i) = bucket Y (p j)) :
    S.card ≤ (R+1)^2*(4*B)*(2*R) := by
  have rp : 0 < R := lt_of_lt_of_le (by decide) s.scale.large
  have bp : 0 < B := lt_of_lt_of_le (by have := s.ap; positivity) s.budget
  by_cases n : 2 < S.card
  · have inj' := simple_swap s.scale box inj
    have g := all_wedges box s.qz s.vz
    have f := flat_box s.scale box (fun i hi j hj => .inl (same i hi j hj))
    obtain ⟨m,mn,ms,mm⟩ := link n inj inj' f g
    let N := h^3*m.det^2
    have nn : N ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ mn)
    have ns : N.natAbs ≤ Z^15 := by
      rw [show Z^15 = Z^3*(Z^6)^2 by ring]
      simp only [N,Int.natAbs_mul,Int.natAbs_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (small.trans s.rz) _) (Nat.pow_le_pow_left ms _)
    let F := fun i => (m.cubic false).eval (p i).u (p i).v
    have fd (i) (hi : i ∈ S) : F i ∣ N := divides (mm i hi) (eq i hi)
    have maps (i) (hi : i ∈ S) : F i ∈ signed N.natAbs := onlist nn (fd i hi)
    apply (card_le_mul_card_image_of_maps_to maps ((R+1)^2*(4*B)) ?_).trans
    · exact Nat.mul_le_mul_left _ ((signed_card _).trans
        (Nat.mul_le_mul_left _ (s.tau _ (Int.natAbs_ne_zero.mpr nn) ns)))
    intro K _
    let T := S.filter (fun i => F i = K)
    have sub : T ⊆ S := filter_subset ..
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · change T.card ≤ _
      simp [e]
    have d : K ∣ N := by rw [← (mem_filter.mp hi).2]; exact fd i (sub hi)
    exact mod_level s (p:=p) (S:=T) (fun i a j b => inj i (sub a) j (sub b))
      (fun i a => box i (sub a)) (fun i a => pr i (sub a)) hn small
      (fun i a => reg i (sub a)) (fun i a => eq i (sub a))
      (fun i a j b => same i (sub a) j (sub b)) (ne_zero_of_dvd_ne_zero nn d)
      ((Int.natAbs_le_of_dvd_ne_zero d nn).trans ns)
      (f:=m) (fun _ a => (mem_filter.mp a).2) (fun i a => mm i (sub a))
  exact (le_of_not_gt n).trans ((Nat.le_mul_of_pos_right 2 rp).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem regular_count (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (reg : ∀ i ∈ S, ¬special h R D (p i)) :
    S.card ≤ (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) := by
  let K := 2*R^2
  have togrid (j : ι) (hj : j ∈ S) : bucket Y (p j) ∈ range (K*Y^2+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    have a := (box j hj).rangeU s.scale
    have n := a.1
    have le := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*(p j).U by positivity)
    have d := le.trans (mul_le_mul_of_nonneg_left a.2 (sq_nonneg _))
    rw [mul_comm _ (K:ℝ)] at d
    unfold bucket
    exact_mod_cast d
  apply (card_le_mul_card_image_of_maps_to togrid ((R+1)^2*(4*B)*(2*R)) ?_).trans
  · rw [card_range]
  intro a _
  have sub : group Y p S a ⊆ S := filter_subset ..
  exact mod_bin s (p:=p) (S:=group Y p S a) (fun i l j r => inj i (sub l) j (sub r))
    (fun i l => box i (sub l)) (fun i l => pr i (sub l)) hn small
    (fun i l => eq i (sub l)) (fun i l => reg i (sub l))
    (fun _ l _ r => (mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)

theorem all_count (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j) :
    S.card ≤ (2*D+1)*(4*R+1)*Q + (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) := by
  let F := fun i => special h R D (p i)
  have e := card_filter_add_card_filter_not (s:=S) F
  rw [← e]
  apply Nat.add_le_add
  · have sub : S.filter F ⊆ S := filter_subset ..
    exact special_count (p:=p) (fun i l => box i (sub l))
      (fun i l j r => one i (sub l) j (sub r)) (fun _ l => (mem_filter.mp l).2)
  have sub : (S.filter fun i => ¬F i) ⊆ S := filter_subset ..
  exact regular_count s (p:=p) (fun i l j r => inj i (sub l) j (sub r))
    (fun i l => box i (sub l)) (fun i l => pr i (sub l)) hn small
    (fun i l => eq i (sub l)) (fun _ l => (mem_filter.mp l).2)

end
end PairBound.Modular

-- ModPowers.lean
/-! Geometric sizes for the 3/5 bound. The two savings balance:
Y²A costs at most R^(18k+10), and the area is below A³. -/
namespace PairBound

def rounds (k : ℕ) := (72*k+1)*15+1

structure Strong (k j R : ℕ) : Prop extends Ready k j R where
  extra : rounds k+1 ≤ j

lemma strong (k : ℕ) : ∀ᶠ j : ℕ in Filter.atTop, Strong k j (2^j) := by
  filter_upwards [ready k, Filter.eventually_ge_atTop (rounds k+1)] with j s h
  exact ⟨s,h⟩

namespace Modular

def gridExp (k i : ℕ) := (27*k-i+1)/2+4
def auxExp (k i : ℕ) := i-9*k+1
def codeExp (k i : ℕ) := 15*k-i+2

variable {R k j i : ℕ}

theorem scale (rp : 4 ≤ R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k) :
    Scale R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (R^gridExp k i) := by
  have pos : 0 < R := by omega
  refine ⟨rp,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold gridExp
    omega
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right pos
    unfold gridExp
    omega
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^17)
      (show 16 ≤ R^2 from Nat.pow_le_pow_left rp 2))).trans_lt
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    unfold gridExp
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (R^6)
    (show 2 ≤ R^1 by simp;omega))).trans_lt
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  omega

theorem parameters (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k) :
    Parameters R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (R^codeExp k i) (R^i)
      (R^gridExp k i) (R^(72*k+1)) (R^auxExp k i) (R^(auxExp k i+1)) (rounds k) := by
  have big := s.large
  have rp : 0 < R := by omega
  have z (a : ℕ) (ha : a ≤ 36*k) : 2*(R^a)^2 ≤ R^(72*k+1) := by
    rw [show 72*k+1 = 36*k*2+1 by omega]
    exact wedge_power (by omega) ha
  refine ⟨scale (by omega) kp lo hi,by positivity,by rw [pow_succ'],?_,
    z _ (by omega),z _ (by omega),Nat.le_self_pow (by omega) _,s.tau,?_,by positivity,?_,?_⟩
  · rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by norm_num;omega : 2^3 ≤ R^1))).trans
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right rp
    unfold codeExp
    omega
  · apply (Nat.mul_le_mul_right _ (by simp;omega : 3 ≤ R^1)).trans
    simp only [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right rp
    unfold auxExp gridExp
    omega
  · rw [pow_succ' R]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      s.extra).trans_eq s.power.symm)
  · have aa : R ≤ R^auxExp k i := Nat.le_self_pow (by unfold auxExp;omega) _
    apply le_trans _ (Nat.pow_le_pow_left aa _)
    apply (Nat.mul_le_mul_right _ (by simp;omega : 3 ≤ R^1)).trans
    rw [← pow_mul,← pow_add,add_comm]
    exact le_rfl

end Modular
end PairBound

-- ModCost.lean
/-! A uniform, finite estimate. Both points and their shifts are
allowed to vary with the large parameter. No asymptotic notation. -/
namespace PairBound.Modular
open Finset

variable {R D Q B Y k j i : ℕ}

lemma costs (rp : 128 ≤ R) (dp : 0 < D) (yp : 0 < Y)
    (code : D*Q ≤ R^(15*k+3)) (budget : B*Y^2 ≤ R^(18*k+11)) :
    (2*D+1)*(4*R+1)*Q + (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) ≤ R^(18*k+18) := by
  have pos : 0 < R := by omega
  have special : (2*D+1)*(4*R+1)*Q ≤ R^(18*k+17) := by
    calc
      _ ≤ (3*D)*(5*R)*Q := by gcongr <;> omega
      _ = 15*R*(D*Q) := by ring
      _ ≤ R*R*R^(15*k+3) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) code
      _ = R^(15*k+5) := by ring
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  have large : 0 < R^2*Y^2 := by positivity
  have regular : (R+1)^2*(4*B)*(2*R)*(2*R^2*Y^2+1) ≤ R^(18*k+17) := by
    calc
      _ ≤ (2*R)^2*(4*B)*(2*R)*(3*R^2*Y^2) := by
        apply Nat.mul_le_mul
        · gcongr;omega
        rw [mul_assoc 2,mul_assoc 3]
        omega
      _ = 96*R^5*(B*Y^2) := by ring
      _ ≤ R*R^5*R^(18*k+11) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) budget
      _ = _ := by ring
  apply (Nat.add_le_add special regular).trans
  rw [← two_mul,pow_succ' R (18*k+17)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem uniform {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ}
    (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k)
    (box : ∀ t ∈ S, Box R (R^(30*k)) (R^(i+1)) (R^(30*k-2*i)) (p t))
    (inj : simple p S) (nz : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ t ∈ S, eqn false (p t) = h)
    (pr : ∀ t ∈ S, Primes (R^i) (p t))
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j) :
    S.card ≤ R^(18*k+18) := by
  have rp := s.large
  have pos : 0 < R := by omega
  apply (all_count (parameters s kp lo hi) inj box pr nz small eq one).trans
  apply costs (k:=k) rp (by positivity) (by positivity)
  · rw [← pow_add]
    apply Nat.pow_le_pow_right pos
    unfold codeExp
    omega
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right pos
  unfold auxExp gridExp
  omega

end PairBound.Modular

-- PairBlock.lean
/-! Convert pairs of large prime-square witnesses to points. The
shifts may be any two distinct nonnegative integers ≤ R. -/
namespace PairBound
open Finset

variable {L U n a b q r R X V k i j : ℕ}

def Block (k R n : ℕ) := R^(30*k-1) < n ∧ n ≤ R^(30*k)

lemma floor_block (rp : 2 ≤ R) (kp : 2 ≤ k) (h : Block k R n)
    (small : a ≤ R) : a < n ∧ R^(30*k) ≤ R^2*(n-a) := by
  have z : R ≤ R^(30*k-2) := Nat.le_self_pow (by omega : 30*k-2 ≠ 0) _
  have m : 2*R^(30*k-2) ≤ R^(30*k-1) := by
    apply (Nat.mul_le_mul_right _ rp).trans
    rw [← pow_succ',show 30*k-2+1=30*k-1 by omega]
  have t := h.1
  have bound : R^(30*k-2) ≤ n-a := by omega
  refine ⟨by omega,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left _ bound)
  rw [← pow_add,show 2+(30*k-2)=30*k by omega]

lemma height_ok (hi : i ≤ 12*k) :
    R^(30*k) ≤ (R^i)^2 * R^(30*k-2*i) := by
  rw [← pow_mul,← pow_add,show i*2+(30*k-2*i)=30*k by omega]

lemma point_box (u : Witness L U n a q) (v : Witness L U n b r)
    (an : a < n) (bn : b < n) (ar : a ≤ R) (br : b ≤ R)
    (hn : n ≤ X) (le : X ≤ L^2*V) (bound : U ≤ R*L)
    (high : X ≤ R^2*(n-a)) : Box R X U V (pt n a b q r) := by
  obtain ⟨ap,al⟩ := u.cofactor an hn le
  obtain ⟨bp,bl⟩ := v.cofactor bn hn le
  have rq := v.small.trans (bound.trans (Nat.mul_le_mul_left R u.large.le))
  have qr := u.small.trans (bound.trans (Nat.mul_le_mul_left R v.large.le))
  have size : (X:ℤ) ≤ (R:ℤ)^2*((q:ℤ)^2*↑((n-a)/q^2:ℕ)) := by
    rw [int_factor u an,← Nat.cast_sub an.le]
    exact_mod_cast high
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,size,?_⟩
  · exact Int.ofNat_lt.mpr u.prime.pos
  · exact Int.ofNat_lt.mpr v.prime.pos
  · exact Int.ofNat_lt.mpr bp
  · exact Int.ofNat_lt.mpr ap
  · exact Int.ofNat_le.mpr u.small
  · exact Int.ofNat_le.mpr v.small
  · exact Int.ofNat_le.mpr bl
  · exact Int.ofNat_le.mpr al
  · change (r:ℤ) ≤ (R:ℤ)*q
    exact_mod_cast rq
  · change (q:ℤ) ≤ (R:ℤ)*r
    exact_mod_cast qr
  rw [point_equation u v an bn,abs_le]
  omega

theorem large_pair {S : Finset ℕ}
    (s : Strong k j R) (kp : 2 ≤ k) (lo : 9*k ≤ i) (hi : i ≤ 12*k)
    (ar : a ≤ R) (br : b ≤ R) (ab : a ≠ b)
    (blk : ∀ n ∈ S, Block k R n)
    (obs : ∀ n ∈ S, twin (R^i) (R^(i+1)) a b n) :
    S.card ≤ R^(18*k+18) := by
  classical
  unfold twin at obs
  choose! q r first second using obs
  let P := fun n => pt n a b (q n) (r n)
  have big := s.large
  have rp : 2 ≤ R := by omega
  have low : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) R
  have sz : R^(30*k) < (R^i)^4 := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have inj : simple P S := by
    intro n hn m hm e
    have diff := pair_diff (first n hn) (second n hn) ab (ar.trans low) (br.trans low)
    change (q n:ℤ)*r m = (q m:ℤ)*r n at e
    exact pair_unique (first n hn) (second n hn) (first m hm) (second m hm)
      diff (by exact_mod_cast e) sz (blk n hn).2 (blk m hm).2
  have b₁ (n : ℕ) (hn : n ∈ S) := floor_block rp kp (blk n hn) ar
  have b₂ (n : ℕ) (hn : n ∈ S) := floor_block rp kp (blk n hn) br
  refine Modular.uniform (p:=P) (h:=(b:ℤ)-a) s kp lo hi
    (fun n hn => point_box (first n hn) (second n hn) (b₁ n hn).1 (b₂ n hn).1 ar br
      (blk n hn).2 (height_ok hi) (by rw [pow_succ']) (b₁ n hn).2)
    inj (by omega) (by omega)
    (fun n hn => point_equation (first n hn) (second n hn) (b₁ n hn).1 (b₂ n hn).1) ?_ ?_
  · intro n hn
    have diff := pair_diff (first n hn) (second n hn) ab (ar.trans low) (br.trans low)
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [P,pt] using (first n hn).prime
    · simpa [P,pt] using (second n hn).prime
    · simpa [P,pt] using diff
    · simpa [P,pt] using (first n hn).large
    · simpa [P,pt] using (second n hn).large
  intro n hn m hm ue se
  have fn : (P n).u^2*(P n).s = (n:ℤ)-a := int_factor (first n hn) (b₁ n hn).1
  have fm : (P m).u^2*(P m).s = (m:ℤ)-a := int_factor (first m hm) (b₁ m hm).1
  rw [ue,se,fm] at fn
  omega

end PairBound

-- PairLow.lean
/-! Smaller prime ranges require only a CRT bound. Unit steps in
the exponent avoid summing any reciprocal prime weights. -/
namespace PairBound
open Finset

variable {L U a b R k T : ℕ} {S : Finset ℕ}

theorem cheap_pair_when
    (sep : ∀ {n q r}, Witness L U n a q → Witness L U n b r → q ≠ r)
    (size : ∀ n ∈ S, n ≤ L^4*T) (obs : ∀ n ∈ S, twin L U a b n) :
    S.card ≤ (U*U)*(T+1) := by
  classical
  unfold twin at obs
  choose! q r first second using obs
  let M (n : ℕ) := q n^2*r n^2
  have sub : S.card ≤ #((Icc 1 U ×ˢ Icc 1 U) ×ˢ range (T+1)) := by
    apply card_le_card_of_injOn (fun n => ((q n,r n),n/M n))
    · intro n hn
      have u := first n hn
      have v := second n hn
      have low : L^4 ≤ M n := by
        rw [show L^4 = L^2*L^2 by ring]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left u.large.le 2) (Nat.pow_le_pow_left v.large.le 2)
      have qp := u.prime.pos
      have rp := v.prime.pos
      have mp : 0 < M n := by unfold M; positivity
      have hi := (size n hn).trans (Nat.mul_le_mul_right T low)
      have lim : n/M n ≤ T :=
        (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel_left T mp)
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨qp,u.small⟩,
        mem_Icc.mpr ⟨rp,v.small⟩⟩,mem_range.mpr (Nat.lt_succ_of_le lim)⟩
    intro n hn m hm eq
    have qs : q n = q m := congrArg (fun x => x.1.1) eq
    have rs : r n = r m := congrArg (fun x => x.1.2) eq
    have lim : n/M n = m/M m := congrArg Prod.snd eq
    have same : M n = M m := by unfold M;rw [qs,rs]
    have diff := sep (first n hn) (second n hn)
    have md : n % M n = m % M n :=
      pair_mod (first n hn) (second n hn) (qs.symm ▸ first m hm)
        (rs.symm ▸ second m hm) diff
    calc
      n = n%M n + M n*(n/M n) := (Nat.mod_add_div ..).symm
      _ = m%M m + M m*(m/M m) := by rw [md,lim,same]
      _ = m := Nat.mod_add_div ..
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] using sub

theorem cheap_pair (al : a ≤ L) (bl : b ≤ L) (ab : a ≠ b)
    (size : ∀ n ∈ S, n ≤ L^4*T) (obs : ∀ n ∈ S, twin L U a b n) :
    S.card ≤ (U*U)*(T+1) := by
  exact cheap_pair_when (fun u v => pair_diff u v ab al bl) size obs

lemma low_pair {i : ℕ} (rp : 2 ≤ R) (kp : 2 ≤ k) (lo : 6*k ≤ i) (hi : i ≤ 9*k)
    (ar : a ≤ R) (br : b ≤ R) (ab : a ≠ b)
    (blk : ∀ n ∈ S, Block k R n)
    (obs : ∀ n ∈ S, twin (R^i) (R^(i+1)) a b n) :
    S.card ≤ R^(18*k+18) := by
  have l : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  have pos : 0 < R := by omega
  have top (n : ℕ) (hn : n ∈ S) : n ≤ (R^i)^4*R^(30*k-4*i) := by
    rw [← pow_mul,← pow_add]
    exact (blk n hn).2.trans (Nat.pow_le_pow_right pos (by omega))
  have up : R^(30*k-4*i)+1 ≤ R^(30*k-4*i+1) := by
    rw [pow_succ]
    nlinarith [show 0 < R^(30*k-4*i) by positivity]
  apply (cheap_pair (ar.trans l) (br.trans l) ab top obs).trans
  apply (Nat.mul_le_mul_left _ up).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

end PairBound

-- TripleOuter.lean
/-! Outside the congruence range use two witnesses. Up to the
fourth root, count the residue classes. Beyond the fourth root
use the full square-witness estimate. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

structure Deck (k j R : ℕ) : Prop extends Ready k R where
  setup : ∃ l, 42*l = 709*k ∧ Twins.Setup l j R

lemma deck (kp : 1 ≤ k) :
    ∀ᶠ j : ℕ in Filter.atTop, Deck (210*k) j (2^j) := by
  obtain ⟨B,e⟩ := Filter.eventually_atTop.mp (eventual_cap 13 (709*(210*k)))
  filter_upwards [Twins.prepare (by omega : 1 ≤ 3545*k),
    Filter.eventually_ge_atTop (26:ℕ).factorial,Filter.eventually_ge_atTop B] with j s a b
  have g : j < 2^j := Nat.lt_two_pow_self
  exact ⟨⟨by omega,by omega,e _ (by omega)⟩,3545*k,by omega,s⟩

lemma mid (s : Ready k R) (lo : 143*k ≤ i) (hi : 4*i ≤ 709*k)
    (f : Off (R^i) a b c) (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+27) := by
  have rp := s.pos
  have big := s.big
  have w (n) (hn : n ∈ S) : twin (R^i) (R^(i+1)) a b n := by
    obtain ⟨q,r,t,o⟩ := hit n hn
    exact ⟨q,r,o.first,o.second⟩
  have up (n) (hn : n ∈ S) : n ≤ (R^i)^4 * R^(709*k-4*i) := by
    rw [← pow_mul,← pow_add]
    exact (size n hn).trans (Nat.pow_le_pow_right rp (by omega))
  have v : R^(709*k-4*i)+1 ≤ R^(709*k-4*i+1) := by
    rw [pow_succ']
    have e := Nat.mul_le_mul_right (R^(709*k-4*i)) (show 2 ≤ R by omega)
    have : 0 < R^(709*k-4*i) := by positivity
    omega
  apply (cheap_pair_when (fun v t => f.sa.pair v t) up w).trans
  apply (Nat.mul_le_mul_left _ v).trans
  simp only [← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma volume {L : ℕ} (u : Witness Q V n a q) (v : Witness Q V n b r)
    (qp : 0 < Q) (an : a < n) (bn : b < n) (hi : n ≤ L) : Twins.Volume L (pt n a b q r) := by
  have x : L ≤ Q^2*L := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨f,_⟩ := u.cofactor an hi x
  obtain ⟨g,_⟩ := v.cofactor bn hi x
  have t := u.prime.pos
  have s := v.prime.pos
  constructor <;> simp only [pt,Int.natAbs_natCast,u.factor an,v.factor bn] <;> omega

lemma high (s : Deck k j R) (hi : 709*k ≤ 4*i) (f : Off (R^i) a b c)
    (ar : a ≤ R) (br : b ≤ R) (size : ∀ n ∈ S, R < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+29) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have ne := f.ab
  unfold triple at hit
  choose! u v t w using hit
  let y (n) := pt n a b (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (b:ℤ)-a :=
    point_equation (w n hn).first (w n hn).second (ar.trans_lt (size n hn).1)
      (br.trans_lt (size n hn).1)
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-a :=
      int_factor (w n hn).first (ar.trans_lt (size n hn).1)
    have h := g n hn
    rw [e,g m hm] at h
    omega
  apply le_trans _ (Nat.pow_le_pow_right rp (by omega : 24*l+29 ≤ 423*k+29))
  apply Twins.full p (h:=(b:ℤ)-a) (by omega) (by omega) one eq
  · intro n hn
    rw [scale]
    exact volume (w n hn).first (w n hn).second (by positivity) (ar.trans_lt (size n hn).1)
      (br.trans_lt (size n hn).1) (size n hn).2
  intro n hn
  simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R
    (Nat.mul_le_mul (w n hn).first.large.le (w n hn).second.large.le)) 2)
  rw [← pow_add,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right rp (by omega)

theorem all (s : Deck k j R) (lo : 137*k ≤ i) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ar : a ≤ R) (br : b ≤ R) (cr : c ≤ R) (size : ∀ n ∈ S, R < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+29) := by
  have kp := s.kp
  have p : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  have f : Off (R^i) a b c := Off.small ab bc ac (ar.trans p) (br.trans p) (cr.trans p)
  rcases le_total i (143*k) with u|u
  · exact (low s.toReady lo u f (fun n hn => ⟨cr.trans_lt (size n hn).1,(size n hn).2⟩)
      hit).trans (Nat.pow_le_pow_right s.pos (by omega))
  rcases le_total (4*i) (709*k) with g|g
  · exact (mid s.toReady u g f (fun n hn => (size n hn).2) hit).trans
      (Nat.pow_le_pow_right s.pos (by omega))
  exact high s g f ar br size hit

end PairBound.Triple

-- MixedDiv.lean
/-! Center once more, independently, in the congruence class of
the slope. This center is applied to the original integral rows. -/
namespace PairBound.Mixed
open Twins Matrix Finset

structure Pad (G N c : ℤ) (x : Point) : Prop where
  low : N ∣ G
  high : G ∣ N^2
  unit : IsCoprime N x.v
  slope : N ∣ delta c x
  error : G ∣ PairBound.Twins.err x

variable {G N c : ℤ} {x : Point}

lemma Pad.main (a : Pad G N c x) : G ∣ rest c x :=
  dvd_add a.error (dvd_mul_of_dvd_left (a.high.trans (pow_dvd_pow_of_dvd a.slope 2)) _)

lemma Pad.tail (a : Pad G N c x) : N ∣ last c x :=
  dvd_add (a.low.trans a.main)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right a.slope _) _) _)

def factors4 (G N : ℤ) : Fin 4 → ℤ := ![1,N,G,N^2]
def factors6 (G N : ℤ) : Fin 6 → ℤ := ![1,N,N^2,G,N*G,N^3]

lemma Pad.each4 (a : Pad G N c x) (j : Fin 4) : factors4 G N j ∣ centered4 c x j := by
  fin_cases j
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left a.slope _
  · change G ∣ centered4 c x 2
    apply (a.unit.pow_left.of_isCoprime_of_dvd_left a.high).dvd_of_dvd_mul_left
    rw [id4a]
    exact a.main
  change N^2 ∣ centered4 c x 3
  apply (a.unit.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [id4b,sq]
  exact mul_dvd_mul a.slope a.tail

lemma Pad.each6 (a : Pad G N c x) (j : Fin 6) : factors6 G N j ∣ centered6 c x j := by
  fin_cases j
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a.slope _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd a.slope 2) _
  · exact a.error
  · change N*G ∣ centered6 c x 4
    apply (a.unit.mul_left (a.unit.pow_left.of_isCoprime_of_dvd_left a.high)).dvd_of_dvd_mul_left
    rw [id6a]
    exact mul_dvd_mul a.slope a.main
  change N^3 ∣ centered6 c x 5
  apply (a.unit.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [id6b,pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd a.slope 2) a.tail

lemma columns_dvd {κ : Type} [DecidableEq κ] [Fintype κ] (f : κ → ℤ) (A W : Matrix κ κ ℤ)
    (one : W.det = 1) (columns : ∀ i j, f j ∣ (A*W) i j) : (∏ j, f j) ∣ A.det := by
  choose u hu using columns
  have e : A*W = Matrix.of fun i j => f j*Matrix.of u i j :=
    Matrix.ext (fun i j => hu i j)
  have g := congrArg Matrix.det e
  rw [det_mul,one,mul_one,det_mul_row f (Matrix.of u)] at g
  exact ⟨_,g⟩

lemma local4 {p : Fin 4 → Point} (a : ∀ i, Pad G N c (p i)) :
    G*N^3 ∣ (Matrix.of fun i => row4 (p i)).det := by
  have e : ∏ j, factors4 G N j = G*N^3 := by simp [factors4,Fin.prod_univ_succ]; ring
  rw [← e]
  apply columns_dvd _ _ _ (det4 c)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns4 c (p i) j).symm ▸ (a i).each4 j

lemma local6 {p : Fin 6 → Point} (a : ∀ i, Pad G N c (p i)) :
    G^2*N^7 ∣ (Matrix.of fun i => row6 (p i)).det := by
  have e : ∏ j, factors6 G N j = G^2*N^7 := by simp [factors6,Fin.prod_univ_succ]; ring
  rw [← e]
  apply columns_dvd _ _ _ (det6 c)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns6 c (p i) j).symm ▸ (a i).each6 j

end PairBound.Mixed

-- MixedReal.lean
/-! At the real place the offset is allowed to have size G R.
G is recovered as divisibility at the other place. -/
namespace PairBound.Mixed
open Twins

structure Narrow (G R X H M : ℕ) (c : ℤ) (p : Point) : Prop where
  rp : 0 < R
  hp : 0 < H
  low : G*M ≤ X
  high : X ≤ G*M^2
  vp : H ≤ p.v.natAbs
  vq : p.v.natAbs ≤ R*H
  sx : p.s.natAbs ≤ X
  close : (delta c p).natAbs ≤ p.v.natAbs
  l : c.natAbs ≤ M*R
  error : (PairBound.Twins.err p).natAbs ≤ R*((M*H)^2*G)

variable {G R H X M : ℕ} {c : ℤ} {p : Point}

lemma Narrow.delta_bound (n : Narrow G R X H M c p) :
    (delta c p).natAbs ≤ R*H := n.close.trans n.vq

lemma Narrow.rest_bound (n : Narrow G R X H M c p) :
    (rest c p).natAbs ≤ 2*R^2*H^2*M^2*G := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_pow]
  apply (Nat.add_le_add n.error (Nat.mul_le_mul
    (Nat.pow_le_pow_left n.delta_bound 2) (n.sx.trans n.high))).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)) _).trans
  exact le_of_eq (by ring)

lemma Narrow.last_bound (n : Narrow G R X H M c p) :
    (last c p).natAbs ≤ 4*R^3*H^2*M*X := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide]
  have l : 2*R^2*H^2*M^2*G ≤ 2*R^3*H^2*(M*X) :=
    calc
      _ = 2*R^2*H^2*(M*(G*M)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right rp (by decide)))) (Nat.mul_le_mul_left _ n.low)
  apply (Nat.add_le_add (n.rest_bound.trans l) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ n.l)
      n.delta_bound) n.vq) n.sx)).trans
  exact le_of_eq (by ring)

lemma Narrow.fourA (n : Narrow G R X H M c p) :
    (centered4 c p 2).natAbs ≤ 2*R^2*H*M^2*G := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  rw [← Int.natAbs_mul,id4a]
  exact n.rest_bound.trans_eq (by ring)

lemma Narrow.fourB (n : Narrow G R X H M c p) :
    (centered4 c p 3).natAbs ≤ 4*R^3*H*M*X := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← mul_assoc,← sq,← Int.natAbs_pow,← Int.natAbs_mul,id4b,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close (n.last_bound.trans_eq (by ring))

lemma Narrow.sixA (n : Narrow G R X H M c p) :
    (centered6 c p 4).natAbs ≤ 2*R^2*H^2*M^2*G := by
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← Int.natAbs_mul,id6a,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close n.rest_bound

lemma Narrow.sixB (n : Narrow G R X H M c p) :
    (centered6 c p 5).natAbs ≤ 4*R^3*H^2*M*X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n.hp.trans_le n.vp) (n:=2))
  rw [← Int.natAbs_pow,← Int.natAbs_mul,id6b,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left n.close 2) n.last_bound

open Finset Matrix

def cost4 (G R X H M : ℕ) : Fin 4 → ℕ :=
  ![R*H*X,R*H*X,2*R^2*H*M^2*G,4*R^3*H*M*X]

def cost6 (G R X H M : ℕ) : Fin 6 → ℕ :=
  ![(R*H)^2*X,(R*H)^2*X,(R*H)^2*X,R*((M*H)^2*G),2*R^2*H^2*M^2*G,4*R^3*H^2*M*X]

lemma Narrow.each4 (n : Narrow G R X H M c p) (j : Fin 4) :
    (centered4 c p j).natAbs ≤ cost4 G R X H M j := by
  fin_cases j
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.vq n.sx
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.delta_bound n.sx
  · exact n.fourA
  exact n.fourB

lemma Narrow.each6 (n : Narrow G R X H M c p) (j : Fin 6) :
    (centered6 c p j).natAbs ≤ cost6 G R X H M j := by
  fin_cases j
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.vq 2) n.sx
  · simpa [centered6,cost6,sq,Int.natAbs_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul n.delta_bound n.vq) n.sx
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.delta_bound 2) n.sx
  · exact n.error
  · exact n.sixA
  exact n.sixB

theorem centered_bound4 (q : Fin 4 → Point) (small : ∀ i, Narrow G R X H M c (q i)) :
    (Matrix.of (fun i => centered4 c (q i))).det.natAbs ≤ 192*R^7*H^4*M^3*X^3*G := by
  apply (nat_bound _ (cost4 G R X H M) (fun i => (small i).each4)).trans_eq
  simp [cost4,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem centered_bound6 (q : Fin 6 → Point) (small : ∀ i, Narrow G R X H M c (q i)) :
    (Matrix.of (fun i => centered6 c (q i))).det.natAbs ≤ 5760*R^12*H^12*M^5*X^4*G^2 := by
  apply (nat_bound _ (cost6 G R X H M) (fun i => (small i).each6)).trans_eq
  simp [cost6,Fin.prod_univ_succ,Nat.factorial]
  ring

end PairBound.Mixed

-- MixedZero.lean
/-! Mixed determinant criterion. Only the product of the two
resolutions enters the final cost, exactly as in the real argument. -/
namespace PairBound.Mixed
open Twins Finset Matrix

variable {G N D E R X A : ℕ} {c b : ℤ}

theorem vanish6 {p : Fin 6 → Point}
    (s : ∀ i, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7) :
    (Matrix.of (fun i => row6 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound6 _ s
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 5760*R^12*H^12*A^5*X^4*G^2 < (A*H)^12*(G^2*N^7) := by
    calc
      _ = 5760*R^12*X^4*(H^12*A^5*G^2) := by ring
      _ < (A*N)^7*(H^12*A^5*G^2) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local6 t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular6 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7) : ShortKernel.singular S (row6 ∘ p) := by
  intro B h
  choose f hf he using h
  have e : B = Matrix.of fun i => row6 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap u

theorem vanish4 {p : Fin 4 → Point}
    (s : ∀ i, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3) :
    (Matrix.of (fun i => row4 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound4 _ s
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 192*R^7*H^4*A^3*X^3*G < (A*H)^6*(G*N^3) := by
    calc
      _ = 192*R^7*X^3*(H^4*A^3*G) := by ring
      _ < (D*E)^2*(A*N)^3*(H^4*A^3*G) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local4 t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular4 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3) : ShortKernel.singular S (row4 ∘ p) := by
  intro B h
  choose f hf he using h
  have e : B = Matrix.of fun i => row4 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap u

end PairBound.Mixed

-- MixedClip.lean
/-! Recover a small residual intercept. The scale of this intercept
is a divisor of N. The following lemmas work for any modulus. -/
namespace PairBound.Mixed
open Twins

variable {N W g : ℕ} {k t a b z h v : ℤ}

lemma clip (np : 0 < N) (kn : k ≠ 0) (dv : (N:ℤ) ∣ k*t)
    (le : (k*t).natAbs ≤ N*W) :
    ∃ g : ℕ, g ∣ N ∧ ∃ u : ℤ, t = g*u ∧ u.natAbs ≤ W := by
  let d := N.gcd k.natAbs
  have dp : 0 < d := Nat.gcd_pos_of_pos_left k.natAbs np
  have dn : d ∣ N := Nat.gcd_dvd_left ..
  have dk : d ∣ k.natAbs := Nat.gcd_dvd_right ..
  let g := N/d
  have en : g*d = N := Nat.div_mul_cancel dn
  have ek : k.natAbs/d*d = k.natAbs := Nat.div_mul_cancel dk
  have gn : g ∣ N := ⟨d,en.symm⟩
  have cop : Nat.Coprime g (k.natAbs/d) := Nat.coprime_div_gcd_div_gcd dp
  have dv' := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast,Int.natAbs_mul] at dv'
  have gt : g ∣ t.natAbs := by
    apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right dp
    rw [en,mul_right_comm,ek]
    exact dv'
  obtain ⟨u,e⟩ : (g:ℤ) ∣ t :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact gt)
  refine ⟨g,gn,u,e,?_⟩
  rw [e,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at le
  apply Nat.le_of_mul_le_mul_left _ np
  calc
    _ = d*(g*u.natAbs) := by rw [← en];ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Int.natAbs_pos.mpr kn) dk)).trans le

lemma units (c : IsCoprime a b) (u : IsCoprime (g:ℤ) z) (w : IsCoprime (g:ℤ) v)
    (l : b*z-a*v = t) (d : (g:ℤ) ∣ t) : IsCoprime (g:ℤ) a ∧ IsCoprime (g:ℤ) b := by
  obtain ⟨m,n,e⟩ := c
  obtain ⟨i,j,f⟩ := u
  obtain ⟨r,s,p⟩ := w
  obtain ⟨q,dq⟩ := d
  constructor
  · refine ⟨i+n*j*q,j*(m*z+n*v),?_⟩
    linear_combination f + (j*z)*e - n*j*l - n*j*dq
  refine ⟨r-m*s*q,s*(n*v+m*z),?_⟩
  linear_combination p + (s*v)*e + m*s*l + m*s*dq

lemma recover {d L P : ℤ} (u : IsCoprime d z) (a : d ∣ L+2*z)
    (b : d^3 ∣ P*L) : d^3 ∣ 8*P := by
  apply (u.pow_left.pow_right (n:=3)).dvd_of_dvd_mul_right
  have e : 8*P*z^3 = P*(L+2*z)^3 - P*L*(L^2+6*L*z+12*z^2) := by ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a 3) _) (dvd_mul_of_dvd_left b _)

end PairBound.Mixed

-- MixedLink.lean
/-! The divisor g absorbs the common part of the modulus and
the intercept. This leaves only W possible positive quotients. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {D E R X W N g : ℕ} {x y : Point} {a b t k u h : ℤ}

structure UnitPair (N : ℕ) (x : Point) : Prop where
  fst : IsCoprime (N:ℤ) x.u
  snd : IsCoprime (N:ℤ) x.v

structure Link (D E R X W N g : ℕ) (x y : Point) (a b t k u : ℤ) : Prop where
  rx : Range D E R X x
  ry : Range D E R X y
  dir : Direction D E R a b
  l : b*x.u-a*x.v = t
  m : b*y.u-a*y.v = t
  tn : t ≠ 0
  kn : k ≠ 0
  ak : a*k = y.u-x.u
  bk : b*k = y.v-x.v
  gn : g ∣ N
  et : t = g*u
  tw : u.natAbs ≤ W
  ux : UnitPair g x
  uy : UnitPair g y
  ua : IsCoprime (g:ℤ) a
  ub : IsCoprime (g:ℤ) b

lemma UnitPair.sub (e : UnitPair N x) (d : g ∣ N) : UnitPair g x :=
  ⟨e.fst.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr d),
   e.snd.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr d)⟩

lemma linked (rx : Range D E R X x) (ry : Range D E R X y)
    (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) (tn : t ≠ 0) (np : 0 < N)
    (xx : UnitPair N x) (yy : UnitPair N y) (dv : (N:ℤ) ∣ Twins.cross x y)
    (ww : (Twins.cross x y).natAbs ≤ N*W) (td : 4*W ≤ D) (te : 4*W ≤ E) :
    ∃ g k u, Link D E R X W N g x y a b t k u := by
  obtain ⟨k,kn,e,f,p⟩ := parallel cop l m ne
  rw [← p] at dv ww
  obtain ⟨g,gn,u,et,tw⟩ := clip np kn dv ww
  have ux := xx.sub gn
  have uy := yy.sub gn
  obtain ⟨ua,ub⟩ := units cop ux.fst ux.snd l ⟨u,et⟩
  have un : u ≠ 0 := fun z => tn (by rw [et,z,mul_zero])
  have up := Int.natAbs_pos.mpr un
  refine ⟨g,k,u,rx,ry,⟨?_,?_,cop,?_,?_⟩,l,m,tn,kn,e,f,gn,et,tw,ux,uy,ua,ub⟩
  · intro z
    rw [z,zero_mul,sub_zero,et] at l
    have w := Int.natAbs_le_of_dvd_ne_zero (ux.fst.symm.dvd_of_dvd_mul_left
      (show x.u ∣ (g:ℤ)*u from l ▸ dvd_mul_left ..)) un
    have := rx.du
    omega
  · intro z
    rw [z,zero_mul,zero_sub,et] at l
    have w := Int.natAbs_le_of_dvd_ne_zero (ux.snd.symm.dvd_of_dvd_mul_left
      (show x.v ∣ (g:ℤ)*u by rw [← l];exact dvd_neg.mpr (dvd_mul_left ..))) un
    have := rx.ev
    omega
  · have d : a.natAbs ≤ (y.u-x.u).natAbs := by
      rw [← e,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
    have := rx.up
    have := ry.up
    have := rx.ud
    have := ry.ud
    omega
  have d : b.natAbs ≤ (y.v-x.v).natAbs := by
    rw [← f,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
  have := rx.vp
  have := ry.vp
  have := rx.ve
  have := ry.ve
  omega

lemma Link.cubic (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) : t.natAbs^3 ≤ 8*h.natAbs*W^3 := by
  have d : (g:ℤ) ∣ t := ⟨u,q.et⟩
  have p := recover (q.ub.mul_right q.ux.fst) (P:=h*b^2) (L:=3*t-2*b*x.u)
    (by rw [← mul_assoc 2,sub_add_cancel]; exact dvd_mul_of_dvd_right d _)
    (by rw [← l];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
  rw [← mul_assoc] at p
  have v := Int.natAbs_le_of_dvd_ne_zero ((q.ub.pow_left.pow_right).dvd_of_dvd_mul_right p)
    (mul_ne_zero (by decide : (8:ℤ) ≠ 0) hn)
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at v
  rw [q.et,Int.natAbs_mul,Int.natAbs_natCast,mul_pow]
  exact Nat.mul_le_mul v (Nat.pow_le_pow_left q.tw _)

lemma Link.quartic (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v) :
    t.natAbs^3 ≤ 8*h.natAbs*k.natAbs*W^3 := by
  have d : (g:ℤ) ∣ t := ⟨u,q.et⟩
  let L := t*(x.v+y.v)-2*a*x.v*y.v
  have e : t^3*pairDiff x.s y.s x.v y.v = h*k*b^3*L := by
    rw [l,divided,← q.bk];unfold L;ring
  have p := recover ((q.ua.mul_right q.ux.snd).mul_right q.uy.snd) (P:=h*k*b^3) (L:=L)
    (by unfold L; rw [← mul_assoc 2,← mul_assoc 2,sub_add_cancel];exact dvd_mul_of_dvd_left d _)
    (by rw [← e];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
  rw [← mul_assoc,← mul_assoc] at p
  have v := Int.natAbs_le_of_dvd_ne_zero ((q.ub.pow_left.pow_right).dvd_of_dvd_mul_right p)
    (mul_ne_zero (mul_ne_zero (by decide : (8:ℤ) ≠ 0) hn) q.kn)
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul] at v
  rw [q.et,Int.natAbs_mul,Int.natAbs_natCast,mul_pow]
  exact Nat.mul_le_mul v (Nat.pow_le_pow_left q.tw _)

end PairBound.Mixed

-- MixedSize.lean
/-! Size from two independent real inequalities. A large intercept
can cancel the main term in one of them, but not in both. -/
namespace PairBound.Mixed

variable {B A R U V H P m Z : ℕ}

lemma combine (rp : 16 ≤ R) (sm : m ≤ 3)
    (one : B*P ≤ U + 4*R^2*(A*P)) (two : B*P ≤ 4*R*(U+V))
    (bu : B^m*U ≤ H) (av : A^m*V ≤ H) :
    B^(m+1)*P ≤ R^11*H := by
  have pos : 0 < R := by omega
  by_cases e : B ≤ 8*R^2*A
  · have w : B^m*V ≤ R^9*H := by
      have p : (8*R^2)^m ≤ R^9 := by
        apply (Nat.pow_le_pow_right (by positivity : 0 < 8*R^2) sm).trans
        calc
          _ ≤ (R*R^2)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
          _ = _ := by ring
      apply (Nat.mul_le_mul_right V (Nat.pow_le_pow_left e m)).trans
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul p av
    have z : B^m*(U+V) ≤ 2*(R^9*H) := by
      rw [mul_add,two_mul]
      exact Nat.add_le_add (bu.trans (Nat.le_mul_of_pos_left _ (by positivity))) w
    calc
      _ = B^m*(B*P) := by ring
      _ ≤ B^m*(4*R*(U+V)) := Nat.mul_le_mul_left _ two
      _ = 4*R*(B^m*(U+V)) := by ring
      _ ≤ 4*R*(2*(R^9*H)) := Nat.mul_le_mul_left _ z
      _ = 8*(R^10*H) := by ring
      _ ≤ R*(R^10*H) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have z : 2*(4*R^2*(A*P)) ≤ B*P := by
    convert Nat.mul_le_mul_right P (le_of_not_ge e) using 1
    ring
  have w : B*P ≤ 2*U := by omega
  calc
    _ = B^m*(B*P) := by ring
    _ ≤ B^m*(2*U) := Nat.mul_le_mul_left _ w
    _ = 2*(B^m*U) := by ring
    _ ≤ R^11*H := Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by decide : 11 ≠ 0) R)) bu

lemma product (mp : 0 < m) (u : A^m ≤ H) (v : B^m ≤ H) (cap : H^2 ≤ Z^m) :
    A*B ≤ Z := by
  apply (Nat.pow_le_pow_iff_left mp.ne').mp
  rw [mul_pow]
  exact (Nat.mul_le_mul u v).trans (by rw [← sq];exact cap)

end PairBound.Mixed

-- MixedCubic.lean
/-! The two cubic brackets are (z−3w) and (w−3z). Eliminate w
if the first one is small relative to z. -/
namespace PairBound.Mixed
open Twins

variable {D E R X W N g Z H A B : ℕ} {x y : Point} {a b t k u h z w : ℤ}

lemma cubic_trap (rp : 16 ≤ R) (lo : B ≤ z.natAbs) (hi : w.natAbs ≤ R*A)
    (l : B^2*(z-3*w).natAbs ≤ H) (r : A^2*(w-3*z).natAbs ≤ H) :
    B^3 ≤ R^11*H := by
  have one : B*1 ≤ (z-3*w).natAbs + 4*R^2*(A*1) := by
    simp only [mul_one]
    apply lo.trans
    have p := Int.natAbs_add_le (z-3*w) (3*w)
    rw [sub_add_cancel,Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide] at p
    apply p.trans
    rw [mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul (by decide)
      (hi.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) R)))) _
  have two : B*1 ≤ 4*R*((z-3*w).natAbs+(w-3*z).natAbs) := by
    have r' := Int.natAbs_add_le (z-3*w) (3*(w-3*z))
    rw [show z-3*w+3*(w-3*z) = -8*z by ring,Int.natAbs_mul,Int.natAbs_mul,
      show (3:ℤ).natAbs = 3 by decide,show (-8:ℤ).natAbs = 8 by decide] at r'
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ 4*R))
    omega
  simpa using combine rp (by decide) one two l r

lemma cube_leg {s f : ℤ} (hn : h ≠ 0) (ct : t.natAbs^3 ≤ 8*h.natAbs*W^3)
    (ds : D^2*s.natAbs ≤ X) (eq : t^3*s = h*b^2*f) :
    (b.natAbs*D)^2*f.natAbs ≤ 8*W^3*X := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at e
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hn)
  calc
    _ = D^2*(h.natAbs*b.natAbs^2*f.natAbs) := by ring
    _ = t.natAbs^3*(D^2*s.natAbs) := by rw [← e];ring
    _ ≤ 8*h.natAbs*W^3*X := Nat.mul_le_mul ct ds
    _ = _ := by ring

lemma Link.cubic_product (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) (m : t^3*x.r = h*a^2*(a*x.v-3*b*x.u))
    (cost : (R^12*W^3*X)^2 ≤ (Z*(D*E))^3) : (a*b).natAbs ≤ Z := by
  have ct := q.cubic hn l
  rw [show 3*t-2*b*x.u = b*x.u-3*(a*x.v) by rw [← q.l];ring] at l
  rw [mul_assoc 3] at m
  have ba := cube_leg hn ct q.rx.ds l
  have ab := cube_leg hn ct q.rx.er m
  have lo : b.natAbs*D ≤ (b*x.u).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.du
  have hi : (b*x.u).natAbs ≤ R*(b.natAbs*D) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ud).trans_eq (by ring)
  have lo' : a.natAbs*E ≤ (a*x.v).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.ev
  have hi' : (a*x.v).natAbs ≤ R*(a.natAbs*E) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ve).trans_eq (by ring)
  have s : R^11*(8*W^3*X) ≤ R^12*W^3*X := by
    apply le_trans _ (le_of_eq (by ring : R^11*(R*W^3*X) = R^12*W^3*X))
    gcongr;omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
  rw [Int.natAbs_mul]
  convert product (by decide : 0 < 3) ((cubic_trap rp lo' hi ab ba).trans s)
    ((cubic_trap rp lo hi' ba ab).trans s) cost using 1
  ring

end PairBound.Mixed

-- MixedTrap.lean
/-! Quartic elimination in real size, without a hypothesis on
the size of the intercept. -/
namespace PairBound.Mixed
open Twins

def bracket (z w r s : ℤ) := z*(r+s)-w*(r+3*s)

variable {D E R H A B : ℕ} {z w r s q p : ℤ}
structure Scale (D R : ℕ) (q p : ℤ) : Prop where
  qp : 0 < q
  pp : 0 < p
  lo : D ≤ q.natAbs
  lp : D ≤ p.natAbs
  hi : q.natAbs ≤ R*D
  hp : p.natAbs ≤ R*D

lemma Scale.sum (c : Scale D R q p) : D ≤ (q+p).natAbs ∧
    (q+p).natAbs ≤ 4*R*D ∧ (q+3*p).natAbs ≤ 4*R*D := by
  obtain ⟨a,b,d,_,u,v⟩ := c
  rw [mul_assoc]
  omega

lemma Scale.elim (d : Scale D R q p) (e : Scale E R r s) :
    D*E ≤ (2*q*s + 2*r*p + 8*p*s).natAbs := by
  have t : q.natAbs*s.natAbs ≤ (2*q*s+2*r*p+8*p*s).natAbs := by
    have qp := d.qp
    have pp := d.pp
    have rp := e.qp
    have sp := e.pp
    rw [← Int.natAbs_mul,mul_assoc 2,mul_assoc 2 r,mul_assoc 8]
    have h : 0 < q*s := by positivity
    have i : 0 < r*p := by positivity
    have j : 0 < p*s := by positivity
    omega
  exact (Nat.mul_le_mul d.lo e.lp).trans t

lemma quartic_trap (rp : 16 ≤ R) (lo : B ≤ z.natAbs) (hi : w.natAbs ≤ R*A)
    (d : Scale D R q p) (e : Scale E R r s)
    (l : B^3*(D*(bracket z w r s).natAbs) ≤ H)
    (m : A^3*(E*(bracket w z q p).natAbs) ≤ H) :
    B^4*(D*E) ≤ R^11*H := by
  apply combine rp (by decide) _ _ l m
  · have h := Int.natAbs_add_le (bracket z w r s) (w*(r+3*s))
    rw [bracket,sub_add_cancel,Int.natAbs_mul,Int.natAbs_mul] at h
    have j := ((Nat.mul_le_mul lo e.sum.1).trans h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul hi e.sum.2.2) _)
    apply le_trans (b:=D*(B*E)) (by exact le_of_eq (by ring))
    apply (Nat.mul_le_mul_left D j).trans_eq
    unfold bracket; ring
  have h := Int.natAbs_add_le (bracket z w r s*(q+p)) (bracket w z q p*(r+3*s))
  rw [show bracket z w r s*(q+p)+bracket w z q p*(r+3*s) =
    -z*(2*q*s+2*r*p+8*p*s) by unfold bracket;ring,Int.natAbs_mul,Int.natAbs_neg,
    Int.natAbs_mul,Int.natAbs_mul] at h
  apply ((Nat.mul_le_mul lo (d.elim e)).trans h).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ d.sum.2.1) (Nat.mul_le_mul_left _ e.sum.2.2)).trans_eq
  ring

end PairBound.Mixed

-- MixedQuartic.lean
/-! A uniform product estimate for two points on a pure quartic
level, allowing an arbitrarily large common divisor of the shifts. -/
namespace PairBound.Mixed
open Twins

variable {D E R X W N g Z : ℕ} {x y : Point} {a b t k u h : ℤ}

lemma quartic_leg {p q r s f : ℤ} (hn : h ≠ 0) (kn : k ≠ 0)
    (ct : t.natAbs^3 ≤ 8*h.natAbs*k.natAbs*W^3)
    (ds : D^2*p.natAbs ≤ X) (dt : D^2*q.natAbs ≤ X)
    (rs : Scale E R r s) (eq : t^3*pairDiff p q r s = h*k*b^3*f) :
    (b.natAbs*D)^3*(D*f.natAbs) ≤ 16*R^2*W^3*X*(D*E)^2 := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at e
  have z : D^2*(pairDiff p q r s).natAbs ≤ X*(R*E)^2 + X*(R*E)^2 := by
    apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow,mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul ds (Nat.pow_le_pow_left rs.hp 2))
      (Nat.mul_le_mul dt (Nat.pow_le_pow_left rs.hi 2))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Int.natAbs_pos.mpr hn) (Int.natAbs_pos.mpr kn))
  calc
    _ = D^4*(h.natAbs*k.natAbs*b.natAbs^3*f.natAbs) := by ring
    _ = D^2*(t.natAbs^3*(D^2*(pairDiff p q r s).natAbs)) := by rw [← e];ring
    _ ≤ D^2*(8*h.natAbs*k.natAbs*W^3*(X*(R*E)^2 + X*(R*E)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ct z)
    _ = _ := by ring

lemma Link.quartic_product (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v)
    (m : (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u)
    (cost : R^14*W^3*X ≤ Z^2*(D*E)) : (a*b).natAbs ≤ Z := by
  have ct := q.quartic hn l
  have d : Scale D R x.u y.u := ⟨q.rx.up,q.ry.up,q.rx.du,q.ry.du,q.rx.ud,q.ry.ud⟩
  have e : Scale E R x.v y.v := ⟨q.rx.vp,q.ry.vp,q.rx.ev,q.ry.ev,q.rx.ve,q.ry.ve⟩
  have ba := quartic_leg hn q.kn ct q.rx.ds q.ry.ds e (b:=b)
    (f:=bracket (b*x.u) (a*x.v) x.v y.v)
    (by rw [l,divided,← q.bk,← q.l];unfold bracket;ring)
  have ab := quartic_leg (neg_ne_zero.mpr hn) q.kn (t:=-t) (W:=W)
    (by rw [Int.natAbs_neg,Int.natAbs_neg];exact ct) q.rx.er q.ry.er d (b:=a)
    (f:=bracket (a*x.v) (b*x.u) x.u y.u)
    (by rw [m,divided,← q.ak,← q.l];unfold bracket;ring)
  rw [mul_comm E D] at ab
  have lo : b.natAbs*D ≤ (b*x.u).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.du
  have hi : (b*x.u).natAbs ≤ R*(b.natAbs*D) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ud).trans_eq (by ring)
  have lo' : a.natAbs*E ≤ (a*x.v).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.ev
  have hi' : (a*x.v).natAbs ≤ R*(a.natAbs*E) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ve).trans_eq (by ring)
  have s {B : ℕ} (j : B^4*(D*E) ≤ R^11*(16*R^2*W^3*X*(D*E)^2)) :
      B^4 ≤ (Z*(D*E))^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
    apply j.trans
    calc
      _ ≤ R^11*(R*R^2*W^3*X*(D*E)^2) := by gcongr
      _ = R^14*W^3*X*(D*E)^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ cost).trans_eq (by ring)
  have i := quartic_trap rp lo hi' d e ba ab
  have j := quartic_trap rp lo' hi e d ab ba
  rw [mul_comm E D] at j
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
  rw [Int.natAbs_mul]
  convert product (Z:=Z*(D*E)) (by decide : 0 < 4) (s j) (s i) (by exact le_of_eq (by ring)) using 1
  ring

end PairBound.Mixed

-- MixedPrune.lean
/-! Remove pure levels which contain three or more points. A single
exceptional set covers all possible choices of the auxiliary graph. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A B F : Fn}

variable {W N : ℕ}

structure Close (p : ι → Point) (S : Finset ι) (D E R X W N : ℕ) : Prop where
  inj : Set.InjOn (xy ∘ p) ↑S
  ar : ∀ i ∈ S, Range D E R X (p i)
  np : 0 < N
  units : ∀ i ∈ S, UnitPair N (p i)
  div : ∀ i ∈ S, ∀ j ∈ S, (N:ℤ) ∣ Twins.cross (p i) (p j)
  near : ∀ i ∈ S, ∀ j ∈ S, (Twins.cross (p i) (p j)).natAbs ≤ N*W
  td : 4*W ≤ D
  te : 4*W ≤ E

lemma pure_link (r : Close p S D E R X W N) (sub : T ⊆ S) (np : 0 < n)
    (kn : K ≠ 0) (pure : Pure n F K) (lev : ∀ i ∈ T, F (xy (p i)) = K)
    (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ a b t : ℤ, ∃ g k u,
      Link D E R X W N g (p i) (p j) a b t k u ∧ constantLine F n K (a,b) t := by
  obtain ⟨v,w,vn,wn,e⟩ := pure
  obtain ⟨i,hi,j,hj,ne,same⟩ := line_direction p (v:=v) (t:=w) e kn np lev many
  let d := content v
  let u := divideBy d v
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => vn (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨cp,tn,eq⟩ := normalize_line np kn (lev i hi) vn wn e
  have m (z) : wedge v z = d * wedge u z := by
    calc
      _ = wedge (mulBy d u) z := by rw [show mulBy d u = v from inflate rfl]
      _ = _ := by simp only [wedge,mulBy]; ring
  rw [m,m] at same
  have same' := mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) same.symm
  have e1 := sub hi
  have e2 := sub hj
  obtain ⟨g,k,v,w⟩ := linked (r.ar i e1) (r.ar j e2) cp rfl same'
    (fun e => ne (r.inj e1 e2 e)) tn r.np (r.units i e1) (r.units j e2)
    (r.div i e1 j e2) (r.near i e1 j e2) r.td r.te
  exact ⟨i,hi,j,hj,u.1,u.2,_,g,k,v,w,eq⟩

noncomputable def intercept (N W : ℕ) (_m : ℕ) : Finset ℤ :=
  (N.divisors ×ˢ intercept4 W 0).image (fun p => (p.1:ℤ)*p.2)

lemma intercept_card {m : ℕ} (cap : N.divisors.card ≤ R) :
    (intercept N W m).card ≤ R*(2*W+1) := by
  apply card_image_le.trans
  rw [card_product,intercept4,Int.card_Icc]
  exact Nat.mul_le_mul cap (by omega)

theorem prune3 (r : Close p S D E R X W N) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : (R^12*W^3*X)^2 ≤ (Z*(D*E))^3)
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept3 h)) : regular3 p S := by
  intro f U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,_,_,a,b,t,g,v,w,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 3) kn pure lev many
  have eqi := eq i (us (tu hi))
  obtain ⟨l,j⟩ := cubic_eval kn e (m i (tu hi)) eqi (lev i hi) q.l
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.cubic_product hn rp dp ep l j cost,?_,q.l⟩
  have k := onlist (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0)
    (pow_ne_zero 2 hn)) q.dir.an) q.dir.bn) (cubic_intercept q.dir.cop eqi q.l l j)
  rw [mul_assoc (2*h^2) a b,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at k
  exact k

theorem prune4 (r : Close p S D E R X W N) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : R^14*W^3*X ≤ Z^2*(D*E))
    (clean : ∀ i ∈ S, ¬ Bad (p i) D E R Z (intercept N W)) : regular4 p S := by
  intro f g U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,j,hj,a,b,t,g,v,w,q,e⟩ := pure_link r (tu.trans us) (by decide : 0 < 4) kn pure lev many
  obtain ⟨l,u⟩ := quartic_pair q.tn kn e (m i (tu hi)) (m j (tu hj))
    (eq i (us (tu hi))) (eq j (us (tu hj))) (lev i hi) (lev j hj) q.l q.m
  apply clean i (us (tu hi))
  refine ⟨a,b,t,q.dir,q.quartic_product hn rp dp ep l u cost,?_,q.l⟩
  refine mem_image.mpr ⟨(g,w),mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨q.gn,r.np.ne'⟩,mem_Icc.mpr ?_⟩,q.et.symm⟩
  have := q.tw
  omega

end PairBound.Mixed

-- MixedDivide.lean
/-! Integer slope bins. All changes of scale are exact. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A B F : Fn}

def index (x : Point) := x.u.natAbs / x.v.natAbs
def cell (D E M : ℕ) (x : Point) := index (rescale D E M x)

variable {x y : Point} {c : ℤ} {W G N : ℕ}

lemma narrow (r : Range D E R X x) (rp : 0 < R) (hp : 0 < D*E) (lo : G*M ≤ X)
    (hi : X ≤ G*M^2) (eq : eqn false x = h) (hr : h.natAbs ≤ R*G) :
    Narrow G R X (D*E) M (cell D E M x) (rescale D E M x) := by
  let w := rescale D E M x
  have low : D*E ≤ w.v.natAbs := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ r.ev
  have high : w.v.natAbs ≤ R*(D*E) := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left D r.ve).trans_eq (by ring)
  have dp := Nat.pos_of_mul_pos_right hp
  have up := r.up
  have vp := r.vp
  refine ⟨rp,hp,lo,hi,low,high,?_,del_bound ?_ ?_,?_,?_⟩
  · simpa only [rescale,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using r.ds
  · simp only [rescale]; positivity
  · simp only [rescale]; positivity
  · rw [Int.natAbs_natCast]
    change w.u.natAbs / w.v.natAbs ≤ _
    apply le_of_mul_le_mul_right _ (hp.trans_le low)
    apply (Nat.div_mul_le_self ..).trans
    apply le_trans _ (Nat.mul_le_mul_left (M*R) low)
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ r.ud).trans_eq (by ring)
  have e : PairBound.Twins.err (rescale D E M x) = -h * (↑(M*(D*E)):ℤ)^2 := by
    rw [← eq]
    simp only [eqn,Bool.false_eq_true,ite_false,rescale,PairBound.Twins.err,Nat.cast_mul]
    ring
  rw [e,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_right _ hr).trans_eq (by ring)

lemma close_cross (a : Narrow G R X (D*E) M c (rescale D E M x))
    (b : Narrow G R X (D*E) M c (rescale D E M y))
    (size : 2*R^2*(D*E) ≤ M*W) (mp : 0 < M) :
    (Twins.cross x y).natAbs ≤ W := by
  let u := rescale D E M x
  let v := rescale D E M y
  have e : (↑(M*(D*E)):ℤ)*Twins.cross x y = delta c u*v.v-delta c v*u.v := by
    simp only [u,v,delta,rescale,Nat.cast_mul,Twins.cross]
    ring
  have d := a.hp
  apply le_of_mul_le_mul_left _ (Nat.mul_pos mp d)
  rw [← Int.natAbs_natCast (M*(D*E)),← Int.natAbs_mul,e,Int.natAbs_natCast]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul a.delta_bound b.vq)
    (Nat.mul_le_mul b.delta_bound a.vq)).trans
  calc
    _ = 2*R^2*(D*E)*(D*E) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ size).trans_eq (by ring)


lemma local_center (np : 0 < N) (e : UnitPair N x) :
    ∃ c : ℕ, c < N ∧ (N:ℤ) ∣ delta c x := by
  obtain ⟨a,b,u⟩ := e.snd
  let z := x.u*b
  have pos : 0 < (N:ℤ) := by positivity
  have l := Int.emod_nonneg z pos.ne'
  have k := Int.emod_lt_of_pos z pos
  refine ⟨(z%N).toNat,by omega,?_⟩
  rw [delta,Int.toNat_of_nonneg l]
  refine ⟨x.u*a + (z/N)*x.v,?_⟩
  have j := Int.emod_add_mul_ediv z N
  unfold z at *
  linear_combination -x.u*u - x.v*j

lemma pad (lo : N ∣ G) (hi : G ∣ N^2) (eq : eqn false x = h) (d : (G:ℤ) ∣ h)
    (u : UnitPair N x) (e : (N:ℤ) ∣ delta c x) : Pad G N c x := by
  refine ⟨Int.natCast_dvd_natCast.mpr lo,by exact_mod_cast hi,u.snd,e,?_⟩
  have f : PairBound.Twins.err x = -h := by rw [← eq];simp [eqn,PairBound.Twins.err]
  rw [f]
  exact dvd_neg.mpr d

lemma pad_cross (u : Pad (G:ℤ) (N:ℤ) c x) (v : Pad G N c y) : (N:ℤ) ∣ Twins.cross x y := by
  rw [show Twins.cross x y = delta c x*y.v-delta c y*x.v by unfold Twins.cross delta;ring]
  exact dvd_sub (dvd_mul_of_dvd_left u.slope _) (dvd_mul_of_dvd_left v.slope _)

end PairBound.Mixed

-- MixedBins.lean
/-! A pair of slope indices gives a single bin in the product
of the real interval and the residue ring. -/
namespace PairBound.Mixed
open Twins Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z A W N G U V : ℕ} {h : ℤ}

structure Split (R D E X A N G M W U : ℕ) : Prop where
  dp : 0 < D
  ep : 0 < E
  ap : 0 < A
  np : 0 < N
  gp : 0 < G
  prod : A*N = M
  div : N ∣ G
  sqr : G ∣ N^2
  low : G*A ≤ X
  high : X ≤ G*A^2
  size : 2*R^2*(D*E) ≤ M*W
  td : 4*W ≤ D
  te : 4*W ≤ E
  cubic : (R^12*W^3*X)^2 ≤ (U*(D*E))^3

def clean (x : Point) (D E R V N W : ℕ) := ¬Bad x D E R V (intercept N W)

theorem binned (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Split R D E X A N G M W U)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : short4 R D E X M ∨
      (short6 R X M ∧ R^14*W^3*X ≤ V^2*(D*E) ∧ ∀ i ∈ S, clean (p i) D E R V N W)) :
    S.card ≤ R^14*(M*R+N) := by
  have z (i) (hi : i ∈ S) := local_center l.np (un i hi)
  choose! idx cnt dv using z
  let key (i) := (cell D E A (p i),idx i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have bp : 16 ≤ R := le_trans (by decide) b.large
  have n (i) (hi : i ∈ S) := narrow (ar i hi) rp (Nat.mul_pos l.dp l.ep)
    l.low l.high (a.eq i hi) hr
  have m (i) (hi : i ∈ S) : key i ∈ range (A*R+1) ×ˢ range N := by
    have e := (n i hi).l
    rw [Int.natAbs_natCast] at e
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (cnt i hi)⟩
  apply (card_le_mul_card_image_of_maps_to m (R^14) ?_).trans_eq
  · rw [card_product,card_range,card_range,← l.prod];ring
  rintro ⟨c,f⟩ _
  let T := S.filter (fun i => key i = (c,f))
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have eq (i) (hi : i ∈ T) : cell D E A (p i) = c ∧ idx i = f :=
    Prod.mk.inj (mem_filter.mp hi).2
  have nr (i) (hi : i ∈ T) : Narrow G R X (D*E) A c (rescale D E A (p i)) := by
    rw [← (eq i hi).1]
    exact n i (sub hi)
  have nt (i) (hi : i ∈ T) : Pad G N f (p i) := by
    rw [← (eq i hi).2]
    exact pad l.div l.sqr (d.eq i hi) div (un i (sub hi)) (dv i (sub hi))
  have sw : 2*R^2*(D*E) ≤ A*(N*W) := by rw [← mul_assoc A,l.prod];exact l.size
  have close : Close p T D E R X W N :=
    ⟨d.one,fun i hi => ar i (sub hi),l.np,fun i hi => un i (sub hi),
      fun i hi j hj => pad_cross (nt i hi) (nt j hj),
      fun i hi j hj => close_cross (nr i hi) (nr j hj) sw l.ap,l.td,l.te⟩
  have reg := prune3 close a.hn bp l.dp l.ep d.eq l.cubic (fun i hi => good i (sub hi))
  rw [← l.prod] at mode
  rcases mode with u|⟨u,cost,g⟩
  · exact (linear_count b d reg (singular4 nr nt l.gp l.ap u)).trans
      (Nat.pow_le_pow_right rp (by decide))
  exact quadratic_count b d reg (prune4 close a.hn bp l.dp l.ep d.eq cost (fun i hi => g i (sub hi)))
    (singular6 nr nt l.gp l.ap u)

end PairBound.Mixed

-- MixedMiddle.lean
/-! Complete two-dimensional bound, given numerical inequalities only.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A N G : ℕ}
variable {W U V L : ℕ}

structure Costs (R Z D E X A N G M W U V L : ℕ) : Prop extends Split R D E X A N G M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*X^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  bins : R^14*(M*R+N) ≤ L
  mode : short4 R D E X M ∨ (short6 R X M ∧
    R^14*W^3*X ≤ V^2*(D*E) ∧ price R D E V (R*(2*W+1)) ≤ L^2)

theorem middle (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Costs R Z D E X A N G M W U V L) :
    S.card ≤ 3*L := by
  have xp : 0 < X := (Int.natAbs_pos.mpr a.hn).trans_le a.hr
  let P (i) := Bad (p i) D E R U (intercept3 h)
  have bad3 : (S.filter P).card ≤ L := by
    have uz : U ≤ Z :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*X^2)).trans c.cap3
    apply bad_cost (tt:=intercept3 h) b.toLimits a.one ar c.cap uz _ c.sum3
    intro m hm
    have pm : 0 < m := (mem_Icc.mp hm).1
    have hh : 0 < h.natAbs := Int.natAbs_pos.mpr a.hn
    exact (signed_card _).trans (Nat.mul_le_mul_left _ (b.tau _ (by positivity)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left a.hr _))
        (mem_Icc.mp hm).2).trans c.cap3)))
  let T := S.filter (fun i => ¬P i)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have good (i) (hi : i ∈ T) : clean3 (p i) D E R U h := (mem_filter.mp hi).2
  suffices w : T.card ≤ 2*L by
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact (Nat.add_le_add bad3 w).trans_eq (by omega)
  rcases c.mode with z|⟨z,u,pr⟩
  · have e := binned (V:=V) b d (fun i hi => ar i (sub hi)) c.toSplit div hr (fun i hi => un i (sub hi)) good (.inl z)
    exact (e.trans c.bins).trans (by omega)
  let Q (i) := Bad (p i) D E R V (intercept N W)
  have bad4 : (T.filter Q).card ≤ L := by
    apply bad_cost (tt:=intercept N W) b.toLimits d.one (fun i hi => ar i (sub hi))
      c.cap c.cap4 _ pr
    intro m _
    have nx : N ≤ X := (Nat.le_of_dvd c.gp c.div).trans
      ((Nat.le_mul_of_pos_right _ c.ap).trans c.low)
    exact intercept_card (b.tau _ c.np.ne' (nx.trans b.max_shift))
  let A := T.filter (fun i => ¬Q i)
  have asub : A ⊆ T := filter_subset ..
  have ok : A.card ≤ L :=
    (binned b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toSplit
      div hr (fun i hi => un i (sub (asub hi))) (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Mixed

-- MixedPowers.lean
/-! Exact powers for every block scale from 1 to X, endpoints included. -/
namespace PairBound.Mixed
open Twins

variable {R k i j m s : ℕ}

def precision (k s : ℕ) := max ((s+1)/2) (s+6-18*k)
def width (k s : ℕ) := 24*k+6-precision k s

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (scale : s ≤ 42*k) :
    Split R (R^i) (R^m) (R^(42*k)) (R^width k s) (R^precision k s) (R^s)
      (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k+8)) := by
  have pos : 0 < R := by omega
  have z := Twins.split_sizes rp kp a b lo
  unfold width precision
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,
    ?_,?_,?_,?_,?_,z.size,z.td,z.te,?_⟩
  · rw [← pow_add];congr 1;omega
  · exact pow_dvd_pow _ (by omega)
  · rw [← pow_mul];exact pow_dvd_pow _ (by omega)
  · rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  · rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma costs (rp : 5760 ≤ R) (kp : 1 ≤ k) (a : i ≤ 21*k) (b : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) (scale : s ≤ 42*k) :
    Costs R (R^(4200*k)) (R^i) (R^m) (R^(42*k)) (R^width k s) (R^precision k s) (R^s)
      (R^(24*k+6)) (R^(i+m-24*k)) (R^(i+m-20*k+8)) (R^(i+m-15*k+7)) (R^(24*k+22)) := by
  have pos : 0 < R := by omega
  have r : 32 ≤ R := by omega
  have p := split_sizes r kp a b lo scale
  refine ⟨p,(Twins.costs rp kp a b lo hi).cap,?_,Nat.pow_le_pow_right pos (by omega),?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · have e : R^(24*k+6)*R + R^precision k s ≤ R^(24*k+8) := by
      have d := (Nat.le_mul_of_pos_left _ p.ap).trans_eq p.prod
      have u := Nat.le_mul_of_pos_right (R^(24*k+6)) pos
      have t := Nat.mul_le_mul_right (R^(24*k+6)*R) (show 2 ≤ R by omega)
      apply le_trans _ (t.trans_eq (by rw [← pow_succ,← pow_succ']))
      omega
    apply (Nat.mul_le_mul_left (R^14) e).trans
    rw [← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  by_cases big : 27*k ≤ i+m
  · exact Or.inl (det4_sizes rp big)
  refine Or.inr ⟨det6_sizes rp,?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  have e : R*(2*R^(i+m-24*k)+1) ≤ R^(i+m-24*k+2) := by
    rw [show i+m-24*k+2 = i+m-24*k+1+1 by omega,pow_succ']
    apply Nat.mul_le_mul_left
    rw [pow_succ']
    have d : 0 < R^(i+m-24*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-24*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

end PairBound.Mixed

-- MixedOuter.lean
/-! Put the small, intermediate and large product ranges together. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
open Filter

lemma budget (s : Setup k j R) : BudgetAt R (bits k j) (R^(4200*k)) ((R^(42*k))^3) (R^(42*k)) := by
  have rp := s.pos
  have large := s.large
  have kp := s.kp
  have t : 24 ≤ R^1 := by simp;omega
  refine ⟨s.limit,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.pow_le_pow_right rp (by omega),?_,?_⟩
  · apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp;omega : 2 ≤ R^1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ t) 2))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul t
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by simp;omega : 720 ≤ R^1)) 4))).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma make_data (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R^(42*k))
    (eq : ∀ i ∈ S, eqn false (p i) = h) (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (inj : Set.InjOn (xy ∘ p) ↑S) :
    Data p S (R^(42*k)) (bits k j) (R^(4200*k)) ((R^(42*k))^3) h := by
  refine ⟨⟨fun i hi => (vol i hi).vp,
    fun i hi a ha => ((vol i hi).diff (vol a ha)).trans_lt w.wedge,inj⟩,
    hn,hr,eq,fun i hi => (vol i hi).sp,fun i hi => (vol i hi).rp,?_,
    fun i hi => (vol i hi).rows.1,fun i hi => (vol i hi).rows.2⟩
  intro i hi
  have kp := w.kp
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul hr (vol i hi).u.2.2).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right w.pos (by omega)

lemma rectangle (w : Setup k j R) (a : Data p S (R^(42*k)) (bits k j) (R^(4200*k)) ((R^(42*k))^3) h)
    {s : ℕ} (scale : s ≤ 42*k) (div : (↑(R^s:ℕ):ℤ) ∣ h) (hr : h.natAbs ≤ R*R^s)
    (un : ∀ i ∈ S, UnitPair (R^s) (p i))
    (u : i ≤ 21*k) (v : m ≤ 21*k) (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (p q)) :
    S.card ≤ R^(24*k+23) := by
  have rp := w.pos
  have kp := w.kp
  by_cases lo : 24*k ≤ i+m
  · by_cases hi : i+m ≤ 30*k
    · have u' (i) (hi : i ∈ S) := (un i hi).sub
        (pow_dvd_pow R (by unfold precision;omega : precision k s ≤ s))
      apply (middle (budget w) a div hr u' ar (costs w.large kp u v lo hi scale)).trans
      rw [show 24*k+23 = 24*k+22+1 by omega,pow_succ' R (24*k+22)]
      exact Nat.mul_le_mul_right _ (by have := w.large;omega)
    apply (upper w.limit a (Nat.pow_le_pow_right rp (by omega)) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*k) : R^(42*k)/(R^i)^2 ≤ R^(42*k-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

end PairBound.Mixed

-- MixedTotal.lean
/-! The large common factor does not increase the multiplicity
of a fixed pair of coordinates when both are units modulo it. -/
namespace PairBound.Mixed
open Twins Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R k j s X G : ℕ} {h d : ℤ} {x y : Point}

lemma tags (e : h = G*d) (hn : h ≠ 0) (un : UnitPair G x)
    (vx : Volume X x) (vy : Volume X y) (ex : eqn false x = h) (ey : eqn false y = h)
    (same : xy x = xy y) (tag : band d x = band d y) : x = y := by
  have eq (z : Point) : mass h z = G*mass d z := by
    rw [e,mass,mass,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul];ring
  have dv := repeat_dvd ex ey same
  rw [eq,eq,← mul_sub] at dv
  have dv' := (un.fst.mul_right un.snd).symm.pow_left.dvd_of_dvd_mul_left dv
  have ev : x.v = y.v := congrArg Prod.snd same
  have eu : x.u = y.u := congrArg Prod.fst same
  have nonneg (z : Point) (w : Volume X z) : 0 ≤ mass d z := by
    have sp := w.sp
    unfold mass
    positivity
  have m : mass d x = mass d y := by
    by_contra ne
    have le := Int.natAbs_le_of_dvd_ne_zero dv' (sub_ne_zero.mpr ne)
    rw [Int.natAbs_pow] at le
    unfold band at tag
    rw [← eu,← ev] at tag
    have u := vx.up
    have v := vx.vp
    exact (Modular.close (by positivity : 0 < (x.u*x.v).natAbs^2)
      (nonneg x vx) (nonneg y vy) tag).not_ge le
  apply same_point vx vy hn ex ey same
  rw [band,band,eq,eq,m,eu,ev]

theorem full (w : Setup k j R) (hn : h ≠ 0)
    (scale : s ≤ 42*k) (e : h = ↑(R^s:ℕ)*d) (small : d.natAbs ≤ R)
    (un : ∀ i ∈ S, UnitPair (R^s) (p i))
    (inj : Set.InjOn p ↑S) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (big : ∀ i ∈ S, R^(42*k) ≤ (R*((p i).u*(p i).v).natAbs)^2) :
    S.card ≤ R^(24*k+29) := by
  have large := w.large
  have rp : 1 < R := by omega
  rcases S.eq_empty_or_nonempty with z|⟨i,hi⟩
  · simp [z]
  have sz : h.natAbs ≤ R^(42*k) := by
    have a := vol i hi
    have v := eq i hi
    change (p i).u^2*(p i).s-(p i).v^2*(p i).r = h at v
    have l := a.left
    have r := a.right
    rw [← Int.natAbs_pow,← Int.natAbs_mul] at l r
    have s1 := a.sp
    have s2 := a.rp
    have lo : 0 ≤ (p i).u^2*(p i).s := by positivity
    have hi' : 0 ≤ (p i).v^2*(p i).r := by positivity
    omega
  let f (i) := (band d (p i),loc R (p i))
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (R^3+1) ×ˢ range (21*k+1) ×ˢ range (21*k+1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band_bound (vol i hi) small (big i hi))),
      logs rp (vol i hi)⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^(24*k+23)) ?_).trans
  · rw [card_product,card_product,card_range,card_range]
    have hi : R^3+1 ≤ R^4 := by
      rw [pow_succ' R 3]
      have c := Nat.mul_le_mul_right (R^3) (show 2 ≤ R by omega)
      have d : 0 < R^3 := by positivity
      omega
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi
      (Nat.mul_le_mul w.index_bound w.index_bound))).trans
    rw [← sq,← pow_add,← pow_add]
  rintro ⟨c,i,m⟩ ha
  have hb := (mem_product.mp ha).2
  obtain ⟨hi,hm⟩ := mem_product.mp hb
  let T := S.filter fun q => f q = (c,i,m)
  have sub : T ⊆ S := filter_subset ..
  have inCell (q) (hq : q ∈ T) : band d (p q) = c ∧ loc R (p q) = (i,m) :=
    Prod.mk.inj (mem_filter.mp hq).2
  have one : Set.InjOn (xy ∘ p) ↑T := by
    intro u a v b z
    exact inj (sub a) (sub b) (tags e hn (un u (sub a)) (vol u (sub a)) (vol v (sub b))
      (eq u (sub a)) (eq v (sub b)) z ((inCell u a).1.trans (inCell v b).1.symm))
  have h1 : h.natAbs ≤ R*R^s := by
    rw [e,Int.natAbs_mul,Int.natAbs_natCast,mul_comm];exact Nat.mul_le_mul_right _ small
  have recd := make_data w hn sz (fun q hq => eq q (sub hq)) (fun q hq => vol q (sub hq)) one
  exact rectangle w recd scale ⟨d,e⟩ h1 (fun i hi => un i (sub hi))
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (inCell q hq).2)

end PairBound.Mixed

-- ShiftTriple.lean
/-! A block of offsets R^z a. The coefficient a ranges through
[0,R]. All three offsets must be strictly below the tested integer. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l z : ℕ}

lemma coprime (p : R = 2^j) (lo : 2 ≤ Q) (qpr : q.Prime) (l : Q < q) (z : ℕ) :
    (R^z).Coprime q := by
  rw [p]
  exact (((Nat.coprime_primes Nat.prime_two qpr).mpr (by omega)).pow_left j).pow_left z

lemma apart (p : R = 2^j) (lo : 2 ≤ R) (hi : R ≤ Q)
    (ne : a ≠ b) (ar : a ≤ R) (br : b ≤ R) (z : ℕ) : Away Q (R^z*a) (R^z*b) := by
  intro q qp ql e
  exact Away.small ne ar br q qp (hi.trans_lt ql)
    (Nat.ModEq.cancel_left_of_coprime (coprime p (lo.trans hi) qp ql z).symm e)

lemma tall (s : Deck k j R) (hi : 709*k ≤ 4*i) (vscale : z ≤ 709*k) (ne : a ≠ b)
    (ar : a ≤ R) (br : b ≤ R) (size : ∀ n ∈ S, R^z*a < n ∧ R^z*b < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) (R^z*a) (R^z*b) (R^z*c) n) :
    S.card ≤ R^(423*k+27) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have kp := s.kp
  have g := s.big
  unfold triple at hit
  choose! u v t w using hit
  let y (n) := pt n (R^z*a) (R^z*b) (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) :=
    point_equation (w n hn).first (w n hn).second (size n hn).1
      (size n hn).2.1
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-↑(R^z*a:ℕ) :=
      int_factor (w n hn).first (size n hn).1
    have h := g n hn
    rw [e,g m hm] at h
    omega
  apply le_trans _ (Nat.pow_le_pow_right rp (by omega : 24*l+29 ≤ 423*k+27))
  have dh : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) = ↑(R^z:ℕ)*((b:ℤ)-a) := by push_cast;ring
  have nz : (b:ℤ)-a ≠ 0 := by omega
  have h0 : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) ≠ 0 := by rw [dh];exact mul_ne_zero (by positivity) nz
  apply Mixed.full p h0 (by omega : z ≤ 42*l) dh (by omega) _ one eq
  · intro n hn
    rw [scale]
    exact volume (w n hn).first (w n hn).second (by positivity) (size n hn).1
      (size n hn).2.1 (size n hn).2.2
  · intro n hn
    simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R
      (Nat.mul_le_mul (w n hn).first.large.le (w n hn).second.large.le)) 2)
    rw [← pow_add,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right rp (by omega)
  intro n hn
  have lo : 2 ≤ R^i := (le_trans (by omega : 2 ≤ R) (Nat.le_self_pow (by omega : i ≠ 0) _))
  exact ⟨(coprime p.power lo (w n hn).first.prime (w n hn).first.large z).isCoprime,
    (coprime p.power lo (w n hn).second.prime (w n hn).second.large z).isCoprime⟩

theorem scaled (s : Deck k j R) (vscale : z ≤ 709*k) (lo : 137*k ≤ i)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ar : a ≤ R) (br : b ≤ R) (cr : c ≤ R)
    (size : ∀ n ∈ S, R^z*a < n ∧ R^z*b < n ∧ R^z*c < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) (R^z*a) (R^z*b) (R^z*c) n) :
    S.card ≤ R^(423*k+27) := by
  have kp := s.kp
  have g := s.big
  have rp : 2 ≤ R := by omega
  have p : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  obtain ⟨_,_,e⟩ := s.setup
  have f : Off (R^i) (R^z*a) (R^z*b) (R^z*c) :=
    ⟨fun h => ab (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < R^z) h),
      apart e.power rp p ab ar br z,apart e.power rp p bc br cr z,apart e.power rp p ac ar cr z⟩
  rcases le_total i (143*k) with u|u
  · exact (low s.toReady lo u f (fun n hn => (size n hn).2.2) hit).trans
      (Nat.pow_le_pow_right s.pos (by omega))
  rcases le_total (4*i) (709*k) with w|w
  · exact mid s.toReady u w f (fun n hn => (size n hn).2.2.2) hit
  exact tall s w vscale ab ar br
    (fun n hn => ⟨(size n hn).1,(size n hn).2.1,(size n hn).2.2.2⟩) hit

end PairBound.Triple

-- ExponentialGap.lean
/-! A union of r residue classes containing a run of 2^r integers covers the
whole subsequent ray. We use exponential sums, allowing repeated bases. -/
namespace ShiftGap
noncomputable section

abbrev Terms := List (ℂ × ℂ)

/-- Each term is (coefficient, base). -/
def ev : Terms → ℕ → ℂ
  | [], _ => 0
  | (a,z) :: ts, n => a * z^n + ev ts n

def diff (z : ℂ) (ts : Terms) : Terms :=
  ts.map fun (a,w) => (a*(w-z),w)

theorem ev_diff (z : ℂ) (ts : Terms) (n : ℕ) :
    ev (diff z ts) n = ev ts (n+1) - z * ev ts n := by
  induction ts with
  | nil => simp [ev,diff]
  | cons x ts ih =>
    rcases x with ⟨a,w⟩
    simp only [diff, List.map_cons,ev] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem persistent (ts : Terms) (b : ℕ)
    (h : ∀ i < ts.length, ev ts (b+i) = 0) :
    ∀ i, ev ts (b+i) = 0 := by
  induction len : ts.length generalizing ts with
  | zero => simp [List.length_eq_zero_iff.mp len,ev]
  | succ k ih =>
    cases ts with
    | nil => simp at len
    | cons x tail =>
      rcases x with ⟨a,z⟩
      simp at len
      have hz : ∀ i, ev (diff z tail) (b+i) = 0 := by
        apply ih (diff z tail) _ (by simp [diff,len])
        intro i hi
        simp only [diff,List.length_map] at hi
        have hh := h i (by simp; omega)
        have hh' := h (i+1) (by simp; omega)
        rw [← Nat.add_assoc] at hh'
        rw [ev_diff]
        simp only [ev, pow_succ] at hh hh'
        linear_combination hh' - z * hh
      intro i
      induction i with
      | zero => exact h 0 (by simp)
      | succ i ih' =>
        have he := hz i
        rw [ev_diff] at he
        rw [← Nat.add_assoc]
        simp only [ev,pow_succ] at ih' ⊢
        linear_combination he + z * ih'

theorem ev_append (s t : Terms) (n : ℕ) :
    ev (s ++ t) n = ev s n + ev t n := by
  induction s with
  | nil => simp [ev]
  | cons x s ih =>
    rcases x with ⟨a,w⟩
    simp [ev,ih,add_assoc]

def times (a z : ℂ) (s : Terms) : Terms :=
  s.map fun (b,w) => (a*b,z*w)

theorem ev_times (a z : ℂ) (s : Terms) (n : ℕ) :
    ev (times a z s) n = a * z^n * ev s n := by
  induction s with
  | nil => simp [times,ev]
  | cons x s ih =>
    rcases x with ⟨b,w⟩
    simp only [times,List.map_cons,ev] at ih ⊢
    rw [ih,mul_pow]
    ring

/-- Each factor is (base, target). -/
def expand : Terms → Terms
  | [] => [(1,1)]
  | (z,c) :: us => times 1 z (expand us) ++ times (-c) 1 (expand us)

theorem len_expand (us : Terms) : (expand us).length = 2^us.length := by
  induction us with
  | nil => simp [expand]
  | cons x us ih =>
    rcases x with ⟨z,c⟩
    simp [expand,times,ih,pow_succ,Nat.mul_two]

theorem ev_expand (us : Terms) (n : ℕ) :
    ev (expand us) n = 0 ↔ ∃ p ∈ us, p.1 ^ n = p.2 := by
  induction us with
  | nil => simp [expand,ev]
  | cons x us ih =>
    rcases x with ⟨z,c⟩
    rw [expand, ev_append, ev_times, ev_times]
    rw [show 1 * z ^ n * ev (expand us) n + -c * 1 ^ n * ev (expand us) n =
        (z ^ n - c) * ev (expand us) n by ring, mul_eq_zero, sub_eq_zero, ih]
    simp

theorem gap (us : Terms) (b : ℕ)
    (h : ∀ i < 2 ^ us.length, ∃ p ∈ us, p.1 ^ (b+i) = p.2) :
    ∀ i, ∃ p ∈ us, p.1 ^ (b+i) = p.2 := by
  simp only [← ev_expand] at h ⊢
  rw [← len_expand] at h
  exact persistent _ _ h

end
end ShiftGap

-- OrderGap.lean
/-! Specialize the gap lemma to prime squares that divide a shifted integer.
No assumptions about the frequency of Wieferich primes enter the argument. -/
namespace ShiftGap
open Finset

def Allowed (q : ℕ) : Prop := Nat.Prime q ∧ 2 < q

def Hit (q n e : ℕ) : Prop := 2^e ≡ n [MOD q^2]

def Blocks (s : Finset ℕ) (n e : ℕ) : Prop := ∃ q ∈ s, Hit q n e

def Covers (s : Finset ℕ) (n : ℕ) : Prop := ∀ e, Blocks s n e

def NoSmallCover (r n : ℕ) : Prop :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → s.card < r → ¬ Covers s n

noncomputable def period (q : ℕ) := orderOf (2 : ZMod (q^2))

theorem finOrder {q : ℕ} (h : Allowed q) : IsOfFinOrder (2 : ZMod (q^2)) := by
  have hq := h.2
  let _ : NeZero (q^2) := ⟨by positivity⟩
  have h2 := (Nat.coprime_primes Nat.prime_two h.1).mpr (by omega)
  have hu := (ZMod.isUnit_iff_coprime 2 (q^2)).mpr (h2.pow_right 2)
  simpa using hu.isOfFinOrder

theorem periodic {q e a : ℕ} (h : Allowed q) :
    2^e ≡ 2^a [MOD q^2] ↔ e ≡ a [MOD period q] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    (finOrder h).pow_eq_pow_iff_modEq]
  rfl

theorem oneFactor (n q : ℕ) (h : Allowed q) :
    ∃ p : ℂ × ℂ, ∀ e, Hit q n e ↔ p.1 ^ e = p.2 := by
  by_cases ex : ∃ a, Hit q n a
  · obtain ⟨a,ha⟩ := ex
    have hd : period q ≠ 0 := (finOrder h).orderOf_pos.ne'
    have hz := Complex.isPrimitiveRoot_exp _ hd
    let z := Complex.exp (2 * Real.pi * Complex.I / period q)
    refine ⟨(z, z ^ a), ?_⟩
    intro e
    have he := (hz.isOfFinOrder hd).pow_eq_pow_iff_modEq (n := e) (m := a)
    rw [← hz.eq_orderOf] at he
    exact (show Hit q n e ↔ 2^e ≡ 2^a [MOD q^2] from
      ⟨fun h' => Nat.ModEq.trans h' (Nat.ModEq.symm ha),
       fun h' => Nat.ModEq.trans h' ha⟩).trans ((periodic h).trans he.symm)
  · refine ⟨(1,0), fun e => ?_⟩
    simp [show ¬Hit q n e from fun he => ex ⟨_,he⟩]

theorem factors (n : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, Allowed q) :
    ∃ us : Terms, us.length = s.card ∧ ∀ e,
      (∃ p ∈ us, p.1 ^ e = p.2) ↔ Blocks s n e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [Blocks]⟩
  | @insert q s hq ih =>
    obtain ⟨us,hu,he⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    obtain ⟨p,hp⟩ := oneFactor n q (hs q (mem_insert_self ..))
    refine ⟨p :: us,by simp [hu,hq],fun e => ?_⟩
    simp [he,← hp, Blocks] at *

theorem eventualCover {n b : ℕ} {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q)
    (h : ∀ i, Blocks s n (b+i)) : Covers s n := by
  let D := ∏ q ∈ s, period q
  have pos : 0 < D := prod_pos (fun q hq => (finOrder (hs q hq)).orderOf_pos)
  intro a
  have hle : b ≤ a + b * D := by
    have hb := Nat.le_mul_of_pos_right b pos
    omega
  obtain ⟨q,hq,hb⟩ := h (a+b*D-b)
  rw [Nat.add_sub_of_le hle] at hb
  have dvd : period q ∣ D := dvd_prod_of_mem period hq
  have eq : a ≡ a+b*D [MOD period q] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by
      rw [Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_right dvd b)
  exact ⟨q,hq,Nat.ModEq.trans ((periodic (hs q hq)).mpr eq) hb⟩

/-- Every noncover misses a site in every block of 2^r consecutive exponents. -/
theorem escape {n : ℕ} (b : ℕ) {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q)
    (nc : ¬ Covers s n) : ∃ i < 2^s.card, ¬ Blocks s n (b+i) := by
  by_contra! hf
  apply nc
  obtain ⟨us,hu,he⟩ := factors n s hs
  apply eventualCover (b:=b) hs
  intro i
  exact (he _).mp (gap us b (fun j hj => (he _).mpr (hf j (by rwa [hu] at hj))) i)

theorem primeWitness {n e : ℕ} (hn : Odd n) (he : 0 < e) (hlt : 2^e < n)
    (bad : ¬Squarefree (n-2^e)) : ∃ q, Allowed q ∧ Hit q n e ∧ q^2 ∣ n-2^e := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,hq,hdiv⟩ := bad
  rw [← pow_two] at hdiv
  have ne : q ≠ 2 := by
    intro eq
    subst q
    have h2 : 2 ∣ n-2^e := dvd_trans (by decide : 2 ∣ (2:ℕ)^2) hdiv
    have hsum := dvd_add h2 (dvd_pow_self 2 he.ne')
    rw [Nat.sub_add_cancel hlt.le] at hsum
    have := Nat.odd_iff.mp hn
    have := Nat.dvd_iff_mod_eq_zero.mp hsum
    omega
  have := hq.two_le
  exact ⟨q,⟨hq,by omega⟩,(Nat.modEq_iff_dvd' hlt.le).mpr hdiv,hdiv⟩

end ShiftGap

-- Counting.lean
namespace ShiftGap
open Finset

def modulus (s : Finset ℕ) := ∏ q ∈ s, q^2

def Pattern (s A : Finset ℕ) : Prop :=
  ∀ n ∈ A, ∀ m ∈ A, ∀ q ∈ s, n ≡ m [MOD q^2]

theorem mod_pos {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q) : 0 < modulus s :=
  prod_pos (fun q hq => Nat.pow_pos (h q hq).1.pos)

theorem sameClass {s : Finset ℕ} {n m : ℕ} (h : ∀ q ∈ s, Allowed q)
    (he : ∀ q ∈ s, n ≡ m [MOD q^2]) : n ≡ m [MOD modulus s] := by
  suffices ∀ a b : ℕ, a ≤ b → (∀ q ∈ s, a ≡ b [MOD q^2]) → a ≡ b [MOD modulus s] by
    rcases le_total n m with l|l
    · exact this _ _ l he
    · exact (this _ _ l (fun q hq => (he q hq).symm)).symm
  clear he
  intro a b le hs
  rw [Nat.modEq_iff_dvd' le]
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hh : ∀ q ∈ s, Allowed q := fun q hq => h q (mem_insert_of_mem hq)
    have co : (p^2).Coprime (modulus s) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have ne : p ≠ q := fun e => hp (e ▸ hq)
      exact (((Nat.coprime_primes (h p (mem_insert_self ..)).1 (hh q hq).1).mpr ne).pow_left
        2).pow_right 2
    rw [modulus, prod_insert hp]
    exact co.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' le).mp (hs p (mem_insert_self ..)))
      (ih hh (fun q hq => hs q (mem_insert_of_mem hq)))

theorem classSize {s A : Finset ℕ} {X : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (hA : ∀ n ∈ A, n ≤ X) (pat : Pattern s A) (le : modulus s ≤ X) :
    (A.card : ℝ) ≤ 2 * X / (modulus s : ℝ) := by
  let Q := modulus s
  have hi : A.card ≤ (range (X/Q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/Q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hA n hn)))
    intro n hn m hm he
    have eq : n % Q = m % Q := sameClass hs (pat _ hn _ hm)
    change n/Q=m/Q at he
    calc
      n = n % Q + Q * (n/Q) := (Nat.mod_add_div ..).symm
      _ = m % Q + Q * (m/Q) := by rw [eq,he]
      _ = m := Nat.mod_add_div ..
  rw [card_range] at hi
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast mod_pos hs
  have hx : 1 ≤ (X : ℝ) / Q := (one_le_div hpos).mpr (by exact_mod_cast le)
  calc
    _ ≤ ((X/Q+1 : ℕ) : ℝ) := by exact_mod_cast hi
    _ ≤ (X:ℝ)/Q + 1 := by push_cast; exact add_le_add_left Nat.cast_div_le _
    _ ≤ _ := by change _ ≤ 2 * X / (Q:ℝ); rw [mul_div_assoc]; linarith

/-- A simple union bound for a set covered by a family of finite sets. -/
theorem coverCard {A S : Finset ℕ} (F : ℕ → Finset ℕ)
    (h : ∀ n ∈ A, ∃ q ∈ S, n ∈ F q) :
    (A.card : ℝ) ≤ ∑ q ∈ S, ((F q).card : ℝ) := by
  have sub : A ⊆ S.biUnion F := fun n hn => mem_biUnion.mpr (h n hn)
  have bd := (card_le_card sub).trans card_biUnion_le
  rw [← Nat.cast_sum]
  exact_mod_cast bd

end ShiftGap

-- Reciprocal.lean
/-! Total reciprocal-square weight for adaptive choices without replacement. -/
namespace ShiftGap
open Finset
noncomputable section

def wt (q : ℕ) : ℝ := 1 / (q : ℝ)^2

theorem tail (y M : ℕ) (hy : 0 < y) :
    ∑ q ∈ Ioc y M, wt q ≤ 1 / (y : ℝ) := by
  by_cases le : y ≤ M
  · calc
      _ ≤ ∑ q ∈ Ico y M, (1/(q : ℝ) - 1/((q+1 : ℕ) : ℝ)) := by
        rw [show Ioc y M = Ico (y+1) (M+1) by ext; simp,
          ← sum_Ico_add' wt y M 1]
        apply sum_le_sum
        intro q hq
        have h := (mem_Ico.mp hq).1
        have hp : 0 < (q:ℝ) := by exact_mod_cast (hy.trans_le h)
        unfold wt
        push_cast
        field_simp
        linarith
      _ = 1/(y:ℝ) - 1/(M:ℝ) := by
        have step := sum_Ico_sub (fun i => 1 / (i : ℝ)) le
        simp only [sum_sub_distrib] at step ⊢
        linarith
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty (by omega : ¬y < M), sum_empty]
    positivity

def clipped (y q : ℕ) : ℝ := wt (max y q)

theorem clipped_sum (y M : ℕ) (hy : 0 < y) {s : Finset ℕ} (hs : s ⊆ Ioc 0 M) :
    ∑ q ∈ s, clipped y q ≤ 2 / (y : ℝ) := by
  have hsub : s ⊆ Ioc 0 y ∪ Ioc y M := by
    intro q hq
    have h := mem_Ioc.mp (hs hq)
    simp only [mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 y) (Ioc y M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have h1 : ∑ q ∈ Ioc 0 y, clipped y q = 1 / (y : ℝ) := by
    rw [sum_congr rfl (g:=fun _ => wt y) (fun q hq => by
      unfold clipped; rw [max_eq_left (mem_Ioc.mp hq).2])]
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    unfold wt
    have : 0 < (y:ℝ) := by exact_mod_cast hy
    field_simp
  have h2 : ∑ q ∈ Ioc y M, clipped y q ≤ 1 / (y:ℝ) := by
    rw [sum_congr rfl (g:=wt) (fun q hq => by
      unfold clipped; rw [max_eq_right (mem_Ioc.mp hq).1.le])]
    exact tail y M hy
  calc
    _ ≤ ∑ q ∈ Ioc 0 y ∪ Ioc y M, clipped y q :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold clipped wt; positivity)
    _ ≤ _ := by rw [sum_union hd,h1]; exact (add_le_add_right h2 _).trans_eq (by ring)

def cost (y q : ℕ) : ℝ := ((y:ℝ) / q)^2
def budget (y : ℕ) (s : Finset ℕ) : ℝ := ∏ q ∈ Ioc 0 y \ s, cost y q

theorem budget_one (y : ℕ) (s : Finset ℕ) : 1 ≤ budget y s := by
  apply one_le_prod₀
  intro q hq
  have h := mem_Ioc.mp (mem_sdiff.mp hq).1
  apply one_le_pow₀
  exact (one_le_div (by exact_mod_cast h.1 : 0 < (q : ℝ))).mpr (by exact_mod_cast h.2)

theorem spend {q y : ℕ} (hq : 0 < q) {s : Finset ℕ} (hs : q ∉ s) :
    wt q * budget y (insert q s) = clipped y q * budget y s := by
  unfold budget clipped
  rw [sdiff_insert]
  by_cases le : q ≤ y
  · have h := mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hq,le⟩,hs⟩
    rw [max_eq_left le, ← prod_erase_mul _ (cost y) h]
    have hy := hq.trans_le le
    unfold cost wt
    have : 0 < (y:ℝ) := by exact_mod_cast hy
    have : 0 < (q:ℝ) := by exact_mod_cast hq
    field_simp
  · rw [max_eq_right (by omega : y ≤ q), erase_eq_of_notMem (by simp [le])]

theorem initial_budget (y : ℕ) : budget y ∅ ≤ Real.exp y ^ 2 := by
  have p : ∏ q ∈ Ioc 0 y, q = y.factorial := by
    rw [show Ioc 0 y = Ico (0+1) (y+1) by ext; simp; omega,
      ← prod_Ico_add' (fun q => q) 0 y 1, Nat.Ico_zero_eq_range]
    exact prod_range_add_one_eq_factorial _
  have prod : ∏ q ∈ Ioc 0 y, (q:ℝ) = (y.factorial:ℝ) := by rw [← Nat.cast_prod, p]
  unfold budget cost
  rw [sdiff_empty, prod_pow,prod_div_distrib,prod_const,Nat.card_Ioc,
    Nat.sub_zero,prod]
  exact pow_le_pow_left₀ (by positivity)
    (Real.pow_div_factorial_le_exp _ (by positivity) _) 2

end
end ShiftGap

-- Adaptive.lean
/-! Adaptive exception counting. Exact finite theorem, without a no-cover conjecture. -/
namespace ShiftGap
open Finset
noncomputable section

def SmallFailures (b L B n : ℕ) : Prop :=
  ∀ i < L, ∃ q ≤ B, Allowed q ∧ Hit q n (b+i)

theorem grow {s : Finset ℕ} {q B k X : ℕ} (hq : q ∉ s) (hb : q ≤ B)
    (size : modulus s * (B^2)^(k+1) ≤ X) :
    modulus (insert q s) * (B^2)^k ≤ X := by
  unfold modulus at *
  rw [prod_insert hq]
  apply le_trans _ size
  rw [pow_succ (B^2) k]
  calc
    _ ≤ B^2 * (∏ q ∈ s, q^2) * (B^2)^k := by gcongr
    _ = _ := by ring

/-- In a single residue pattern the next missed test works for the whole
population. No extra union over the L possible tests is needed. -/
theorem nextTest {s A : Finset ℕ} {R b L : ℕ}
    (ha : A.Nonempty) (hs : ∀ q ∈ s, Allowed q)
    (pat : Pattern s A) (noc : ∀ n ∈ A, NoSmallCover R n)
    (hr : s.card < R) (hl : 2^(R-1) ≤ L) :
    ∃ i < L, ∀ n ∈ A, ¬ Blocks s n (b+i) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨i,hi,miss⟩ := escape b hs (noc n hn s hs hr)
  refine ⟨i, lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show s.card ≤ R-1 by omega)).trans hl),?_⟩
  intro m hm blk
  obtain ⟨q,hq,hit⟩ := blk
  exact miss ⟨q,hq,Nat.ModEq.trans hit (pat m hm n hn q hq)⟩

def Need (R b L n : ℕ) : Prop :=
  ∀ t : Finset ℕ, (∀ q ∈ t, Allowed q) → t.card < R →
    ∃ i < L, ¬ Blocks t n (b+i)

theorem guidedTree {R b L B X y : ℕ} (hy : 0 < y)
    (k : ℕ) (s A : Finset ℕ) (hs : ∀ q ∈ s, Allowed q)
    (depth : s.card + k = R) (size : modulus s * (B^2)^k ≤ X)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (noc : ∀ n ∈ A, Need R b L n) (fail : ∀ n ∈ A, SmallFailures b L B n) :
    (A.card : ℝ) ≤ (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k := by
  classical
  induction k generalizing s A with
  | zero =>
    simp only [pow_zero,mul_one] at size ⊢
    exact (classSize hs hx pat size).trans (le_mul_of_one_le_right (by positivity)
      (budget_one y s))
  | succ k ih =>
    have hbudget := zero_le_one.trans (budget_one y s)
    by_cases ha : A.Nonempty
    · obtain ⟨a,ah⟩ := ha
      obtain ⟨i,hi,free⟩ := noc a ah s hs (by omega)
      have miss (n : ℕ) (hn : n ∈ A) : ¬Blocks s n (b+i) := by
        rintro ⟨q,hq,hit⟩
        exact free ⟨q,hq,Nat.ModEq.trans hit (pat n hn a ah q hq)⟩
      let S := (Ioc 0 B).filter (fun q => Allowed q ∧ q ∉ s)
      let F := fun q => A.filter (fun n => Hit q n (b+i))
      have cover : ∀ n ∈ A, ∃ q ∈ S, n ∈ F q := by
        intro n hn
        obtain ⟨q,hb,ok,hit⟩ := fail n hn i hi
        exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ok.1.pos,hb⟩,ok,
          fun he => miss n hn ⟨q,he,hit⟩⟩,mem_filter.mpr ⟨hn,hit⟩⟩
      let C : ℝ := (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k
      have step : ∀ q ∈ S, ((F q).card : ℝ) ≤ C * clipped y q := by
        intro q hq
        obtain ⟨hb,ok,fresh⟩ := mem_filter.mp hq
        have sub : F q ⊆ A := filter_subset ..
        have newpat : Pattern (insert q s) (F q) := by
          intro n hn m hm p hp
          rcases mem_insert.mp hp with eq|old
          · subst p
            exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hn).2) (mem_filter.mp hm).2
          · exact pat n (sub hn) m (sub hm) p old
        have valid : ∀ p ∈ insert q s, Allowed p := by
          intro p hp
          rcases mem_insert.mp hp with eq|old
          · exact eq ▸ ok
          · exact hs p old
        have hi' := ih _ _ valid (by rw [card_insert_of_notMem fresh]; omega)
          (grow fresh (mem_Ioc.mp hb).2 size) newpat
          (fun n hn => hx n (sub hn)) (fun n hn => noc n (sub hn)) (fun n hn => fail n (sub hn))
        apply hi'.trans_eq
        change _ = (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k * clipped y q
        rw [show modulus (insert q s) = q^2 * modulus s from prod_insert fresh,
          Nat.cast_mul, Nat.cast_pow]
        have hs' := spend (y:=y) ok.1.pos fresh
        calc
          _ = (2 * X / (modulus s : ℝ)) * (wt q * budget y (insert q s)) * (2 / (y:ℝ))^k := by
            unfold wt
            ring
          _ = _ := by rw [hs']; ring
      calc
        _ ≤ ∑ q ∈ S, ((F q).card : ℝ) := coverCard F cover
        _ ≤ ∑ q ∈ S, C * clipped y q := sum_le_sum step
        _ = C * ∑ q ∈ S, clipped y q := (mul_sum ..).symm
        _ ≤ C * (2 / (y:ℝ)) := by
          apply mul_le_mul_of_nonneg_left (clipped_sum y B hy (filter_subset ..))
          unfold C
          positivity
        _ = _ := by unfold C; ring
    · rw [not_nonempty_iff_eq_empty.mp ha, card_empty, Nat.cast_zero]
      positivity

theorem smallTree {R b L B X y : ℕ} (hy : 0 < y) (hl : 2^(R-1) ≤ L)
    (k : ℕ) (s A : Finset ℕ) (hs : ∀ q ∈ s, Allowed q)
    (depth : s.card + k = R) (size : modulus s * (B^2)^k ≤ X)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (noc : ∀ n ∈ A, NoSmallCover R n) (fail : ∀ n ∈ A, SmallFailures b L B n) :
    (A.card : ℝ) ≤ (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k := by
  refine guidedTree hy k s A hs depth size pat hx ?_ fail
  intro n hn t ht small
  obtain ⟨i,hi,miss⟩ := escape b ht (noc n hn t ht small)
  exact ⟨i,hi.trans_le ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show t.card ≤ R-1 by omega)).trans hl),miss⟩

end
end ShiftGap

-- ExceptionBound.lean
namespace ShiftGap
open Finset
noncomputable section

def BadBlock (b L n : ℕ) : Prop :=
  ∀ i < L, 2^(b+i) < n ∧ ¬ Squarefree (n-2^(b+i))

theorem multiples {q X t : ℕ} {A : Finset ℕ}
    (h : ∀ n ∈ A, n ≤ X ∧ t < n ∧ q^2 ∣ n-t) : (A.card : ℝ) ≤ X * wt q := by
  have le : A.card ≤ (Ioc 0 (X / q^2)).card := by
    apply card_le_card_of_injOn (fun n => (n-t) / q^2)
    · intro n hn
      obtain ⟨hX,ht,hd⟩ := h n hn
      apply mem_Ioc.mpr
      constructor
      · have hmul := Nat.mul_div_cancel' hd
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, mul_zero] at hmul
        omega
      · exact Nat.div_le_div_right (by omega)
    intro n hn m hm he
    obtain ⟨_,ht,hd⟩ := h n hn
    obtain ⟨_,ht',hd'⟩ := h m hm
    have h1 := Nat.mul_div_cancel' hd
    have h2 := Nat.mul_div_cancel' hd'
    change (n-t)/q^2 = (m-t)/q^2 at he
    rw [he,h2] at h1
    omega
  rw [Nat.card_Ioc,Nat.sub_zero] at le
  calc
    _ ≤ ((X/q^2 : ℕ) : ℝ) := by exact_mod_cast le
    _ ≤ (X:ℝ) / ↑(q^2) := Nat.cast_div_le
    _ = _ := by rw [Nat.cast_pow]; unfold wt; ring

theorem largeOne {B X t : ℕ} {A : Finset ℕ} (hb : 0 < B)
    (h : ∀ n ∈ A, n ≤ X ∧ t < n ∧ ∃ q > B, q^2 ∣ n-t) :
    (A.card : ℝ) ≤ X * (1 / (B:ℝ)) := by
  classical
  let F := fun q => A.filter (fun n => q^2 ∣ n-t)
  have sub : ∀ n ∈ A, ∃ q ∈ Ioc B X, n ∈ F q := by
    intro n hn
    obtain ⟨hx,ht,q,hq,hd⟩ := h n hn
    have hh := Nat.le_of_dvd (by omega : 0 < n-t) hd
    have lo : q ≤ q^2 := Nat.le_self_pow (by decide) q
    exact ⟨q,mem_Ioc.mpr ⟨hq,by omega⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  calc
    _ ≤ ∑ q ∈ Ioc B X, ((F q).card : ℝ) := coverCard F sub
    _ ≤ ∑ q ∈ Ioc B X, X * wt q := by
      apply sum_le_sum
      intro q _
      apply multiples (t:=t)
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨(h n ha).1,(h n ha).2.1,hd⟩
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (tail B X hb) (by positivity)

theorem largePart {A : Finset ℕ} {X b B L : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n) (bad : ∀ n ∈ A, BadBlock b L n)
    (big : ∀ n ∈ A, ¬SmallFailures b L B n) :
    (A.card : ℝ) ≤ X * ((L:ℝ) / B) := by
  classical
  let F := fun i => A.filter (fun n => ∃ q > B, q^2 ∣ n-2^(b+i))
  have sub : ∀ n ∈ A, ∃ i ∈ range L, n ∈ F i := by
    intro n hn
    have notsmall := big n hn
    unfold SmallFailures at notsmall
    push Not at notsmall
    obtain ⟨i,hi,miss⟩ := notsmall
    obtain ⟨hlt,nsq⟩ := bad n hn i hi
    obtain ⟨q,hq,hit,hd⟩ := primeWitness (ho n hn) (by omega) hlt nsq
    have hlarge : B < q := lt_of_not_ge fun he => miss q he hq hit
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hn,q,hlarge,hd⟩⟩
  calc
    _ ≤ ∑ i ∈ range L, ((F i).card : ℝ) := coverCard F sub
    _ ≤ ∑ _i ∈ range L, (X:ℝ) * (1 / (B:ℝ)) := by
      apply sum_le_sum
      intro i hi
      apply largeOne (t:=2^(b+i)) hB
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨hx n ha,(bad n ha i (mem_range.mp hi)).1,hd⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- Unconditional finite upper bound for any collection of odd integers with
a window of failures and no covering subfamily of fewer than R prime squares. -/
theorem exceptionBound {A : Finset ℕ} {X b B L R : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hr : 0 < R) (hl : 2^(R-1) ≤ L)
    (size : (B^2)^R ≤ X)
    (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n)
    (bad : ∀ n ∈ A, BadBlock b L n) (nc : ∀ n ∈ A, NoSmallCover R n) :
    (A.card : ℝ) ≤ X * ((L:ℝ) / B + 2 * (2 * Real.exp 2 / R)^R) := by
  classical
  let S := A.filter (SmallFailures b L B)
  let T := A.filter (fun n => ¬SmallFailures b L B n)
  have part : A.card = S.card + T.card := (card_filter_add_card_filter_not ..).symm
  have hs : S ⊆ A := filter_subset ..
  have ht : T ⊆ A := filter_subset ..
  have small := smallTree hr hl R ∅ S (by simp) (by simp)
    (X:=X) (B:=B) (b:=b) (by simpa [modulus] using size) (by simp [Pattern])
    (fun n hn => hx n (hs hn)) (fun n hn => nc n (hs hn)) (fun n hn => (mem_filter.mp hn).2)
  have large := largePart (X:=X) (A:=T) hb hB (fun n hn => hx n (ht hn))
    (fun n hn => ho n (ht hn)) (fun n hn => bad n (ht hn)) (fun n hn => (mem_filter.mp hn).2)
  simp only [modulus,prod_empty,Nat.cast_one,div_one] at small
  have eq : Real.exp (R:ℝ) ^ 2 = Real.exp 2 ^ R := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  calc
    _ = (T.card:ℝ) + S.card := by rw [part,Nat.cast_add,add_comm]
    _ ≤ X * ((L:ℝ) / B) + 2 * X * budget R ∅ * (2 / (R:ℝ))^R := add_le_add large small
    _ ≤ X * ((L:ℝ) / B) + 2 * X * Real.exp R ^ 2 * (2 / (R:ℝ))^R := by
      gcongr
      exact initial_budget R
    _ = _ := by rw [eq,div_pow,div_pow,mul_pow]; ring

end
end ShiftGap

-- SquarefreeTuples.lean
/-! Uniform error term for squarefree tuples, including growing sets of shifts.
The end results are PairBound.Law.uniform and PairBound.Law.tuples.
Lean and mathlib v4.35.0. This standalone edition includes all project dependencies.
This file collects the December 18 proofs with the necessary support lemmas. -/

namespace Translate
lemma ap_refine {D d z r : ℕ} (h : D.Coprime d) :
    ∃ a, ∀ n, (n ≡ z [MOD D] ∧ n ≡ r [MOD d]) ↔ n ≡ a [MOD D*d] := by
  obtain ⟨a,hz,hr⟩ := Nat.chineseRemainder h z r
  refine ⟨a,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun e => ⟨e.1.trans hz.symm,e.2.trans hr.symm⟩,
    fun e => ⟨e.1.trans hz,e.2.trans hr⟩⟩
end Translate

/-! A finite squarefree sieve indexed by subsets of the primes.
The square divisor corresponding to A is (rad A)^2. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def rad (A : Finset ℕ) := ∏ p ∈ A, p
def sign (A : Finset ℕ) := (-1:ℝ)^A.card
def pairs (P : Finset ℕ) := P.powerset ×ˢ P.powerset
def valid (h : ℕ) (A B : Finset ℕ) := ∀ p ∈ A ∩ B, p^2 ∣ h
def prob (h : ℕ) (A B : Finset ℕ) : ℝ :=
  if valid h A B then ((rad (A ∪ B) : ℝ)^2)⁻¹ else 0
def hits (X h q r : ℕ) :=
  (range X).filter fun i => q^2 ∣ h+1+i ∧ r^2 ∣ 1+i

lemma Primes.sub (u : Primes P) (s : A ⊆ P) : Primes A := fun p hp => u p (s hp)
lemma Primes.union (a : Primes A) (b : Primes B) : Primes (A ∪ B) := by
  intro p hp
  exact (mem_union.mp hp).elim (a p) (b p)
lemma Primes.pos (a : Primes A) : 0 < rad A := prod_pos fun p hp => (a p hp).pos

lemma Primes.mem (a : Primes A) (pp : p.Prime) : p ∣ rad A ↔ p ∈ A := by
  refine ⟨fun d => ?_,fun z => dvd_prod_of_mem (fun x => x) z⟩
  by_contra ne
  have u : p.Coprime (rad A) := Nat.Coprime.prod_right (fun q hq =>
    (Nat.coprime_primes pp (a q hq)).mpr (fun e => ne (e ▸ hq)))
  exact pp.coprime_iff_not_dvd.mp u d

lemma Primes.inj (u : Primes P) : Set.InjOn rad ↑P.powerset := by
  intro A a B b eq
  have g := mem_powerset.mp a
  have f := mem_powerset.mp b
  ext p
  by_cases pp : p.Prime
  · rw [← (u.sub g).mem pp,← (u.sub f).mem pp,eq]
  exact iff_of_false (fun h => pp (u p (g h))) (fun h => pp (u p (f h)))

lemma Primes.squares (a : Primes A) :
    (rad A)^2 ∣ n ↔ ∀ p ∈ A, p^2 ∣ n := by
  refine ⟨fun d p hp => (pow_dvd_pow_of_dvd ((a.mem (a p hp)).mpr hp) 2).trans d,?_⟩
  intro h
  induction A using Finset.induction_on with
  | empty => simp [rad]
  | @insert p A hp ih =>
    have b := a.sub (subset_insert p A)
    have pr := a p (mem_insert_self ..)
    have co := (pr.coprime_iff_not_dvd.mpr (mt (b.mem pr).mp hp)).pow 2 2
    rw [rad,prod_insert hp,mul_pow]
    exact co.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
      (ih b (fun q hq => h q (mem_insert_of_mem hq)))

lemma Primes.cong (a : Primes A) {x y : ℕ} :
    x ≡ y [MOD (rad A)^2] ↔ ∀ p ∈ A, x ≡ y [MOD p^2] := by
  constructor
  · intro e p hp
    exact e.of_dvd (pow_dvd_pow_of_dvd ((a.mem (a p hp)).mpr hp) 2)
  intro e
  rcases le_total x y with l|l
  · exact (Nat.modEq_iff_dvd' l).mpr (a.squares.mpr (fun p hp =>
      (Nat.modEq_iff_dvd' l).mp (e p hp)))
  exact ((Nat.modEq_iff_dvd' l).mpr (a.squares.mpr (fun p hp =>
    (Nat.modEq_iff_dvd' l).mp (e p hp).symm))).symm

end
end PairBound.Correlation

namespace PairBound.Correlation
open Finset
variable {X T : ℕ}
def Covers (P : Finset ℕ) (X : ℕ) := ∀ p : ℕ, p.Prime → p ≤ X → p ∈ P
def primes (T : ℕ) := (Icc 2 T).filter Nat.Prime
lemma primes_ok (T : ℕ) : Primes (primes T) := fun _ hp => (mem_filter.mp hp).2

lemma covers (t : X ≤ T) : Covers (primes T) X :=
  fun _ hp d => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,d.trans t⟩,hp⟩
end PairBound.Correlation

-- LawBase.lean
/-! A finite observability model. At p we record the residue when
it belongs to the selected mask. All other residues look alike.
The score may be any bounded function of the complete record. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

abbrev Masks := ℕ → Finset ℕ
abbrev Record := Finset (ℕ × ℕ)
abbrev Test := Record → ℝ

def Valid (k : ℕ) (f : Masks) (P : Finset ℕ) :=
  Primes P ∧ ∀ p ∈ P, f p ⊆ range (p^k)
def Bounded (F : Test) (B : ℝ) := ∀ s, |F s| ≤ B
def emit (k : ℕ) (f : Masks) (P : Finset ℕ) (n : ℕ) : Record :=
  (P.filter fun p => n%(p^k) ∈ f p).image (fun p => (p,n%(p^k)))
def put (p t : ℕ) (F : Test) : Test := fun s => F (insert (p,t) s)
def change (p t : ℕ) (F : Test) : Test := put p t F - F

def ideal (k : ℕ) (f : Masks) (P : Finset ℕ) (F : Test) : ℝ :=
  if hp : P.Nonempty then
    let p := P.max' hp
    let Q := P.erase p
    (1 - (f p).card/(p:ℝ)^k)*ideal k f Q F +
      (∑ t ∈ f p, ideal k f Q (put p t F))/(p:ℝ)^k
  else F ∅
termination_by P.card
decreasing_by all_goals exact card_erase_lt_of_mem (max'_mem P hp)

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

lemma Valid.sub (h : Valid k f P) (s : Q ⊆ P) : Valid k f Q :=
  ⟨h.1.sub s,fun q hq => h.2 q (s hq)⟩

lemma Bounded.diff (h : Bounded F B) (p t : ℕ) : Bounded (change p t F) (2*B) :=
  fun s => (abs_sub _ _).trans ((add_le_add (h (insert (p,t) s)) (h s)).trans_eq (two_mul B).symm)

lemma Bounded.nonneg (h : Bounded F B) : 0 ≤ B := (abs_nonneg _).trans (h ∅)

lemma ideal_zero (k : ℕ) (f : Masks) (F : Test) : ideal k f ∅ F = F ∅ := by
  rw [ideal, dite_eq_right (by simp)]

lemma ideal_step (k : ℕ) (f : Masks) (F : Test) (top : ∀ q ∈ P, q < p) :
    ideal k f (insert p P) F = (1 - (f p).card/(p:ℝ)^k)*ideal k f P F +
      (∑ t ∈ f p, ideal k f P (put p t F))/(p:ℝ)^k := by
  have h := insert_nonempty p P
  have e : (insert p P).max' h = p := by
    apply le_antisymm _ (le_max' _ _ (mem_insert_self ..))
    obtain eq|u := mem_insert.mp (max'_mem _ h)
    · exact eq.le
    exact (top _ u).le
  rw [ideal,dite_eq_left h]
  simp only [e,erase_insert (show p ∉ P from fun u => (top p u).false)]

lemma ideal_sub (k : ℕ) (f : Masks) (P : Finset ℕ) (F G : Test) :
    ideal k f P (F-G) = ideal k f P F - ideal k f P G := by
  induction P using induction_on_max generalizing F G with
  | empty => simp [ideal_zero]
  | insert p P top ih =>
    have e (t : ℕ) : put p t (F-G) = put p t F - put p t G := rfl
    simp only [ideal_step _ _ _ top,e,ih,sum_sub_distrib]
    ring

lemma ideal_diff (k : ℕ) (f : Masks) (F : Test) (top : ∀ q ∈ P, q < p) :
    ideal k f (insert p P) F = ideal k f P F +
      ∑ t ∈ f p, ideal k f P (change p t F)/(p:ℝ)^k := by
  rw [ideal_step k f F top]
  simp only [change,ideal_sub,div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma ideal_le (v : Valid k f P) (h : Bounded F B) : |ideal k f P F| ≤ B := by
  induction P using induction_on_max generalizing F with
  | empty => rw [ideal_zero];exact h ∅
  | insert p P top ih =>
    have sub := v.sub (subset_insert p P)
    have pp := (v.1 p (mem_insert_self ..)).pos
    have w : ((f p).card:ℝ) ≤ (p:ℝ)^k := by
      exact_mod_cast (card_le_card (v.2 p (mem_insert_self ..))).trans_eq (card_range _)
    have a : 0 ≤ 1 - (f p).card/(p:ℝ)^k :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr w)
    rw [ideal_step _ _ _ top]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg a,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^k)]
    have u : |∑ t ∈ f p, ideal k f P (put p t F)| ≤ (f p).card*B := by
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans (b:=∑ _ ∈ f p, B)
      · exact sum_le_sum (fun t _ => ih sub (fun s => h (insert (p,t) s)))
      rw [sum_const,nsmul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih sub h) a)
      (div_le_div_of_nonneg_right u (by positivity))).trans_eq (by ring)

end
end PairBound.Law

-- LawScore.lean
/-! An exact split by a new prime. The discrepancy on the right
is evaluated on progressions with a smaller population. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

def slice (k p b t : ℕ) (S : Finset ℕ) := S.filter fun i => (b+i)%(p^k) = t

def total (k : ℕ) (f : Masks) (P : Finset ℕ) (b : ℕ) (S : Finset ℕ) (F : Test) :=
  ∑ i ∈ S, F (emit k f P (b+i))

def error (k : ℕ) (f : Masks) (P : Finset ℕ) (b N d : ℕ) (S : Finset ℕ) (F : Test) :=
  total k f P b S F - N/(d:ℝ)^k*ideal k f P F

lemma split_sum (b k p : ℕ) (f : Masks) (S : Finset ℕ) (Z : ℕ → ℕ → ℝ) :
    (∑ t ∈ f p, ∑ i ∈ slice k p b t S, Z i t) =
      ∑ i ∈ S, if (b+i)%(p^k) ∈ f p then Z i ((b+i)%(p^k)) else 0 := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

lemma total_step (k b p : ℕ) (f : Masks) (P S : Finset ℕ) (F : Test) :
    total k f (insert p P) b S F = total k f P b S F +
      ∑ t ∈ f p, total k f P b (slice k p b t S) (change p t F) := by
  unfold total
  rw [split_sum b k p f S (fun i t => change p t F (emit k f P (b+i))),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : (b+i)%(p^k) ∈ f p
  · simp [emit,filter_insert,h,change,put]
  simp [emit,filter_insert,h]

lemma error_step (k b N d : ℕ) (f : Masks) (S : Finset ℕ) (F : Test) (top : ∀ q ∈ P, q < p) :
    error k f (insert p P) b N d S F = error k f P b N d S F +
      ∑ t ∈ f p, error k f P b N (d*p) (slice k p b t S) (change p t F) := by
  unfold error
  rw [total_step,ideal_diff _ _ _ top,mul_add,mul_sum,sum_sub_distrib]
  have e (t : ℕ) : (N:ℝ)/(d:ℝ)^k*(ideal k f P (change p t F)/(p:ℝ)^k) =
      (N:ℝ)/(↑(d*p:ℕ):ℝ)^k*ideal k f P (change p t F) := by
    rw [Nat.cast_mul,mul_pow]
    ring
  simp only [e];ring

lemma refine (hp : Nat.Coprime (d^k) (p^k)) (lt : t < p^k) (b N z : ℕ) :
    ∃ a, slice k p b t (ap b N (d^k) z) = ap b N ((d*p)^k) a := by
  obtain ⟨a,ha⟩ := Translate.ap_refine (z:=z) (r:=t) hp
  refine ⟨a,?_⟩
  ext i
  simp only [slice,ap,mem_filter,mul_pow,← ha,and_assoc]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt lt]

end
end PairBound.Law

-- LawSpill.lean
/-! Only count configurations whose final prime takes the product
past both cutoffs. Each deletion takes it back below the first one. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

def edge (T : ℕ) (A : Finset ℕ) := ∀ p ∈ A, rad (A.erase p) ≤ T
def late (T Y : ℕ) (A : Finset ℕ) := Y < rad A ∧ edge T A
def present (k : ℕ) (f : Masks) (A : Finset ℕ) (n : ℕ) :=
  ∀ q ∈ A, n%(q^k) ∈ f q

def tally (k : ℕ) (f : Masks) (T Y : ℕ) (A P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if late T Y (A ∪ U) ∧ present k f U n then (2:ℝ)^U.card else 0

def spill (k : ℕ) (f : Masks) (T Y : ℕ) (A P : Finset ℕ) (b : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, tally k f T Y A P (b+i)

lemma spill_nn : 0 ≤ spill k f T Y A P b S :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> positivity))

lemma spill_large (h : late T Y A) : (S.card:ℝ) ≤ spill k f T Y A P b S := by
  have a (i : ℕ) : 1 ≤ tally k f T Y A P (b+i) := by
    unfold tally
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> positivity)
      (mem_powerset.mpr (empty_subset P)))
    simp [h,present]
  have e := sum_le_sum (s:=S) (fun i _ => a i)
  simpa [spill] using e

lemma tally_step (k T Y n : ℕ) (f : Masks) (A : Finset ℕ) (out : p ∉ P) :
    tally k f T Y A (insert p P) n = tally k f T Y A P n +
      if n%(p^k) ∈ f p then 2*tally k f T Y (insert p A) P n else 0 := by
  unfold tally
  rw [sum_powerset_insert out]
  congr 1
  have e (U : Finset ℕ) : A ∪ insert p U = insert p A ∪ U := by ext; simp
  by_cases h : n%(p^k) ∈ f p
  · rw [ite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro U hu
    have m : p ∉ U := fun t => out (mem_powerset.mp hu t)
    have v : present k f (insert p U) n ↔ present k f U n := by simp [present,h]
    simp only [e,v,card_insert_of_notMem m,pow_succ']
    rw [mul_ite,mul_zero]
  simp [present,h]

lemma spill_step (k T Y b : ℕ) (f : Masks) (A S : Finset ℕ) (out : p ∉ P) :
    spill k f T Y A (insert p P) b S = spill k f T Y A P b S +
      ∑ t ∈ f p, 2*spill k f T Y (insert p A) P b (slice k p b t S) := by
  unfold spill
  simp only [mul_sum]
  rw [split_sum b k p f S (fun i _ => 2*tally k f T Y (insert p A) P (b+i)),← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => tally_step _ _ _ _ _ _ out)

lemma new_edge (price : rad A ≤ T) (sorted : ∀ q ∈ A, p < q) :
    edge T (insert p A) := by
  have out : p ∉ A := fun t => (sorted p t).false
  intro q hq
  obtain rfl|u := mem_insert.mp hq
  · rwa [erase_insert out]
  rw [erase_insert_of_ne (sorted q u).ne,rad,prod_insert
    (show p ∉ A.erase q from fun t => out (mem_of_mem_erase t))]
  apply le_trans _ price
  exact (Nat.mul_le_mul_right _ (sorted q u).le).trans_eq (mul_prod_erase _ (fun x => x) u)

end
end PairBound.Law

-- LawBill.lean
/-! The absolute error allowance per residue class is 3 C / d^α.
This is enough for rounding below Y and for the expected size after T. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

structure Funds (k N T Y : ℕ) (C α : ℝ) : Prop where
  nn : 0 ≤ C
  round : ∀ d : ℕ, 0 < d → d ≤ Y → 1 ≤ C/(d:ℝ)^α
  tail : ∀ d : ℕ, T < d → (N:ℝ)/(d:ℝ)^k ≤ C/(d:ℝ)^α

def reserve (f : Masks) (P : Finset ℕ) (α : ℝ) :=
  ∏ p ∈ P, (1 + 2*((f p).card:ℝ)/(p:ℝ)^α)

def charge (f : Masks) (P : Finset ℕ) (d : ℕ) (C α : ℝ) :=
  3*(C/(d:ℝ)^α)*reserve f P α

def budget (k : ℕ) (f : Masks) (T Y : ℕ) (C α : ℝ) (A P : Finset ℕ) (b : ℕ) (S : Finset ℕ) :=
  charge f P (rad A) C α + spill k f T Y A P b S

lemma funding (cp : 0 ≤ C) : 3*(C/(rad A:ℝ)^α) + spill k f T Y A P b Q ≤
    budget k f T Y C α A P b Q := by
  apply add_le_add_left
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_prod₀ (fun p _ => le_add_of_nonneg_right (by positivity))

lemma cost_step (α C : ℝ) (d : ℕ) (f : Masks) (out : p ∉ P) :
    charge f (insert p P) d C α = charge f P d C α +
      ∑ _ ∈ f p, 2*charge f P (d*p) C α := by
  rw [sum_const,nsmul_eq_mul]
  unfold charge reserve
  rw [prod_insert out,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma budget_step (k b T Y : ℕ) (f : Masks) (S A : Finset ℕ) (C α : ℝ)
    (out : p ∉ P) (fresh : p ∉ A) :
    budget k f T Y C α A (insert p P) b S = budget k f T Y C α A P b S +
      ∑ t ∈ f p, 2*budget k f T Y C α (insert p A) P b (slice k p b t S) := by
  have e : rad (insert p A) = rad A*p := by rw [rad,prod_insert fresh,mul_comm];rfl
  unfold budget
  rw [cost_step _ _ _ _ out,spill_step _ _ _ _ _ _ _ out,e]
  simp only [mul_add,sum_add_distrib]
  ring

end
end PairBound.Law

-- LawStop.lean
/-! Two ways a branch terminates. With no remaining primes, only
rounding matters. Otherwise the boundary cost pays for the observed hits. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

lemma rough (v : Valid k f P) (h : Bounded F B) :
    |error k f P b N d S F| ≤ B*(S.card + (N:ℝ)/(d:ℝ)^k) := by
  have t : |total k f P b S F| ≤ B*S.card := by
    apply (abs_sum_le_sum_abs ..).trans
    exact (sum_le_sum (s:=S) (fun i _ => h (emit k f P (b+i)))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
  unfold error
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/(d:ℝ)^k),mul_add B,mul_comm B (_/_)]
  exact add_le_add t (mul_le_mul_of_nonneg_left (ideal_le v h) (by positivity))

lemma complete (c : Funds k N T Y C α) (h : Bounded F B)
    (small : rad A ≤ Y) (dp : 0 < rad A)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f ∅ b N (rad A) S F| ≤ B*budget k f T Y C α A ∅ b S := by
  have r := c.round _ dp small
  have u := apBounds b N ((rad A)^k) z (by positivity)
  rw [Nat.cast_pow,← s] at u
  have low : |(S.card:ℝ)-N/(rad A:ℝ)^k| ≤ 1 := by rw [abs_le];constructor <;> linarith
  have w : (1:ℝ) ≤ budget k f T Y C α A ∅ b S := by
    apply le_trans _ (funding c.nn)
    linarith [spill_nn (k:=k) (f:=f) (A:=A) (P:=∅) (b:=b) (S:=S) (T:=T) (Y:=Y)]
  have e : total k f ∅ b S F = (S.card:ℝ)*F ∅ := by
    simp [total,emit]
  rw [error,e,ideal_zero,← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul (h ∅) (low.trans w) (abs_nonneg _) h.nonneg

lemma stop (c : Funds k N T Y C α) (h : Bounded F B)
    (v : Valid k f P) (large : T < rad A) (e : edge T A)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f P b N (rad A) S F| ≤ B*budget k f T Y C α A P b S := by
  apply (rough v h).trans
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  apply le_trans _ (funding c.nn)
  have t := c.tail _ large
  have q := spill_nn (k:=k) (f:=f) (A:=A) (P:=P) (b:=b) (S:=S) (T:=T) (Y:=Y)
  rcases lt_or_ge Y (rad A) with l|l
  · have a := spill_large (k:=k) (f:=f) (P:=P) (b:=b) (S:=S) (A:=A) (T:=T) (Y:=Y) ⟨l,e⟩
    linarith [show 0 ≤ (N:ℝ)/(rad A:ℝ)^k by positivity]
  have dp : 0 < rad A := by omega
  have u := (apBounds b N ((rad A)^k) z (by positivity)).2
  rw [Nat.cast_pow,← s] at u
  linarith [c.round _ dp l]

end
end PairBound.Law

-- LawTree.lean
/-! Descending-prime inclusion and exclusion with a stopping rule.
The test function can read every retained prime and residue. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

theorem tree (c : Funds k N T Y C α) (ty : T ≤ Y) (h : Bounded F B) (v : Valid k f P)
    (pr : Primes A) (e : edge T A) (sort : ∀ p ∈ P, ∀ q ∈ A, p < q)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f P b N (rad A) S F| ≤ B*budget k f T Y C α A P b S := by
  induction P using induction_on_max generalizing A S z F B with
  | empty =>
    rcases le_or_gt (rad A) T with small|large
    · exact complete c h (small.trans ty) pr.pos s
    exact stop c h v large e s
  | insert p P top ih =>
    rcases le_or_gt (rad A) T with small|large
    case inr => exact stop c h v large e s
    have out : p ∉ P := fun u => (top p u).false
    have sep := sort p (mem_insert_self ..)
    have fresh : p ∉ A := fun u => (sep p u).false
    have pp := v.1 p (mem_insert_self ..)
    have sub := v.sub (subset_insert p P)
    have sorted (r) (hr : r ∈ P) := sort r (mem_insert_of_mem hr)
    have a := ih h sub pr e sorted s
    have cop := (pp.coprime_iff_not_dvd.mpr (mt (pr.mem pp).mp fresh)).symm.pow k k
    have val (t) (ht : t ∈ f p) :
        |error k f P b N (rad A*p) (slice k p b t S) (change p t F)| ≤
          B*(2*budget k f T Y C α (insert p A) P b (slice k p b t S)) := by
      obtain ⟨r,ref⟩ := refine cop (mem_range.mp (v.2 p (mem_insert_self ..) ht)) b N z
      rw [← s] at ref
      have add : rad (insert p A) = rad A*p := by rw [rad,prod_insert fresh,mul_comm];rfl
      rw [← add] at ref ⊢
      have prev : Primes (insert p A) := fun q u =>
        (mem_insert.mp u).elim (fun w => w.symm ▸ pp) (pr q)
      rw [← mul_assoc,mul_comm B]
      exact ih (h.diff p t) sub prev (new_edge small sep)
        (fun q hq r hr => (mem_insert.mp hr).elim (fun z => z.symm ▸ top q hq) (sorted q hq r)) ref
    rw [error_step _ _ _ _ _ _ _ top,budget_step _ _ _ _ _ _ _ _ _ out fresh,
      mul_add B,mul_sum]
    exact (abs_add_le ..).trans (add_le_add a ((abs_sum_le_sum_abs ..).trans (sum_le_sum val)))

theorem approximate (c : Funds k N T Y C α) (ty : T ≤ Y) (h : Bounded F 1)
    (v : Valid k f P) (b : ℕ) :
    |total k f P b (range N) F - N*ideal k f P F| ≤
      3*C*reserve f P α + spill k f T Y ∅ P b (range N) := by
  have s : range N = ap b N ((rad ∅)^k) 0 := by ext i; simp [ap,rad,Nat.ModEq,Nat.mod_one]
  have u := tree c ty h v (A:=∅) (by simp [Primes]) (by simp [edge]) (by simp) s
  simpa [error,rad,budget,charge] using u

end
end PairBound.Law

-- LawReserve.lean
/-! A sublinear cost in the maximum number of observed residues.
The bound is independent of the number of primes used. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {x β L : ℝ}

lemma damp (xp : 0 ≤ x) (low : 1/2 ≤ β) (hi : β ≤ 1) :
    1+x ≤ exp (2*x^β) := by
  have small : x ≤ 2*x^β+(x^β)^2 := by
    rcases le_or_gt x 1 with l|l
    · have t : x ≤ x^β := by
        rcases eq_or_lt_of_le xp with e|e
        · exact e ▸ (by positivity)
        exact le_trans (rpow_one x).symm.le (rpow_le_rpow_of_exponent_ge e l hi)
      linarith [sq_nonneg (x^β)]
    have t : x ≤ (x^β)^2 := by
      rw [← rpow_natCast,← Real.rpow_mul xp]
      exact le_trans (rpow_one x).symm.le (rpow_le_rpow_of_exponent_le l.le (by push_cast;linarith))
    linarith [show 0 ≤ x^β by positivity]
  rw [two_mul,exp_add,← sq]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (add_one_le_exp (x^β)) 2)
  linarith

def decay (a : ℝ) (p : ℕ) := 1/(p:ℝ)^a
def cost (a : ℝ) := ∑' n, decay a n

lemma reserve_bound (low : 1/2 ≤ β) (hi : β ≤ 1) (lt : 1 < α*β)
    (lp : 0 ≤ L) (size : ∀ p ∈ P, ((f p).card:ℝ) ≤ L) :
    reserve f P α ≤ exp (2*(2*L)^β*cost (α*β)) := by
  have bp : 0 ≤ β := by linarith
  have s : Summable (decay (α*β)) := Real.summable_one_div_nat_rpow.mpr lt
  have k := s.sum_le_tsum P (fun n _ => by unfold decay;positivity)
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k
    (by positivity : 0 ≤ 2*(2*L)^β)))
  rw [mul_sum,exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  apply (damp (by positivity) low hi).trans
  apply exp_le_exp.mpr
  unfold decay
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← mul_div_assoc,← mul_div_assoc,mul_one]
  gcongr
  exact size p hp

end
end PairBound.Law

-- LawGrowth.lean
/-! When the number of residues grows like a power of log X,
the product of the local costs still fits in a single slack power. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Filter
variable {β γ D : ℝ}

lemma sublinear (D : ℝ) (lt : γ < 1) :
    ∀ᶠ j : ℕ in atTop, exp (D*(j:ℝ)^γ) ≤ (2:ℝ)^j := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := (tendsto_rpow_atTop (sub_pos.mpr lt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (D/log 2)),eventually_gt_atTop 0] with j dj jp
  have x : D ≤ (j:ℝ)^(1-γ)*log 2 := (div_le_iff₀ lp).mp dj
  have u : D*(j:ℝ)^γ ≤ (j:ℝ)*log 2 := by
    apply (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ (j:ℝ)^γ)).trans_eq
    rw [mul_right_comm,← rpow_add (by positivity),sub_add_cancel,rpow_one]
  exact (exp_le_exp.mpr u).trans_eq (by rw [exp_nat_mul,exp_log (by norm_num)])

theorem grow (lo : 1/2 ≤ β) (hi : β ≤ 1) (lt : 1 < α*β)
    (g : γ*β < 1) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Finset ℕ) (f : Masks),
      (∀ p ∈ P, ((f p).card:ℝ) ≤ D*(j:ℝ)^γ) → reserve f P α ≤ (2:ℝ)^j := by
  let K := 2*(2*D)^β*cost (α*β)
  filter_upwards [sublinear K g] with j big
  intro P f size
  apply (reserve_bound lo hi lt (by positivity) size).trans
  apply le_trans _ big
  apply le_of_eq
  congr 1
  rw [← mul_assoc 2,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)]
  unfold K
  ring

def slack (k : ℕ) := 1/(4*((423*k:ℕ):ℝ))
def slope (k : ℕ) := 1+4*slack k
def growth (k : ℕ) := 1+slack k

lemma slack_bounds (kp : 1 ≤ k) : 0 < slack k ∧ slack k < 1/4 := by
  have t : 1 < ((423*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 423*k)
  refine ⟨by unfold slack;positivity,?_⟩
  unfold slack
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem sized (kp : 1 ≤ k) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Finset ℕ) (f : Masks),
      (∀ p ∈ P, ((f p).card:ℝ) ≤ D*(j:ℝ)^growth k) → reserve f P (slope k) ≤ (2:ℝ)^j := by
  obtain ⟨a,b⟩ := slack_bounds kp
  apply grow (β:=1-2*slack k) (by linarith) (by linarith) _ _ dp
  · unfold slope
    nlinarith
  unfold growth
  nlinarith

end
end PairBound.Law

-- LawScales.lean
/-! Scale the abstract estimate for square divisors. Cut the product
at R^(286k) and pay for rounded counts up to R^(423k). -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {R j : ℕ}

lemma price_eq (kp : 1 ≤ k) (rp : 1 ≤ R) :
    ((↑(R^(423*k):ℕ):ℝ))^slope k = (R:ℝ)^(423*k+1) := by
  have p : (0:ℝ) < ↑(423*k:ℕ) := by positivity
  rw [Nat.cast_pow,← rpow_natCast_mul (by positivity)]
  have e : (↑(423*k:ℕ):ℝ)*slope k = (↑(423*k+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    unfold slope slack
    field_simp
  rw [e,rpow_natCast]

lemma cost_tail (kp : 1 ≤ k) (rp : 1 ≤ R) (h : R^(286*k) < d) :
    (R:ℝ)^(286*k-1) ≤ (d:ℝ)^(2-slope k) := by
  obtain ⟨a,b⟩ := slack_bounds kp
  have r : (1:ℝ) ≤ R := by exact_mod_cast rp
  have t : (R:ℝ)^(286*k) ≤ d := by exact_mod_cast h.le
  apply le_trans _ (rpow_le_rpow (by positivity) t (by unfold slope;linarith))
  rw [← rpow_natCast_mul (by positivity),← rpow_natCast R (286*k-1)]
  apply rpow_le_rpow_of_exponent_le r
  rw [Nat.cast_sub (by omega : 1 ≤ 286*k),Nat.cast_one]
  unfold slope slack
  have l : ((286*k:ℕ):ℝ) ≤ (↑(423*k:ℕ):ℝ) := by exact_mod_cast (by omega : 286*k ≤ 423*k)
  have p : (0:ℝ) < ↑(423*k:ℕ) := by positivity
  field_simp
  linarith

theorem funds (kp : 1 ≤ k) (rp : 1 ≤ R) (nx : N ≤ R^(709*k)) :
    Funds 2 N (R^(286*k)) (R^(423*k)) ((R:ℝ)^(423*k+1)) (slope k) := by
  have a := (slack_bounds kp).1
  refine ⟨by positivity,?_,?_⟩
  · intro d dp small
    rw [one_le_div (by positivity),← price_eq kp rp]
    exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr small) (by unfold slope;linarith)
  intro d h
  have dp : 0 < d := by omega
  have u := cost_tail kp rp h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (R:ℝ)^(709*k)*(d:ℝ)^slope k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nx) (by positivity)
    _ = (R:ℝ)^(423*k+1)*((R:ℝ)^(286*k-1)*(d:ℝ)^slope k) := by
      rw [← mul_assoc,← pow_add,show 423*k+1+(286*k-1)=709*k by omega]
    _ ≤ (R:ℝ)^(423*k+1)*((d:ℝ)^(2-slope k)*(d:ℝ)^slope k) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity),sub_add_cancel,rpow_two]

end
end PairBound.Law

-- LawRows.lean
/-! Coefficients a lie in [0,R]. Shifts are R^z a. Each observed
residue carries a prime square witness at one of these shifts. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def mask (G : ℕ) (H : Finset ℕ) : Masks := fun p => H.image fun a => (G*a)%(p^2)

lemma mask_valid (G : ℕ) (H : Finset ℕ) (u : Primes P) : Valid 2 (mask G H) P := by
  refine ⟨u,?_⟩
  intro p hp t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (Nat.mod_lt _ (pow_pos (u p hp).pos _))

lemma mask_card (G p : ℕ) (H : Finset ℕ) : (mask G H p).card ≤ H.card := card_image_le

structure Row (k R z n a q : ℕ) : Prop extends Witness (R^(137*k)) (R^(709*k)) n (R^z*a) q where
  coeff : a ≤ R
  lt : R^z*a < n

lemma row_of_hit (cap : ∀ a ∈ H, a ≤ R) (lo : ∀ a ∈ H, R^z*a < n)
    (hi : n ≤ R^(709*k)) (pr : q.Prime) (big : R^(137*k) < q)
    (h : n%(q^2) ∈ mask (R^z) H q) : ∃ a, Row k R z n a q := by
  obtain ⟨a,mem,e⟩ := mem_image.mp h
  have an := lo a mem
  have dv := (Nat.modEq_iff_dvd' an.le).mp e
  have sm := Nat.le_of_dvd (by omega : 0 < n-R^z*a) ((dvd_pow_self q (by decide : 2 ≠ 0)).trans dv)
  exact ⟨a,⟨pr,big,by omega,e⟩,cap a mem,an⟩

lemma Row.unit (s : Deck k j R) (u : Row k R z n a q) (ne : a ≠ c) (cr : c ≤ R) :
    ¬(q:ℤ) ∣ (n:ℤ)-↑(R^z*c:ℕ) := by
  obtain ⟨_,_,w⟩ := s.setup
  have rp := s.big
  have kp := s.kp
  have p : R ≤ R^(137*k) := Nat.le_self_pow (by omega : 137*k ≠ 0) _
  intro d
  have e := u.hit.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
  exact apart w.power (by omega) p ne u.coeff cr z q u.prime u.large
    (e.trans (Nat.modEq_iff_dvd.mpr d).symm)

lemma Row.div (u : Row k R z n a q) : q^2 ∣ n-R^z*a :=
  (Nat.modEq_iff_dvd' u.lt.le).mp u.hit

lemma Row.pair (u : Row k R z n a q) (v : Row k R z n a r) (qr : q ≠ r) :
    (q*r)^2 ∣ n-R^z*a := by
  rw [mul_pow]
  exact (((Nat.coprime_primes u.prime v.prime).mpr qr).pow 2 2).mul_dvd_of_dvd_of_dvd u.div v.div

structure Duo (k R z n a b q r : ℕ) : Prop where
  first : Row k R z n a q
  second : Row k R z n b r
  qr : q ≠ r
  big : R^(423*k) < q*r

lemma Duo.ne (s : Deck k j R) (u : Duo k R z n a b q r) (hi : n ≤ R^(709*k)) :
    a ≠ b := by
  rintro rfl
  have rp := s.pos
  have l := u.first.lt
  have e := Nat.le_of_dvd (by omega : 0 < n-R^z*a) (u.first.pair u.second u.qr)
  have bound := Nat.pow_lt_pow_left u.big (by decide : 2 ≠ 0)
  rw [← pow_mul] at bound
  have g := Nat.pow_le_pow_right rp (by omega : 709*k ≤ 423*k*2)
  omega

structure Trio (k R z n a b c q r t : ℕ) : Prop where
  first : Row k R z n a q
  second : Row k R z n b r
  third : Row k R z n c t
  qr : q ≠ r
  qt : q ≠ t
  rt : r ≠ t
  minq : t ≤ q
  minr : t ≤ r
  small : q*r ≤ R^(286*k)

lemma Trio.distinct (s : Deck k j R) (u : Trio k R z n a b c q r t) (hi : n ≤ R^(709*k)) :
    a ≠ c ∨ b ≠ c := by
  by_contra! e
  obtain ⟨u1,u2⟩ := e
  subst a b
  have cp := ((Nat.coprime_primes u.first.prime u.third.prime).mpr u.qt).mul_left
    ((Nat.coprime_primes u.second.prime u.third.prime).mpr u.rt)
  have dv := (cp.pow 2 2).mul_dvd_of_dvd_of_dvd (u.first.pair u.second u.qr) u.third.div
  rw [← mul_pow] at dv
  have l := u.first.lt
  have e := Nat.le_of_dvd (by omega : 0 < n-R^z*c) dv
  have low := Nat.mul_le_mul (Nat.mul_le_mul u.first.large.le u.second.large.le) u.third.large.le
  have p := Nat.pow_le_pow_left low 2
  rw [← pow_add,← pow_add,← pow_mul] at p
  have kp := s.kp
  have rp := s.big
  have g := Nat.pow_lt_pow_right (by omega : 1 < R) (by omega : 709*k < (137*k+137*k+137*k)*2)
  omega

end
end PairBound.Law

-- LawCases.lean
/-! Every late configuration has one, two or three large primes.
For three of them the product of the larger two lies below T. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma late_big (h : late (R^(286*k)) (R^(423*k)) A) (p : ℕ) (hp : p ∈ A) :
    R^(137*k) < p := by
  by_contra! small
  have u := Nat.mul_le_mul small (h.2 p hp)
  simp only [rad, mul_prod_erase _ (fun x => x) hp,← pow_add,
    show 137*k+286*k=423*k by omega] at u
  exact h.1.not_ge u

lemma late_rest (s : Deck k j R) (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) (ht : t ∈ A) : (A.erase t).card ≤ 2 := by
  by_contra! many
  obtain ⟨q,hq,r,hr,p,hp,qr,qp,rp⟩ := two_lt_card.mp many
  have sub : ({q,r,p} : Finset ℕ) ⊆ A.erase t := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hq,hr,hp⟩
  have e := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x : ℕ => x) sub
    (fun x hx _ => (pr x (mem_of_mem_erase hx)).pos)
  rw [prod_insert (by simp [qr,qp]),prod_insert (by simp [rp]),prod_singleton] at e
  have a := Nat.mul_le_mul (late_big h q (mem_of_mem_erase hq)).le (Nat.mul_le_mul
    (late_big h r (mem_of_mem_erase hr)).le (late_big h p (mem_of_mem_erase hp)).le)
  rw [← pow_add,← pow_add] at a
  have kp := s.kp
  have pos := s.big
  exact (Nat.pow_lt_pow_right (by omega : 1 < R)
    (by omega : 286*k < 137*k+(137*k+137*k))).not_ge (a.trans (e.trans (h.2 t ht)))

lemma late_size (s : Deck k j R) (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) : A.card ≤ 3 := by
  rcases A.eq_empty_or_nonempty with e|⟨p,hp⟩
  · simp [e]
  rw [← card_erase_add_one hp];exact Nat.succ_le_succ (late_rest s h pr hp)

def Large (k R z n : ℕ) :=
  (∃ a q, Row k R z n a q ∧ R^(423*k) < q) ∨
  (∃ a b q r, Duo k R z n a b q r) ∨
  (∃ a b c q r t, Trio k R z n a b c q r t)

lemma cases (s : Deck k j R) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k))
    (h : late (R^(286*k)) (R^(423*k)) A)
    (pr : Primes A) (hit : present 2 (mask (R^z) H) A n) : Large k R z n := by
  have non : A.Nonempty := by
    by_contra! e
    have u : 1 ≤ R^(423*k) := Nat.one_le_pow _ _ s.pos
    have v := h.1
    rw [e,rad,prod_empty] at v
    exact v.not_ge u
  let t := A.min' non
  have ht : t ∈ A := min'_mem A non
  have size := late_rest s h pr ht
  have make (q) (hq : q ∈ A) := row_of_hit cap lo hi (pr q hq) (late_big h q hq) (hit q hq)
  obtain ⟨c,ct⟩ := make t ht
  have l : R^(423*k) < t*rad (A.erase t) :=
    h.1.trans_eq (mul_prod_erase _ (fun x => x) ht).symm
  rcases le_or_gt (A.erase t).card 1 with small|big
  · rcases (A.erase t).eq_empty_or_nonempty with empty|ne
    · exact Or.inl ⟨c,t,ct,by simpa [empty,rad] using l⟩
    obtain ⟨r,eq⟩ := card_eq_one.mp (show (A.erase t).card = 1 by
      exact le_antisymm small (card_pos.mpr ne))
    have m := mem_erase.mp (show r ∈ A.erase t by rw [eq];simp)
    obtain ⟨b,br⟩ := make r m.2
    exact Or.inr (Or.inl ⟨c,b,t,r,ct,br,m.1.symm,by simpa [eq,rad] using l⟩)
  obtain ⟨q,r,qr,eq⟩ := card_eq_two.mp (show (A.erase t).card = 2 by omega)
  have qh := mem_erase.mp (show q ∈ A.erase t by rw [eq];simp)
  have rh := mem_erase.mp (show r ∈ A.erase t by rw [eq];simp)
  obtain ⟨a,aq⟩ := make q qh.2
  obtain ⟨b,br⟩ := make r rh.2
  exact Or.inr (Or.inr ⟨a,b,c,q,r,t,aq,br,ct,qr,qh.1,rh.1,
    min'_le _ _ qh.2,min'_le _ _ rh.2,by simpa [eq,rad,qr] using h.2 t ht⟩)

end
end PairBound.Law

-- LawPair.lean
/-! One huge prime uses only counting of multiples. A pair above
the upper cutoff is covered by the mixed determinant estimate. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma single (s : Deck k j R) (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, ∃ q, Row k R z n a q ∧ R^(423*k) < q) :
    S.card ≤ R^(286*k) := by
  have rp := s.pos
  have many (n) (hn : n ∈ S) : n ≤ R^(709*k) ∧ R^z*a < n ∧
      ∃ q > R^(423*k), q^2 ∣ n-R^z*a := by
    obtain ⟨q,h,big⟩ := hit n hn
    exact ⟨size n hn,h.lt,q,big,h.div⟩
  have m := ShiftGap.largeOne (X:=R^(709*k)) (B:=R^(423*k)) (by positivity) many
  push_cast at m
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at m
  have h : (S.card:ℝ) ≤ (R:ℝ)^(286*k) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(423*k))
    rw [← pow_add,show 286*k+423*k=709*k by omega]
    exact m
  exact_mod_cast h

lemma pair (s : Deck k j R) (vscale : z ≤ 709*k)
    (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, ∃ q r, Duo k R z n a b q r) :
    S.card ≤ R^(423*k+27) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have kp := s.kp
  have g := s.big
  choose! u v w using hit
  rcases S.eq_empty_or_nonempty with empty|⟨m,hm⟩
  · simp [empty]
  have ne := (w m hm).ne s (size m hm)
  have ar := (w m hm).first.coeff
  have br := (w m hm).second.coeff
  let y (n) := pt n (R^z*a) (R^z*b) (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) :=
    point_equation (w n hn).first.toWitness (w n hn).second.toWitness (w n hn).first.lt
      (w n hn).second.lt
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-↑(R^z*a:ℕ) :=
      int_factor (w n hn).first.toWitness (w n hn).first.lt
    have h := g n hn
    rw [e,g m hm] at h
    omega
  apply le_trans _ (Nat.pow_le_pow_right rp (by omega : 24*l+29 ≤ 423*k+27))
  have dh : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) = ↑(R^z:ℕ)*((b:ℤ)-a) := by push_cast;ring
  have nz : (b:ℤ)-a ≠ 0 := by omega
  have h0 : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) ≠ 0 := by rw [dh];exact mul_ne_zero (by positivity) nz
  apply Mixed.full p h0 (by omega : z ≤ 42*l) dh (by omega) _ one eq
  · intro n hn
    rw [scale]
    exact volume (w n hn).first.toWitness (w n hn).second.toWitness (by positivity) (w n hn).first.lt
      (w n hn).second.lt (size n hn)
  · intro n hn
    simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
    have h := (w n hn).big
    have up := Nat.pow_le_pow_left (h.le.trans (Nat.le_mul_of_pos_left _ rp)) 2
    rw [← pow_mul] at up
    exact (Nat.pow_le_pow_right rp (by omega : 42*l ≤ 423*k*2)).trans up
  intro n hn
  have lo : 2 ≤ R^(137*k) := le_trans (by omega : 2 ≤ R) (Nat.le_self_pow (by omega : 137*k ≠ 0) _)
  exact ⟨(coprime p.power lo (w n hn).first.prime (w n hn).first.large z).isCoprime,
    (coprime p.power lo (w n hn).second.prime (w n hn).second.large z).isCoprime⟩

end
end PairBound.Law

-- LawLevel.lean
/-! Measure the size of the two larger primes by their product.
No comparability assumption is needed within a triple. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def span (k i m : ℕ) := i+m-(423*k+1)

structure Levels (k R i m q r t : ℕ) : Prop where
  ilo : 137*k ≤ i
  ihi : i ≤ 143*k
  mlo : 274*k ≤ m
  mhi : m ≤ 286*k
  tlo : R^i ≤ t
  thi : t ≤ R^(i+1)
  qlo : R^m ≤ q*r
  qhi : q*r ≤ R^(m+1)

lemma Trio.levels (s : Deck k j R) (u : Trio k R z n a b c q r t) :
    Levels k R (Nat.log R t) (Nat.log R (q*r)) q r t := by
  have pos := s.big
  have rp : 1 < R := by omega
  have t2 : t^2 ≤ R^(286*k) := by
    rw [sq];exact (Nat.mul_le_mul u.minq u.minr).trans u.small
  have tt : t ≤ R^(143*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,show 143*k*2=286*k by omega];exact t2
  have a := Nat.pow_log_le_self R u.third.prime.ne_zero
  have z := Nat.pow_log_le_self R (Nat.mul_pos u.first.prime.pos u.second.prime.pos).ne'
  have v : R^(274*k) ≤ q*r := by
    rw [show 274*k=137*k+137*k by omega,pow_add]
    exact Nat.mul_le_mul u.first.large.le u.second.large.le
  exact ⟨Nat.le_log_of_pow_le rp u.third.large.le,(Nat.pow_le_pow_iff_right rp).mp (a.trans tt),
    Nat.le_log_of_pow_le rp v,(Nat.pow_le_pow_iff_right rp).mp (z.trans u.small),
    a,(Nat.lt_pow_succ_log_self rp _).le,z,(Nat.lt_pow_succ_log_self rp _).le⟩

lemma Levels.det (u : Levels k R i m q r t) (s : Deck k j R) :
    Triple.cost 12 (R^span k i m) (R^(709*k-2*i)) < ((q*r)^2)^12 := by
  have rp := s.big
  have kp := s.kp
  obtain ⟨a,b,c,d,_,_,lo,_⟩ := u
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left lo 2) 12)
  change (26:ℕ).factorial*((R^span k i m)^157*(R^(709*k-2*i))^14) < _
  apply (Nat.mul_le_mul_right _ (show (26:ℕ).factorial ≤ R^1 by simpa using s.large)).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by unfold span;omega)

lemma Trio.same (s : Deck k j R) (u : Trio k R z n a b c q r t)
    (v : Trio k R z n' a b c q r t) (x : n ≤ R^(709*k)) (y : n' ≤ R^(709*k)) :
    n = n' := by
  have h := pair_mod u.first.toWitness u.second.toWitness v.first.toWitness v.second.toWitness u.qr
  have cop := (((Nat.coprime_primes u.first.prime u.third.prime).mpr u.qt).pow 2 2).mul_left
    (((Nat.coprime_primes u.second.prime u.third.prime).mpr u.rt).pow 2 2)
  have e := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h,u.third.hit.symm.trans v.third.hit⟩
  have pos := s.big
  have hi : R^(709*k) < q^2*r^2*t^2 := by
    apply (triple_high (by omega) s.kp (le_refl _)).trans_le
    rw [show (R^(137*k))^6 = (R^(137*k))^2*(R^(137*k))^2*(R^(137*k))^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left u.first.large.le _)
      (Nat.pow_le_pow_left u.second.large.le _)) (Nat.pow_le_pow_left u.third.large.le _)
  exact e.eq_of_lt_of_lt (x.trans_lt hi) (y.trans_lt hi)

end
end PairBound.Law

-- LawBin.lean
/-! A modular inverse-square estimate after fixing q and r. The
nonzero residue is needed at only one of these two primes. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma Trio.unit (s : Deck k j R) (v : Trio k R z n a b c q r t) (h : n ≤ R^(709*k)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (q*r)^2 ∧ R^(137*k) < p ∧ ¬(p:ℤ) ∣ (n:ℤ)-↑(R^z*c:ℕ) := by
  rcases v.distinct s h with e|e
  · exact ⟨q,v.first.prime,(dvd_mul_right q r).trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
      v.first.large,v.first.unit s e v.third.coeff⟩
  exact ⟨r,v.second.prime,(dvd_mul_left r q).trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
    v.second.large,v.second.unit s e v.third.coeff⟩

lemma bin (s : Deck k j R) {v : ℕ → ℕ} (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (u : ∀ n ∈ S, Trio k R z n a b c q r (v n))
    (lev : ∀ n ∈ S, Levels k R i m q r (v n))
    (same : ∀ n ∈ S, v n/R^span k i m = l) : S.card ≤ bill 13 R := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let U := R^span k i m
  let h := R^z*c
  let x (n) : ℤ := ↑(v n%U)
  let y (n) : ℤ := ↑((n-h)/(v n)^2:ℕ)
  let o : ℤ := ↑(U*l)
  have rp := s.pos
  have kp := s.kp
  have up : 0 < U := by unfold U;positivity
  have e (n) (hn : n ∈ S) : o+x n = v n := by
    unfold o x U
    rw [← Int.natCast_add,← same n hn,add_comm,Nat.mod_add_div]
  have a0 := u g hg
  obtain ⟨p,pr,dv,pl,unit⟩ := a0.unit s (sz g hg)
  have mod (n) (hn : n ∈ S) : (↑((q*r)^2:ℕ):ℤ) ∣ (o+x n)^2*y n-((g:ℤ)-h) := by
    have t := u n hn
    rw [e n hn,show y n = ↑((n-R^z*c)/(v n)^2:ℕ) from rfl,
      int_factor t.third.toWitness t.third.lt,show h=R^z*c from rfl,sub_sub_sub_cancel_right,mul_pow]
    exact Nat.modEq_iff_dvd.mp (pair_mod a0.first.toWitness a0.second.toWitness
      t.first.toWitness t.second.toWitness a0.qr)
  have w := lev g hg
  obtain ⟨il,ih,ml,mh,_⟩ := w
  have cap : U ≤ R^(137*k) := Nat.pow_le_pow_right rp (by unfold span;omega)
  apply inverse_square pr dv unit (x:=x) (y:=y)
    _ _ (cap.trans_lt pl) _ mod ((lev g hg).det s)
    rp (by positivity : 0 < R^(709*k)) (cap.trans (Nat.pow_le_pow_right rp (by omega)))
    (Nat.pow_le_pow_right rp (by omega)) s.tau
  · intro n _
    simp only [x,Int.natAbs_natCast]
    exact ⟨by positivity,(Nat.mod_lt _ up).le⟩
  · intro n hn
    have zt := (u n hn).third
    have lt : 0 < v n := zt.prime.pos
    rw [show y n = ↑((n-R^z*c)/(v n)^2:ℕ) from rfl,Int.natAbs_natCast]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (v n)^2 by positivity)
    rw [zt.factor zt.lt]
    apply le_trans (b:=R^(709*k)) ((Nat.sub_le ..).trans (sz n hn))
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (lev n hn).tlo 2))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  intro n hn n' hn' eq
  have wq : v n = v n' := by
    have w := e n hn
    rw [eq,e n' hn'] at w
    exact Int.ofNat_inj.mp w.symm
  have t := u n hn
  rw [wq] at t
  exact t.same s (u n' hn') (sz n hn) (sz n' hn')

end
end PairBound.Law

-- LawBands.lean
/-! Charge each pair by the product qr and a divisor of that product.
This avoids a third family of size intervals. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma Deck_cap (s : Deck k j R) : tauCap (R^(709*k)) R := by
  obtain ⟨u,e,h⟩ := s.setup
  exact fun d dp dx => h.tau d dp (dx.trans (Nat.pow_le_pow_right s.pos (by omega)))

lemma Deck_index (s : Deck k j R) : 286*k+1 ≤ R := by
  obtain ⟨u,e,h⟩ := s.setup
  have := h.index_bound
  omega

lemma band (s : Deck k j R) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (u : ∀ n ∈ S, ∃ q r t, Trio k R z n a b c q r t ∧ Levels k R i m q r t) :
    S.card ≤ R^(423*k+7) := by
  rcases S.eq_empty_or_nonempty with empty|⟨g,hg⟩
  · simp [empty]
  choose! x y v obs lev using u
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  let U := R^span k i m
  let key n := (x n*y n,v n/U)
  obtain ⟨il,ih,ml,mh,_⟩ := lev g hg
  have maps (n) (hn : n ∈ S) : key n ∈ Icc 1 (R^(m+1)) ×ˢ range (R^(i+1)/U+1) := by
    have w := obs n hn
    exact mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos w.first.prime.pos w.second.prime.pos,(lev n hn).qhi⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (lev n hn).thi))⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^3) ?_).trans
  · have up : R^(i+1)/U ≤ R^(i+1-span k i m) := by
      apply Nat.div_le_of_le_mul
      unfold U
      rw [← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    have cap : R^(i+1)/U+1 ≤ R^(i+1-span k i m+1) := by
      rw [pow_succ' R (i+1-span k i m)]
      have t := Nat.mul_le_mul_right (R^(i+1-span k i m)) (show 2 ≤ R by omega)
      have p : 0 < R^(i+1-span k i m) := by positivity
      omega
    rw [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by unfold span;omega)
  rintro ⟨d,l⟩ hd
  let T := S.filter fun n => key n = (d,l)
  have sub : T ⊆ S := filter_subset ..
  have on (n) (hn : n ∈ T) : x n*y n = d ∧ v n/U = l := Prod.mk.inj (mem_filter.mp hn).2
  have dm := mem_Icc.mp (mem_product.mp hd).1
  have di (n) (hn : n ∈ T) : x n ∈ d.divisors := Nat.mem_divisors.mpr
    ⟨⟨y n,(on n hn).1.symm⟩,by omega⟩
  apply (card_le_mul_card_image_of_maps_to di (bill 13 R) ?_).trans
  · have cap := Deck_cap s d (by omega) (dm.2.trans (Nat.pow_le_pow_right rp (by omega)))
    have u : bill 13 R ≤ R^2 := by
      rw [bill,show (13+2)^2*(2*R) = 450*R by ring,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul u cap).trans_eq (pow_succ R 2).symm
  intro q hq
  let V := T.filter fun n => x n = q
  have vt : V ⊆ T := filter_subset ..
  have eq (n) (hn : n ∈ V) : x n = q ∧ y n = d/q := by
    have e : x n = q := (mem_filter.mp hn).2
    refine ⟨e,?_⟩
    rw [← e,← (on n (vt hn)).1,Nat.mul_div_cancel_left _ (obs n (sub (vt hn))).first.prime.pos]
  apply bin s (z:=z) (q:=q) (r:=d/q) (a:=a) (b:=b) (c:=c) (i:=i) (m:=m) (l:=l) (v:=v)
    (fun n hn => sz n (sub (vt hn))) _ _ (fun n hn => (on n (vt hn)).2)
  · intro n hn
    rw [← (eq n hn).2,← (eq n hn).1]
    exact obs n (sub (vt hn))
  intro n hn
  rw [← (eq n hn).2,← (eq n hn).1]
  exact lev n (sub (vt hn))

end
end PairBound.Law

-- LawLarge.lean
/-! Sum over the two scales and up to three shifted offsets. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma select {τ : Type} (K : Finset τ) (g : ℕ → τ → Prop) (B : ℕ)
    (cover : ∀ n ∈ S, ∃ x ∈ K, g n x)
    (per : ∀ x ∈ K, ∀ V ⊆ S, (∀ n ∈ V, g n x) → V.card ≤ B) :
    S.card ≤ B*K.card := by
  rcases K.eq_empty_or_nonempty with e|h
  · have z : S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun n hn => by simpa [e] using cover n hn)
    simp [z]
  let _ : Nonempty τ := ⟨h.choose⟩
  choose! u hu ok using cover
  apply card_le_mul_card_image_of_maps_to hu
  intro x hx
  apply per x hx _ (filter_subset ..)
  intro n hn
  rw [← (mem_filter.mp hn).2]
  exact ok n (mem_filter.mp hn).1

lemma three (s : Deck k j R) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (h : ∀ n ∈ S, ∃ q r t, Trio k R z n a b c q r t) : S.card ≤ R^(423*k+9) := by
  let g (n : ℕ) (u : ℕ × ℕ) := ∃ q r t, Trio k R z n a b c q r t ∧ Levels k R u.1 u.2 q r t
  let K := range (286*k+1)
  apply (select (K ×ˢ K) g (R^(423*k+7)) _ _).trans
  · unfold K
    rw [card_product,card_range]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Deck_index s) (Deck_index s))).trans_eq
      (by rw [← sq,← pow_add])
  · intro n hn
    obtain ⟨q,r,t,v⟩ := h n hn
    have l := v.levels s
    have := l.ihi
    have := l.mhi
    exact ⟨(_, _),mem_product.mpr ⟨mem_range.mpr (by omega : Nat.log R t < 286*k+1),
      mem_range.mpr (by omega : Nat.log R (q*r) < 286*k+1)⟩,q,r,t,v,l⟩
  exact fun _ _ _ sub hit => band s (fun n hn => sz n (sub hn)) hit

def One (k R z n : ℕ) := ∃ a q, Row k R z n a q ∧ R^(423*k) < q
def Two (k R z n : ℕ) := ∃ a b q r, Duo k R z n a b q r
def Three (k R z n : ℕ) := ∃ a b c q r t, Trio k R z n a b c q r t

theorem large (s : Deck k j R) (vscale : z ≤ 709*k) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (obs : ∀ n ∈ S, Large k R z n) : S.card ≤ R^(423*k+32) := by
  let K := Icc 0 R
  have rp := s.pos
  have big := s.big
  have price : K.card ≤ R^2 := by unfold K;rw [Nat.card_Icc,Nat.sub_zero];nlinarith
  have ok {a n q} (u : Row k R z n a q) : a ∈ K :=
    mem_Icc.mpr ⟨Nat.zero_le _,u.coeff⟩
  let L := S.filter (One k R z)
  let M := S.filter (Two k R z)
  let U := S.filter (Three k R z)
  have sub : S ⊆ L ∪ M ∪ U := by
    intro n hn
    rcases obs n hn with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  have l : L.card ≤ R^(423*k+31) := by
    apply (select K (fun n a => ∃ q, Row k R z n a q ∧ R^(423*k) < q) (R^(286*k)) _ _).trans
    · apply (Nat.mul_le_mul_left _ price).trans
      rw [← pow_add];exact Nat.pow_le_pow_right rp (by omega)
    · intro n hn
      obtain ⟨a,q,u,v⟩ := (mem_filter.mp hn).2
      exact ⟨a,ok u,q,u,v⟩
    exact fun _ _ _ h => single s (fun n hn => sz n (mem_filter.mp (h hn)).1)
  have m : M.card ≤ R^(423*k+31) := by
    apply (select (K ×ˢ K) (fun n x => ∃ q r, Duo k R z n x.1 x.2 q r)
      (R^(423*k+27)) _ _).trans
    · rw [card_product]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul price price)).trans_eq (by simp only [← pow_add])
    · intro n hn
      obtain ⟨a,b,q,r,u⟩ := (mem_filter.mp hn).2
      exact ⟨(a,b),mem_product.mpr ⟨ok u.first,ok u.second⟩,q,r,u⟩
    exact fun _ _ _ h => pair s vscale (fun n hn => sz n (mem_filter.mp (h hn)).1)
  have u : U.card ≤ R^(423*k+31) := by
    apply (select (K ×ˢ K ×ˢ K) (fun n x => ∃ q r t, Trio k R z n x.1 x.2.1 x.2.2 q r t)
      (R^(423*k+9)) _ _).trans
    · rw [card_product,card_product]
      apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul price (Nat.mul_le_mul price price))).trans
      simp only [← pow_add];exact Nat.pow_le_pow_right rp (by omega)
    · intro n hn
      obtain ⟨a,b,c,q,r,t,u⟩ := (mem_filter.mp hn).2
      exact ⟨(a,b,c),mem_product.mpr ⟨ok u.first,mem_product.mpr ⟨ok u.second,ok u.third⟩⟩,q,r,t,u⟩
    exact fun _ _ _ h => three s (fun n hn => sz n (mem_filter.mp (h hn)).1)
  apply ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add l m)) u))).trans
  rw [pow_succ' R (423*k+31)]
  have t := Nat.mul_le_mul_right (R^(423*k+31)) (by omega : 3 ≤ R)
  omega

end
end PairBound.Law

-- LawCodes.lean
/-! Count possible late sets at a single integer by encoding each
as three observed primes with repetitions. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def reports (P : Finset ℕ) (G : ℕ) (H : Finset ℕ) (n : ℕ) :=
  P.filter fun q => n%(q^2) ∈ mask G H q

def lists (P : Finset ℕ) (k R z : ℕ) (H : Finset ℕ) (n : ℕ) :=
  P.powerset.filter fun A => late (R^(286*k)) (R^(423*k)) A ∧ present 2 (mask (R^z) H) A n

lemma reports_card (s : Deck k j R) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    (reports P (R^z) H n).card ≤ R^3 := by
  let cond (q a : ℕ) := a ∈ H ∧ q ∣ n-R^z*a
  apply (select (Icc 0 R) cond R _ _).trans
  · have rp := s.big
    rw [Nat.card_Icc,Nat.sub_zero,pow_succ' R 2]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · intro q hq
    obtain ⟨a,ha,e⟩ := mem_image.mp (mem_filter.mp hq).2
    have div := (Nat.modEq_iff_dvd' (lo a ha).le).mp e
    exact ⟨a,mem_Icc.mpr ⟨Nat.zero_le _,cap a ha⟩,ha,(dvd_pow_self q (by decide : 2 ≠ 0)).trans div⟩
  intro a _ V _ obs
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · simp [e]
  have lt := lo a (obs q hq).1
  have sub : V ⊆ (n-R^z*a).divisors :=
    fun p hp => Nat.mem_divisors.mpr ⟨(obs p hp).2,by omega⟩
  exact (card_le_card sub).trans (Deck_cap s _ (by omega) (by omega))

lemma encode {W : Finset ℕ} (sub : A ⊆ W) (many : A.card ≤ 3) (ne : A.Nonempty) :
    A ∈ (W ×ˢ W ×ˢ W).image (fun x => ({x.1,x.2.1,x.2.2} : Finset ℕ)) := by
  obtain ⟨t,ht⟩ := ne
  have u (p) (hp : p ∈ A.erase t) := sub (mem_of_mem_erase hp)
  have e : insert t (A.erase t) = A := insert_erase ht
  have size := card_erase_add_one ht
  rcases (A.erase t).eq_empty_or_nonempty with empty|pos
  · exact mem_image.mpr ⟨(t,t,t),mem_product.mpr ⟨sub ht,mem_product.mpr ⟨sub ht,sub ht⟩⟩,
      by simpa [empty] using e⟩
  have := card_pos.mpr pos
  rcases (by omega : (A.erase t).card = 1 ∨ (A.erase t).card = 2) with one|two
  · obtain ⟨q,eq⟩ := card_eq_one.mp one
    have w := u q (by rw [eq];simp)
    exact mem_image.mpr ⟨(t,q,q),mem_product.mpr ⟨sub ht,mem_product.mpr ⟨w,w⟩⟩,
      by simpa [eq] using e⟩
  obtain ⟨q,r,_,eq⟩ := card_eq_two.mp two
  exact mem_image.mpr ⟨(t,q,r),mem_product.mpr ⟨sub ht,mem_product.mpr
    ⟨u q (by rw [eq];simp),u r (by rw [eq];simp)⟩⟩,by simpa [eq] using e⟩

lemma list_card (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    (lists P k R z H n).card ≤ R^9 := by
  let W := reports P (R^z) H n
  have size : W.card ≤ R^3 := reports_card s cap lo hi
  have sub : lists P k R z H n ⊆
      (W ×ˢ W ×ˢ W).image (fun x => ({x.1,x.2.1,x.2.2} : Finset ℕ)) := by
    intro A ha
    obtain ⟨p,h,hit⟩ := mem_filter.mp ha
    have a := mem_powerset.mp p
    apply encode (fun q hq => mem_filter.mpr ⟨a hq,hit q hq⟩) (late_size s h (pr.sub a))
    by_contra! e
    have u := h.1
    rw [e,rad,prod_empty] at u
    exact u.not_ge (Nat.one_le_pow _ _ s.pos)
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_product,card_product]
  exact (Nat.mul_le_mul size (Nat.mul_le_mul size size)).trans_eq (by ring)

end
end PairBound.Law

-- LawExcess.lean
/-! A uniform bound on the entire observed boundary term, including
its weights. No factor exponential in the number of offsets is paid. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma tally_bound (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (lo : ∀ a ∈ H, R^z*a < n) (hi : n ≤ R^(709*k)) :
    tally 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P n ≤
      if Large k R z n then (R:ℝ)^10 else 0 := by
  have e : tally 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P n =
      ∑ A ∈ lists P k R z H n, (2:ℝ)^A.card := by
    simp only [tally,lists,sum_filter,empty_union]
  rw [e]
  split
  · have u (A) (ha : A ∈ lists P k R z H n) : (2:ℝ)^A.card ≤ R := by
      obtain ⟨p,h,_⟩ := mem_filter.mp ha
      apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (late_size s h (pr.sub (mem_powerset.mp p))))
      exact_mod_cast (show 2^3 ≤ R from le_trans (by decide) s.big)
    apply (sum_le_sum u).trans
    rw [sum_const,nsmul_eq_mul,pow_succ (R:ℝ) 9]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_card s pr cap lo hi) (by positivity)
  next no =>
    have e : lists P k R z H n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨p,h,g⟩ := mem_filter.mp ha
      exact no (cases s cap lo hi h (pr.sub (mem_powerset.mp p)) g)
    simp [e]

lemma excess (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (vscale : z ≤ 709*k) (lo : ∀ a ∈ H, R^z*a < b) (hi : b+N ≤ R^(709*k)+1) :
    spill 2 (mask (R^z) H) (R^(286*k)) (R^(423*k)) ∅ P b (range N) ≤ (R:ℝ)^(423*k+42) := by
  let I := (range N).filter (fun i => Large k R z (b+i))
  have u (i) (hi' : i ∈ range N) : b+i ≤ R^(709*k) := by have := mem_range.mp hi';omega
  have size : I.card ≤ R^(423*k+32) := by
    have inj : Set.InjOn (fun i => b+i) ↑I := fun _ _ _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injOn inj]
    apply large s vscale
    · rintro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact u i (mem_filter.mp hi).1
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hi).2
  unfold spill
  apply (sum_le_sum (s:=range N) (fun i h => tally_bound s pr cap
    (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..)) (u i h))).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (I.card:ℝ) ≤ (R:ℝ)^(423*k+32) := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (R:ℝ)^10)).trans_eq (by rw [← pow_add])

end
end PairBound.Law

-- LawFinite.lean
/-! The complete finite law comparison. Each score receives exactly
the same certified allowance, uniformly in the set of test primes. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

theorem finite (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (vscale : z ≤ 709*k) (lo : ∀ a ∈ H, R^z*a < b) (hi : b+N ≤ R^(709*k)+1)
    (nx : N ≤ R^(709*k)) (res : reserve (mask (R^z) H) P (slope k) ≤ R)
    (score : Bounded F 1) :
    |total 2 (mask (R^z) H) P b (range N) F - N*ideal 2 (mask (R^z) H) P F| ≤
      (R:ℝ)^(423*k+43) := by
  have rp := s.pos
  have big := s.big
  have a := approximate (funds s.kp rp nx) (Nat.pow_le_pow_right rp (by omega))
    score (mask_valid (R^z) H pr) b
  apply a.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left res (by positivity))
    (excess s pr cap vscale lo hi)).trans
  have g : (4:ℝ) ≤ R := by exact_mod_cast (le_trans (by decide : 4 ≤ 5760) big)
  have w : 1 ≤ (R:ℝ) := by linarith
  have t := pow_le_pow_right₀ w (by omega : 423*k+1+1 ≤ 423*k+42)
  rw [pow_succ' (R:ℝ) (423*k+42),mul_assoc,← pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (R:ℝ)^(423*k+42))]

open Filter

theorem dyadic {D : ℝ} (kp : 1 ≤ k) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P H : Finset ℕ) (z b N : ℕ) (F : Test),
    Primes P → (∀ a ∈ H, a ≤ 2^j) → (H.card:ℝ) ≤ D*(j:ℝ)^growth (210*k) →
    z ≤ 709*(210*k) → (∀ a ∈ H, (2^j)^z*a < b) → b+N ≤ (2^j)^(709*(210*k))+1 →
    N ≤ (2^j)^(709*(210*k)) → Bounded F 1 →
    |total 2 (mask ((2^j)^z) H) P b (range N) F - N*ideal 2 (mask ((2^j)^z) H) P F| ≤
      ((2:ℝ)^j)^(423*(210*k)+43) := by
  filter_upwards [deck kp,sized (by omega : 1 ≤ 210*k) dp] with j s bound
  intro P H z b N F pr cap size e lo hi nx score
  have g := bound P (mask ((2^j)^z) H)
    (fun p _ => (Nat.cast_le.mpr (mask_card _ _ H)).trans size)
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow] at g ⊢
  exact finite s pr cap e lo hi nx g score

end
end PairBound.Law

-- LawUniform.lean
/-! Remove the restriction to selected powers. Both the finite
prime set and the bounded statistic may vary with X. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
variable {D ε γ : ℝ}

def Compare (M : ℕ) (γ α : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Test), Primes P →
    (∀ a ∈ H, a^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
    (∀ a ∈ H, a < b) → b+N ≤ X+1 → N ≤ X → Bounded F 1 →
      |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤ C*(X:ℝ)^α

theorem uniform_at (kp : 1 ≤ k) (ap : 0 ≤ α)
    (rate : ((423*(210*k)+43:ℕ):ℝ) ≤ ((709*(210*k):ℕ):ℝ)*α) :
    Compare (709*(210*k)) (growth (210*k)) α := by
  intro D dp
  let K := 210*k
  let M := 709*K
  let E := 423*K+43
  let B := (2:ℕ)^M
  have mp : 0 < M := by unfold M K;omega
  have bp : 1 < B := Nat.one_lt_pow mp.ne' (by decide)
  have gp : 0 ≤ growth K := by unfold growth slack;positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (dyadic kp (by positivity : 0 ≤ D*(M:ℝ)^growth K))
  refine ⟨(2:ℝ)^E,by positivity,?_⟩
  have t (m : ℕ) : B^m = (2^m)^M := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X L
  intro P H b N F pr cap size lo hi nx score
  have xp : 0 < X := lt_of_lt_of_le (by positivity) L
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+1 := le_trans (Nat.le_log_of_pow_le bp L) (Nat.le_succ _)
  have xh := top.trans_eq (t (j+1))
  have hr (a) (ha : a ∈ H) : a ≤ 2^(j+1) :=
    (Nat.pow_le_pow_iff_left mp.ne').mp ((cap a ha).trans xh.le)
  have s : Nat.log 2 X ≤ M*(j+1) :=
    (Nat.log_lt_of_lt_pow xp.ne' (by rw [pow_mul];exact top : X < 2^(M*(j+1)))).le
  have sz : (H.card:ℝ) ≤ D*(M:ℝ)^growth K*((↑(j+1:ℕ):ℝ)^growth K) := by
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul]
    exact size.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr s) gp) dp.le)
  have e := hJ _ jj P H 0 b N F pr hr sz (Nat.zero_le _)
    (fun a ha => by simpa using lo a ha) (by change b+N ≤ (2^(j+1))^M+1;omega)
    (nx.trans xh.le) score
  rw [pow_zero] at e
  apply e.trans
  have lb : ((2:ℝ)^j)^M ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have w : ((2:ℝ)^j)^E ≤ (X:ℝ)^α := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb ap)
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  rw [pow_succ' (2:ℝ) j,mul_pow]
  exact mul_le_mul_of_nonneg_left w (by positivity)

theorem uniform (ep : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧ Compare M γ (423/709+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ ep).mp (by linarith : 1/ε < k)
  refine ⟨709*(210*k),by omega,growth (210*k),?_,uniform_at kp.le (by positivity) ?_⟩
  · exact lt_add_of_pos_right _ (slack_bounds (by omega : 1 ≤ 210*k)).1
  push_cast
  linarith

end
end PairBound.Law

-- LawEuler.lean
/-! The event of an empty record. Its probability is an Euler product.
No admissibility assumption is necessary for an absolute error. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
open scoped Topology

def blank : Test := fun s => if s = ∅ then 1 else 0
def localFactor (f : Masks) (p : ℕ) := 1 - (f p).card/(p:ℝ)^2
def main (H : Finset ℕ) := ⨅ T : ℕ, ∏ p ∈ primes T, localFactor (mask 1 H) p
def countAll (H : Finset ℕ) (b N : ℕ) :=
  ((range N).filter fun i => ∀ a ∈ H, Squarefree (b+i-a)).card

lemma blank_ok : Bounded blank 1 := by
  intro s
  unfold blank
  split <;> norm_num

lemma ideal_empty (v : Valid 2 f P) :
    ideal 2 f P blank = ∏ p ∈ P, localFactor f p := by
  induction P using induction_on_max with
  | empty => simp [ideal_zero,blank]
  | insert p P top ih =>
    have u := v.sub (subset_insert p P)
    have z (t) : ideal 2 f P (put p t blank) = 0 := by
      apply abs_nonpos_iff.mp
      exact ideal_le u (by intro s;simp [put,blank])
    rw [ideal_step _ _ _ top,prod_insert (show p ∉ P from fun h => (top _ h).false),ih u]
    simp [z,localFactor]

lemma factor_range (H : Finset ℕ) (pp : p.Prime) :
    0 ≤ localFactor (mask 1 H) p ∧ localFactor (mask 1 H) p ≤ 1 := by
  have h := (mask_valid 1 H (primes_ok p)).2 p (covers le_rfl p pp le_rfl)
  have w : ((mask 1 H p).card:ℝ) ≤ (p:ℝ)^2 := by
    exact_mod_cast (card_le_card h).trans_eq (card_range _)
  have pos := pp.pos
  unfold localFactor
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr w),sub_le_self _ (by positivity)⟩

theorem limit (H : Finset ℕ) :
    Tendsto (fun T => ideal 2 (mask 1 H) (primes T) blank) atTop (𝓝 (main H)) := by
  simp_rw [fun T => ideal_empty (mask_valid 1 H (primes_ok T))]
  apply tendsto_atTop_ciInf _ ⟨0,?_⟩
  · intro U V le
    have sub : primes U ⊆ primes V := fun p hp =>
      covers le p (primes_ok U p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
    exact prod_le_prod_of_subset_of_le_one₀ sub (fun p hp => (factor_range H (primes_ok V p hp)).1)
      (fun p hp _ => (factor_range H (primes_ok V p hp)).2)
  rintro _ ⟨T,rfl⟩
  exact prod_nonneg (fun p hp => (factor_range H (primes_ok T p hp)).1)

lemma empty_record (pr : Primes P) (cp : Covers P X)
    (lo : ∀ a ∈ H, a < n) (hi : n ≤ X) :
    emit 2 (mask 1 H) P n = ∅ ↔ ∀ a ∈ H, Squarefree (n-a) := by
  rw [emit,image_eq_empty,eq_empty_iff_forall_notMem]
  constructor
  · intro no a ha
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp dv
    rw [← sq] at dv
    have lt := lo a ha
    have px := (Nat.le_of_dvd (by omega : 0 < n-a)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).trans (by omega : n-a ≤ X)
    exact no p (mem_filter.mpr ⟨cp p pp px,mem_image.mpr ⟨a,ha,
      by rw [one_mul];exact (Nat.modEq_iff_dvd' lt.le).mpr dv⟩⟩)
  intro sf p hp
  obtain ⟨u,h⟩ := mem_filter.mp hp
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  rw [one_mul] at e
  apply Nat.squarefree_iff_prime_squarefree.mp (sf a ha) p (pr p u)
  rw [← sq]
  exact (Nat.modEq_iff_dvd' (lo a ha).le).mp e

lemma blank_count (pr : Primes P) (cp : Covers P X)
    (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ X+1) :
    total 2 (mask 1 H) P b (range N) blank = (countAll H b N:ℝ) := by
  rw [total,countAll,← sum_boole]
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  exact if_congr (empty_record pr cp (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..))
    (by omega : b+i ≤ X)) rfl rfl

end
end PairBound.Law

-- LawTuples.lean
/-! Uniform squarefree tuple estimate with the true Euler product, even for growing sets of shifts. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
variable {ε : ℝ}

theorem tuples (ep : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : Finset ℕ) (b N : ℕ),
    (∀ a ∈ H, a^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
    (∀ a ∈ H, a < b) → b+N ≤ X+1 → N ≤ X →
      |(countAll H b N:ℝ) - N*main H| ≤ C*(X:ℝ)^(423/709+ε) := by
  obtain ⟨M,mp,γ,gp,ok⟩ := uniform ep
  refine ⟨M,mp,γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := ok D dp
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro H b N cap size lo hi nx
  apply le_of_tendsto ((tendsto_const_nhds (x:=(countAll H b N:ℝ))).sub
    ((tendsto_const_nhds (x:=(N:ℝ))).mul (limit H))).abs
  filter_upwards [eventually_ge_atTop X] with T t
  have e := step (primes T) H b N blank (primes_ok T) cap size lo hi nx blank_ok
  rwa [blank_count (primes_ok T) (covers t) lo hi] at e

end
end PairBound.Law

#print axioms PairBound.Law.approximate
#print axioms PairBound.Law.finite
#print axioms PairBound.Law.uniform
#print axioms PairBound.Law.tuples

-- TupleAnswer.lean
/-! Join the independent statement to the theorem without any extra hypothesis. -/
namespace SquarefreePatterns
open PairBound.Law

theorem answer : claim := by
  intro ε ep
  simpa only [countAll,main,localFactor,PairBound.Correlation.primes,mask,one_mul] using tuples ep

#print axioms answer

end SquarefreePatterns
