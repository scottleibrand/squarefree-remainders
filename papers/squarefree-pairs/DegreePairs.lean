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
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Squarefree pairs. See SquarefreePairs.degree_progressions for the complete
statement in terms of mathlib. File comments identify the source sections. -/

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

-- PairPowers.lean
namespace PairBound
lemma square_pow (j : ℕ) (h : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith
end PairBound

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
end
end WeightedGap

-- TwinSupport.lean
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

-- TwinCRT.lean
/-! Every compatible pair of conditions gives one residue class
of the precise density used in the finite Euler product. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

lemma matches_iff (a : Primes A) (b : Primes B) (i h : ℕ) :
    (rad A)^2 ∣ h+1+i ∧ (rad B)^2 ∣ 1+i ↔
    (∀ p ∈ A, h+1+i ≡ 0 [MOD p^2]) ∧ (∀ p ∈ B, h+1+i ≡ h [MOD p^2]) := by
  rw [a.squares,b.squares]
  have t (p : ℕ) : p^2 ∣ 1+i ↔ h+1+i ≡ h [MOD p^2] := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega),show h+1+i-h = 1+i by omega]
  simp_rw [t,Nat.modEq_zero_iff_dvd]

lemma compatible (a : Primes A) (b : Primes B) {i : ℕ} (hi : i ∈ hits X h (rad A) (rad B)) :
    valid h A B := by
  obtain ⟨s,t⟩ := (matches_iff a b i h).mp (mem_filter.mp hi).2
  intro p hp
  obtain ⟨pa,pb⟩ := mem_inter.mp hp
  exact Nat.modEq_zero_iff_dvd.mp ((t p pb).symm.trans (s p pa))

lemma combined (a : Primes A) (b : Primes B) (ok : valid h A B) :
    ∃ z, ∀ X, hits X h (rad A) (rad B) = WeightedGap.ap (h+1) X ((rad (A ∪ B))^2) z := by
  have u := a.union b
  let f (p : ℕ) := if p ∈ A then 0 else h
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset f (fun p => p^2) (A ∪ B)
    (fun p hp => pow_ne_zero _ (u p hp).ne_zero)
    (fun p hp q hq e => ((Nat.coprime_primes (u p hp) (u q hq)).mpr e).pow 2 2)
  have l (p) (hp : p ∈ A) : z ≡ 0 [MOD p^2] := by
    simpa only [f,ite_eq_left hp] using hz p (mem_union_left B hp)
  have r (p) (hp : p ∈ B) : z ≡ h [MOD p^2] := by
    by_cases pa : p ∈ A
    · exact (l p pa).trans (Nat.modEq_zero_iff_dvd.mpr (ok p (mem_inter.mpr ⟨pa,hp⟩))).symm
    simpa only [f,ite_eq_right pa] using hz p (mem_union_right A hp)
  refine ⟨z,fun X => ?_⟩
  ext i
  simp only [hits,WeightedGap.ap,mem_filter,matches_iff a b,u.cong]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨w,v⟩ p hp
    exact (mem_union.mp hp).elim (fun t => (w p t).trans (l p t).symm)
      (fun t => (v p t).trans (r p t).symm)
  exact fun g => ⟨fun p hp => (g p (mem_union_left B hp)).trans (l p hp),
    fun p hp => (g p (mem_union_right A hp)).trans (r p hp)⟩

theorem discrepancy (a : Primes A) (b : Primes B) (X h : ℕ) :
    |((hits X h (rad A) (rad B)).card:ℝ) - X*prob h A B| ≤ 1 := by
  unfold prob
  by_cases d : valid h A B
  · obtain ⟨z,w⟩ := combined a b d
    have e := WeightedGap.apBounds (h+1) X ((rad (A ∪ B))^2) z
      (pow_pos (a.union b).pos 2)
    rw [w,ite_eq_left d,← div_eq_mul_inv,abs_le]
    push_cast at e
    constructor <;> linarith
  have e : hits X h (rad A) (rad B) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hi => d (compatible a b hi)
  simp [e,d]

end
end PairBound.Correlation

-- TwinExpand.lean
/-! Exact finite inclusion-exclusion. The final cardinalities use
the original squarefree predicate. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def Covers (P : Finset ℕ) (X : ℕ) := ∀ p : ℕ, p.Prime → p ≤ X → p ∈ P
def count (X h : ℕ) :=
  ((range X).filter fun i => Squarefree (1+i) ∧ Squarefree (h+1+i)).card

def test (n : ℕ) (A : Finset ℕ) : ℝ := if (rad A)^2 ∣ n then sign A else 0

lemma one_test (a : Primes P) (n : ℕ) :
    ∑ A ∈ P.powerset, test n A = if ∀ p ∈ P, ¬p^2 ∣ n then 1 else 0 := by
  induction P using Finset.induction_on with
  | empty => simp [test,sign,rad]
  | @insert p P hp ih =>
    have b := a.sub (subset_insert p P)
    have step (A) (ha : A ∈ P.powerset) :
        test n (insert p A) = if p^2 ∣ n then -test n A else 0 := by
      have sub := mem_powerset.mp ha
      have np : p ∉ A := fun h => hp (sub h)
      have e := (a.sub (insert_subset_insert p sub)).squares (n:=n)
      rw [forall_mem_insert,← (b.sub sub).squares] at e
      unfold test sign
      simp only [e,card_insert_of_notMem np,pow_succ (-1:ℝ)]
      by_cases d : p^2 ∣ n <;> by_cases f : rad A^2 ∣ n <;> simp [d,f]
    rw [sum_powerset_insert hp, sum_congr (s₁:=P.powerset) (s₂:=P.powerset) rfl step]
    simp only [forall_mem_insert]
    by_cases d : p^2 ∣ n <;> simp [d,ih b]

lemma test_squarefree (a : Primes P) (c : Covers P X) (np : 0 < n) (nx : n ≤ X) :
    ∑ A ∈ P.powerset, test n A = if Squarefree n then 1 else 0 := by
  rw [one_test a]
  apply if_congr _ rfl rfl
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [← sq]
  constructor
  · intro v p pp d
    exact v p (c p pp ((Nat.le_of_dvd np ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d)).trans nx)) d
  exact fun v p hp => v p (a p hp)

def term (X h : ℕ) (z : Finset ℕ × Finset ℕ) :=
  sign z.1*sign z.2*((hits X h (rad z.1) (rad z.2)).card:ℝ)

theorem expand_count (a : Primes P) (c : Covers P (X+h)) :
    (count X h:ℝ) = ∑ z ∈ pairs P, term X h z := by
  let g (i : ℕ) (z : Finset ℕ × Finset ℕ) :=
    test (h+1+i) z.1 * test (1+i) z.2
  have e : (count X h:ℝ) = ∑ i ∈ range X, ∑ z ∈ pairs P, g i z := by
    unfold count
    rw [← sum_boole]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [g,pairs,sum_product,← mul_sum,← sum_mul,
      test_squarefree a c (n:=h+1+i) (by omega) (by omega),
      test_squarefree a c (n:=1+i) (by omega) (by omega)]
    by_cases w : Squarefree (1+i) <;> by_cases r : Squarefree (h+1+i) <;> simp [w,r]
  rw [e,sum_comm]
  apply sum_congr rfl
  rintro ⟨A,B⟩ _
  calc
    _ = ∑ i ∈ range X, if (rad A)^2 ∣ h+1+i ∧ (rad B)^2 ∣ 1+i then sign A*sign B else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases w : (rad A)^2 ∣ h+1+i <;> by_cases r : (rad B)^2 ∣ 1+i <;> simp [g,test,w,r]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

end
end PairBound.Correlation

-- TwinEuler.lean
/-! Multiplying one local factor corresponds to four ways to include a
prime in the ordered pair of subsets. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def factor (h p : ℕ) : ℝ := 1 - (if p^2 ∣ h then 1 else 2) / (p:ℝ)^2
def weight (h : ℕ) (A B : Finset ℕ) := sign A*sign B*prob h A B
def product (h : ℕ) (P : Finset ℕ) := ∏ p ∈ P, factor h p

lemma four (a : p ∉ A) (b : p ∉ B) (h : ℕ) :
    weight h A B + weight h A (insert p B) +
      (weight h (insert p A) B + weight h (insert p A) (insert p B)) =
      factor h p * weight h A B := by
  have e1 : valid h (insert p A) B ↔ valid h A B := by
    have t : insert p A ∩ B = A ∩ B := by grind
    unfold valid; rw [t]
  have e2 : valid h A (insert p B) ↔ valid h A B := by
    have t : A ∩ insert p B = A ∩ B := by grind
    unfold valid; rw [t]
  have e3 : valid h (insert p A) (insert p B) ↔ p^2 ∣ h ∧ valid h A B := by
    have t : insert p A ∩ insert p B = insert p (A ∩ B) := by grind
    unfold valid; rw [t,forall_mem_insert]
  have u1 : insert p A ∪ B = insert p (A ∪ B) := by grind
  have u2 : A ∪ insert p B = insert p (A ∪ B) := by grind
  have u3 : insert p A ∪ insert p B = insert p (A ∪ B) := by grind
  have c : p ∉ A ∪ B := by simp [a,b]
  have s (A) (e : p ∉ A) : sign (insert p A) = -sign A := by
    simp [sign,card_insert_of_notMem e,pow_succ]
  have u : rad (insert p (A ∪ B)) = p * rad (A ∪ B) := prod_insert c
  simp only [weight,prob,factor,e1,e2,e3,u1,u2,u3,u,s A a,s B b,Nat.cast_mul,
    mul_pow,mul_inv,div_eq_mul_inv]
  by_cases v : valid h A B <;> by_cases d : p^2 ∣ h <;> simp [v,d] <;> ring

lemma expand_product (h : ℕ) (P : Finset ℕ) :
    product h P = ∑ z ∈ pairs P, weight h z.1 z.2 := by
  simp only [product,pairs,sum_product]
  induction P using Finset.induction_on with
  | empty => simp [weight,sign,prob,valid,rad]
  | @insert p P hp ih =>
    rw [prod_insert hp,ih]
    simp only [sum_powerset_insert hp,mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    have a : p ∉ A := fun e => hp (mem_powerset.mp ha e)
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro B hb
    exact (four a (fun e => hp (mem_powerset.mp hb e)) h).symm

end
end PairBound.Correlation

-- TwinHead.lean
/-! Count the small terms of the double sieve. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


abbrev Index := Finset ℕ × Finset ℕ
def size (x : Index) := rad x.1*rad x.2
def head (P : Finset ℕ) (T : ℕ) := (pairs P).filter fun x => size x ≤ T
def tail (P : Finset ℕ) (T : ℕ) := (pairs P).filter fun x => ¬ size x ≤ T
def occurrences (X h : ℕ) (z : Index) := hits X h (rad z.1) (rad z.2)
def bias (X h : ℕ) (z : Index) := term X h z - X*weight h z.1 z.2

lemma member {z : Index} (w : z ∈ pairs P) : z.1 ⊆ P ∧ z.2 ⊆ P :=
  ⟨mem_powerset.mp (mem_product.mp w).1,mem_powerset.mp (mem_product.mp w).2⟩

lemma head_count (a : Primes P) (cap : tauCap T R) :
    (head P T).card ≤ T*R := by
  let key (z : Index) : (Σ _ : ℕ, ℕ) := ⟨size z,rad z.1⟩
  let S := (Icc 1 T).sigma Nat.divisors
  have maps : Set.MapsTo key ↑(head P T) ↑S := by
    intro z hz
    obtain ⟨e,d⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := member e
    have sp := Nat.mul_pos (a.sub u).pos (a.sub v).pos
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨sp,d⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,sp.ne'⟩⟩
  have one : Set.InjOn key ↑(head P T) := by
    intro x hx y hy e
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨f,g⟩ := mem_product.mp (mem_filter.mp hy).1
    have d : rad x.1 = rad y.1 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) e
    have w : rad x.1*rad x.2 = rad y.1*rad y.2 := congrArg Sigma.fst e
    rw [← d] at w
    exact Prod.ext (a.inj u f d)
      (a.inj v g (Nat.eq_of_mul_eq_mul_left (a.sub (mem_powerset.mp u)).pos w))
  apply (card_le_card_of_injOn key maps one).trans
  unfold S
  rw [card_sigma]
  apply le_trans (b:=∑ _ ∈ Icc 1 T, R)
  · exact sum_le_sum (fun n hn => cap n (by have := mem_Icc.mp hn;omega) (mem_Icc.mp hn).2)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

lemma abs_sign (A : Finset ℕ) : |sign A| = 1 := by simp [sign,abs_pow]

lemma abs_bias (X h : ℕ) (z : Index) :
    |bias X h z| = |((occurrences X h z).card:ℝ) - X*prob h z.1 z.2| := by
  have eq : bias X h z =
      sign z.1*sign z.2*(((occurrences X h z).card:ℝ) - X*prob h z.1 z.2) := by
    unfold bias term weight occurrences;ring
  rw [eq,abs_mul,abs_mul,abs_sign,abs_sign,one_mul,one_mul]

theorem head_error (a : Primes P) (cap : tauCap T R) (X h : ℕ) :
    |∑ z ∈ head P T, bias X h z| ≤ (T:ℝ)*R := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ ∈ head P T, (1:ℝ))
  · apply sum_le_sum
    intro z hz
    obtain ⟨u,v⟩ := member (mem_filter.mp hz).1
    rw [abs_bias]
    exact discrepancy (a.sub u) (a.sub v) X h
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast head_count a cap

end
end PairBound.Correlation

-- TwinTail.lean
/-! Map every term of the large-divisor sum to its integral point,
including the two cofactor coordinates. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


abbrev Entry := (Σ _ : Index, ℕ)
def events (P : Finset ℕ) (X h T : ℕ) := (tail P T).sigma (occurrences X h)
def witness (h : ℕ) (w : Entry) : Point :=
  ⟨rad w.1.1,rad w.1.2,↑((1+w.2)/(rad w.1.2)^2:ℕ),↑((h+1+w.2)/(rad w.1.1)^2:ℕ)⟩

variable {w : Entry}

lemma get (m : w ∈ events P X h T) :
    w.1 ∈ pairs P ∧ T < size w.1 ∧ w.2 < X ∧
      (rad w.1.1)^2 ∣ h+1+w.2 ∧ (rad w.1.2)^2 ∣ 1+w.2 := by
  obtain ⟨a,b⟩ := mem_sigma.mp m
  obtain ⟨q,r⟩ := mem_filter.mp a
  obtain ⟨i,t⟩ := mem_filter.mp b
  exact ⟨q,lt_of_not_ge r,mem_range.mp i,t⟩

lemma values (m : w ∈ events P X h T) :
    (witness h w).u^2*(witness h w).s = (↑(h+1+w.2):ℤ) ∧
    (witness h w).v^2*(witness h w).r = (↑(1+w.2):ℤ) := by
  obtain ⟨_,_,_,a,b⟩ := get m
  simp only [witness,← Int.natCast_pow,← Int.natCast_mul,Nat.mul_div_cancel' a,Nat.mul_div_cancel' b,and_self]

lemma witness_inj (a : Primes P) : Set.InjOn (witness h) ↑(events P X h T) := by
  rintro ⟨z,i⟩ u ⟨y,j⟩ v e
  have r := (values u).2
  rw [e,(values v).2] at r
  have ij : i = j := by simpa using r.symm
  obtain ⟨p,q⟩ := mem_product.mp (get u).1
  obtain ⟨f,g⟩ := mem_product.mp (get v).1
  have s : rad z.1 = rad y.1 := Int.ofNat_inj.mp (congrArg Point.u e)
  have t : rad z.2 = rad y.2 := Int.ofNat_inj.mp (congrArg Point.v e)
  have zy : z = y := Prod.ext (a.inj p f s) (a.inj q g t)
  rw [zy,ij]

lemma volume (a : Primes P) (m : w ∈ events P X h T) {L : ℕ} (up : X+h ≤ L) :
    Volume L (witness h w) := by
  obtain ⟨u,_,i,f,g⟩ := get m
  obtain ⟨b,c⟩ := member u
  have l := (a.sub b).pos
  have r := (a.sub c).pos
  have v := Nat.div_pos (Nat.le_of_dvd (by omega) f) (pow_pos l 2)
  have d := Nat.div_pos (Nat.le_of_dvd (by omega) g) (pow_pos r 2)
  constructor <;> simp only [witness,Int.natAbs_natCast,Nat.mul_div_cancel' f,
    Nat.mul_div_cancel' g] <;> omega

theorem tail_count (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ tail P (R^(21*k)), (occurrences X h z).card ≤ R^(24*k+29) := by
  rw [← card_sigma]
  apply full s (h:=h) (by positivity) (by simpa using hr) (witness_inj a)
  · intro w m
    change (witness h w).u^2*(witness h w).s - (witness h w).v^2*(witness h w).r = (h:ℤ)
    rw [(values m).1,(values m).2]
    push_cast;ring
  · exact fun w m => volume a m up
  intro w m
  have g := (get m).2.1
  rw [show R^(42*k) = (R^(21*k))^2 by rw [← pow_mul];congr 1;omega]
  apply Nat.pow_le_pow_left
  simp only [witness,Int.natAbs_mul,Int.natAbs_natCast]
  exact g.le.trans (Nat.le_mul_of_pos_left _ s.pos)

end
end PairBound.Correlation

-- TwinDecay.lean
/-! Absolute majorant for the tail of the double density. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}

open Real

def decay (m : ℕ) := 1/(m:ℝ)^(8/7:ℝ)
def total : ℝ := ∑' n, decay n

lemma decay_pos (m : ℕ) : 0 ≤ decay m := by unfold decay; positivity
lemma total_bound (a : Primes P) : ∑ A ∈ P.powerset, decay (rad A) ≤ total := by
  have e : Summable decay := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  rw [← sum_image a.inj]
  exact e.sum_le_tsum _ (fun n _ => decay_pos n)

lemma double_bound (a : Primes P) (T : ℕ) :
    ∑ z ∈ tail P T, decay (rad z.1)*decay (rad z.2) ≤ total^2 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (decay_pos _) (decay_pos _)))
  rw [pairs,sum_product]
  simp only [← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => decay_pos _) (total_bound a) _

lemma prob_pos (A B : Finset ℕ) (h : ℕ) : 0 ≤ prob h A B := by
  unfold prob;split <;> positivity

lemma prob_le (a : Primes A) (b : Primes B) (hp : 0 < h) :
    prob h A B * ((rad A:ℝ) * rad B)^2 ≤ h := by
  unfold prob
  split
  next v =>
    have d : (rad (A ∩ B))^2 ∣ h := (a.sub inter_subset_left).squares.mpr v
    have l := Nat.le_of_dvd hp d
    have eq : (rad A:ℝ)*rad B = (rad (A ∪ B):ℝ)*rad (A ∩ B) := by
      exact_mod_cast (prod_union_inter (s₁:=A) (s₂:=B) (f:=fun p => p)).symm
    have up := (a.union b).pos
    rw [eq,mul_pow,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    exact_mod_cast l
  rw [zero_mul];positivity

lemma cutoff (pos : 0 < R) (low : R^(21*k) < q*r) :
    (R:ℝ)^(18*k) ≤ ((q:ℝ)*r)^(6/7:ℝ) := by
  have u : (R:ℝ)^(21*k) ≤ (q:ℝ)*r := by exact_mod_cast low.le
  apply le_trans _ (rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 6/7))
  rw [← rpow_natCast_mul (by positivity),show ((↑(21*k:ℕ):ℝ))*(6/7) = ↑(18*k:ℕ)
    by push_cast;ring,rpow_natCast]

lemma scale_bound {y : ℝ} (rp : 0 < R) (low : R^(21*k) < q*r) (yp : 0 ≤ y)
    (high : y*((q:ℝ)*r)^2 ≤ (R:ℝ)^(42*k+1)) :
    y ≤ (R:ℝ)^(24*k+1) * (decay q*decay r) := by
  have z : 0 < (q:ℝ)*r := by exact_mod_cast (lt_trans (by positivity) low : 0 < q*r)
  unfold decay
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (by positivity) (by positivity),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(18*k))
  rw [← pow_add,show 24*k+1+18*k = 42*k+1 by omega]
  apply le_trans _ high
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ yp
  apply (mul_le_mul_of_nonneg_left (cutoff rp low) (by positivity :
    0 ≤ ((q:ℝ)*r)^(8/7:ℝ))).trans
  rw [← Real.rpow_add z,show (8/7:ℝ)+6/7 = (↑(2:ℕ):ℝ) by norm_num,rpow_natCast]

end
end PairBound.Correlation

-- TwinFinite.lean
/-! Uniform finite error for any superset of the relevant primes. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


lemma tail_main (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ tail P (R^(21*k)), (X:ℝ)*prob h z.1 z.2 ≤ (R:ℝ)^(24*k+1)*total^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_bound a (R^(21*k))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨u,l⟩ := mem_filter.mp hz
  obtain ⟨b,c⟩ := member u
  apply scale_bound s.pos (lt_of_not_ge l) (mul_nonneg (by positivity) (prob_pos ..))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (prob_le (a.sub b) (a.sub c) hp) (by positivity : 0 ≤ (X:ℝ))).trans
  rw [pow_succ]
  exact_mod_cast Nat.mul_le_mul ((Nat.le_add_right X h).trans up) hr

lemma tail_error (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    |∑ z ∈ tail P (R^(21*k)), bias X h z| ≤
      (R:ℝ)^(24*k+29) + (R:ℝ)^(24*k+1)*total^2 := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ z ∈ tail P (R^(21*k)),
    (((occurrences X h z).card:ℝ) + (X:ℝ)*prob h z.1 z.2))
  · apply sum_le_sum
    intro z _
    rw [abs_bias]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ ((occurrences X h z).card:ℝ)),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg X) (prob_pos ..))]
  rw [sum_add_distrib,← Nat.cast_sum]
  exact add_le_add (by exact_mod_cast tail_count s a hp hr up) (tail_main s a hp hr up)

def C : ℝ := 2+total^2
lemma Cpos : 0 < C := by unfold C;positivity

theorem finite_error (s : Setup k j R) (a : Primes P) (c : Covers P (X+h))
    (hp : 0 < h) (hr : h ≤ R) (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*product h P| ≤ C*(R:ℝ)^(24*k+29) := by
  have kp := s.kp
  have base : 1 ≤ (R:ℝ) := by exact_mod_cast s.pos
  have cap : tauCap (R^(21*k)) R :=
    fun n np e => s.tau n np (e.trans (Nat.pow_le_pow_right s.pos (by omega)))
  have lo := head_error a cap X h
  rw [Nat.cast_pow,← pow_succ] at lo
  have e : (count X h:ℝ) - X*product h P =
      ∑ z ∈ head P (R^(21*k)), bias X h z + ∑ z ∈ tail P (R^(21*k)), bias X h z := by
    rw [expand_count a c,expand_product,mul_sum,← sum_sub_distrib,head,tail,
      sum_filter_add_sum_filter_not]
    rfl
  rw [e]
  apply (abs_add_le ..).trans
  apply (add_le_add lo (tail_error s a hp hr up)).trans
  unfold C
  have u := pow_le_pow_right₀ base (show 21*k+1 ≤ 24*k+29 by omega)
  have v := pow_le_pow_right₀ base (show 24*k+1 ≤ 24*k+29 by omega)
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg total)]

end
end PairBound.Correlation

-- TwinLimit.lean
/-! The Euler product converges to a strictly positive constant.
This argument uses only the elementary telescoping product over integers. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}

open Filter
open scoped Topology

def primes (T : ℕ) := (Icc 2 T).filter Nat.Prime
def density (h : ℕ) : ℝ := ⨅ T : ℕ, product h (primes T)

lemma primes_ok (T : ℕ) : Primes (primes T) := fun _ hp => (mem_filter.mp hp).2

lemma covers (t : X ≤ T) : Covers (primes T) X :=
  fun _ hp d => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,d.trans t⟩,hp⟩

def aux (p : ℕ) := 1 - 1/(p:ℝ)^2

lemma telescoping (n : ℕ) :
    ∏ i ∈ Icc 2 (n+1), aux i = ((n:ℝ)+2)/(2*(n+1)) := by
  induction n with
  | zero => norm_num [Icc_eq_empty_of_lt]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1+1),ih]
    unfold aux
    push_cast
    field_simp
    ring

lemma compare (hp : 2 ≤ p) (h : ℕ) :
    0 ≤ aux p ∧ aux p ≤ 1 ∧ (aux p)^3 ≤ factor h p ∧ factor h p ≤ 1 := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast hp
  have d : 0 ≤ 1/(p:ℝ)^2 := by positivity
  have e : 1/(p:ℝ)^2 ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  let z := 1/(p:ℝ)^2
  have u : (1-z)^3 ≤ 1-2*z := by
    have v : 0 ≤ 1-3*z+z^2 := by unfold z;nlinarith [sq_nonneg z]
    nlinarith [mul_nonneg (show 0 ≤ z from d) v]
  unfold z at u
  unfold aux factor
  have e2 : 2/(p:ℝ)^2 = 2*(1/(p:ℝ)^2) := by ring
  split <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma product_lower (T h : ℕ) : 1/8 ≤ product h (primes T) := by
  have lo : 1/2 ≤ ∏ p ∈ primes T, aux p := by
    have sub : primes T ⊆ Icc 2 (T+1) := by
      intro p hp
      obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨a,by omega⟩
    apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ sub
      (fun p hp => (compare (mem_Icc.mp hp).1 h).1)
      (fun p hp _ => (compare (mem_Icc.mp hp).1 h).2.1))
    rw [telescoping]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have e := pow_le_pow_left₀ (by norm_num) lo 3
  rw [← prod_pow,show (1/2:ℝ)^3 = 1/8 by norm_num] at e
  exact e.trans (prod_le_prod₀ (fun p hp =>
    pow_nonneg (compare (primes_ok T p hp).two_le h).1 3)
    (fun p hp => (compare (primes_ok T p hp).two_le h).2.2.1))

theorem density_lower (h : ℕ) : 1/8 ≤ density h := le_ciInf fun T => product_lower T h

theorem converges (h : ℕ) : Tendsto (fun T => product h (primes T)) atTop (𝓝 (density h)) := by
  apply tendsto_atTop_ciInf _ ⟨1/8,by rintro _ ⟨T,rfl⟩;exact product_lower T h⟩
  intro U V le
  have sub : primes U ⊆ primes V := fun p hp =>
    covers le p (primes_ok U p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
  apply prod_le_prod_of_subset_of_le_one₀ sub
  · intro p hp
    have e := compare (primes_ok V p hp).two_le h
    exact (pow_nonneg e.1 3).trans e.2.2.1
  exact fun p hp _ => (compare (primes_ok V p hp).two_le h).2.2.2

theorem power_error (s : Setup k j R) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*density h| ≤ C*(R:ℝ)^(24*k+29) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(count X h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X:ℝ))).mul (converges h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite_error s (primes_ok T) (covers t) hp hr up

end
end PairBound.Correlation

-- TwinRate.lean
/-! The estimate for arbitrary cutoffs. The quantifiers give uniformity
for all positive shifts h satisfying h^(42k) ≤ X. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}

open Filter Real
variable {ε α : ℝ}

lemma choose_k (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((24*k+29:ℕ):ℝ) ≤ ((42*k:ℕ):ℝ)*(4/7+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < k)
  refine ⟨k,kp.le,?_⟩
  push_cast
  linarith

theorem for_k (kp : 1 ≤ k) (ap : 0 ≤ α) (rate : ((24*k+29:ℕ):ℝ) ≤ ((42*k:ℕ):ℝ)*α) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → h^(42*k) ≤ X →
      |(count X h:ℝ)-X*density h| ≤ D*(X:ℝ)^α := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (prepare kp)
  have cp := Cpos
  refine ⟨C*4^(24*k+29),by positivity,?_⟩
  let B := (2:ℕ)^(42*k)
  have bp : 1 < B := Nat.one_lt_pow (by omega) (by decide)
  have t (m : ℕ) : B^m = (2^m)^(42*k) := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X L
  intro h hp hl
  have xp : 0 < X := (pow_pos hp _).trans_le hl
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+2 := by
    by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B) (by omega : j+1 ≤ J)).trans L)
  have xh : X+h ≤ (2^(j+2))^(42*k) := by
    have le := (Nat.le_self_pow (by omega : 42*k ≠ 0) h).trans hl
    rw [← t,pow_succ B (j+1)]
    exact le_trans (by omega) (Nat.mul_le_mul_left (B^(j+1)) (show 2 ≤ B by omega))
  have hr : h ≤ 2^(j+2) :=
    (Nat.pow_le_pow_iff_left (by omega : 42*k ≠ 0)).mp (hl.trans ((Nat.le_add_right ..).trans xh))
  have lb : ((2:ℝ)^j)^(42*k) ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(24*k+29) ≤ (X:ℝ)^α := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb ap)
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  apply (power_error (hJ _ jj) hp hr xh).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) j 2,mul_comm ((2:ℝ)^j),mul_pow,← mul_assoc,
    show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem uniform (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ h : ℕ, 0 < h → h^m ≤ X →
        |(count X h:ℝ)-X*density h| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨k,kp,r⟩ := choose_k he
  exact ⟨42*k,by omega,for_k kp (by positivity) r⟩

/-- The number of 1 ≤ n ≤ X for which n and n+h are squarefree is
the positive Euler product times X, with error Oε,h(X^(4/7+ε)). -/
theorem squarefree_pairs (hp : 0 < h) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      |(count X h:ℝ)-X*density h| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨m,_,D,dp,good⟩ := uniform he
  refine ⟨D,dp,?_⟩
  filter_upwards [good,eventually_ge_atTop (h^m)] with X g l
  exact g h hp l

end
end PairBound.Correlation

-- TwinStatement.lean
/-! The complete uniform theorem stated using mathlib alone. -/
namespace SquarefreePairs
open Finset Filter
open scoped Classical Topology
noncomputable section

lemma interval (X h : ℕ) :
    PairBound.Correlation.count X h =
      ((Icc 1 X).filter fun n => Squarefree n ∧ Squarefree (n+h)).card := by
  apply card_bij (fun i _ => 1+i)
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    have := mem_range.mp h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h2,
      by rw [show 1+i+h = h+1+i by omega];exact h3⟩
  · intro i _ j _ e
    exact Nat.add_left_cancel e
  intro n hn
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hn
  obtain ⟨_,_⟩ := mem_Icc.mp h1
  refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,by omega⟩
  · rwa [show 1+(n-1) = n by omega]
  rwa [show h+1+(n-1) = n+h by omega]

theorem main :
    ∃ c : ℕ → ℝ, (∀ h : ℕ, 1/8 ≤ c h ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c h))) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ k : ℕ, 1 ≤ k → 29 ≤ 42*(k:ℝ)*ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → h^(42*k) ≤ X →
      |(((Icc 1 X).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ) - X*c h| ≤
        C*(X:ℝ)^(4/7+ε) := by
  refine ⟨PairBound.Correlation.density,fun h =>
    ⟨PairBound.Correlation.density_lower h,PairBound.Correlation.converges h⟩,?_⟩
  intro ε ep k kp le
  simp_rw [← interval]
  exact PairBound.Correlation.for_k kp (by positivity) (by push_cast;linarith)

end
end SquarefreePairs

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

-- LiftEvaluation.lean
/-! A determinant of polynomial values on a single residue class is divisible by the Vandermonde power of the modulus. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

def reduceMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0

lemma reduce_det (n : ℕ) : (reduceMatrix n).det = 1 := by
  have tri : (reduceMatrix n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt h)
    simp [reduceMatrix,ne_of_lt h,hj]
  rw [det_of_isLowerTriangular _ tri]
  exact prod_eq_one (fun _ _ => by simp [reduceMatrix])

lemma reduce_entry (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i : Fin n) (j : Fin (n+1)) :
    (reduceMatrix n * B) i.succ j = B i.succ j - B 0 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [reduceMatrix,ite_mul,sub_eq_neg_add]

lemma divided (f : ℤ[X]) (a : ℤ) :
    ∃ g : ℤ[X], ∀ x, f.eval x - f.eval a = (x-a)*g.eval x := by
  obtain ⟨g,h⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=a)
  refine ⟨g,fun x => ?_⟩
  simpa only [eval_sub,eval_mul,eval_C,eval_X] using congrArg (eval x) h

theorem vandermonde (q : ℤ) (x : Fin n → ℤ) (f : Fin n → ℤ[X])
    (co : ∀ i j, q ∣ x i - x j) :
    q^(n.choose 2) ∣ (Matrix.of fun i j => (f j).eval (x i)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let B := Matrix.of fun i j => (f j).eval (x i)
    choose g hg using fun j => divided (f j) (x 0)
    change _ ∣ B.det
    rw [← one_mul B.det, ← reduce_det n, ← det_mul, det_succ_row_zero]
    apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    let U := Matrix.of (fun i k : Fin n => (g (j.succAbove k)).eval (x i.succ))
    have e : (reduceMatrix n * B).submatrix Fin.succ j.succAbove =
        Matrix.of (fun i k : Fin n => (x i.succ - x 0)*U i k) := by
      apply Matrix.ext
      intro i k
      rw [submatrix_apply,reduce_entry]
      exact hg _ _
    rw [e,det_mul_column,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    apply mul_dvd_mul _ (ih (x ∘ Fin.succ) (g ∘ j.succAbove) (fun i k => co ..))
    have v : q^n = ∏ _ : Fin n, q := by simp
    rw [v]
    exact prod_dvd_prod_of_dvd _ _ (fun i _ => co ..)

end
end PairBound.Lift

-- LiftNewton.lean
/-! Polynomial lifting of a smooth quadratic branch over the integers. The same polynomial works for every point of a residue class. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

structure Curve where
  A : ℤ[X]
  B : ℤ[X]
  D : ℤ[X]

def Curve.atXY (F : Curve) (x y : ℤ) : ℤ :=
  F.A.eval x*y^2+F.B.eval x*y+F.D.eval x
def Curve.slope (F : Curve) (x y : ℤ) : ℤ :=
  F.A.eval x*(y+y)+F.B.eval x

lemma eval_congr (f : ℤ[X]) {x y : ℤ} (e : x ≡ y [ZMOD a]) :
    f.eval x ≡ f.eval y [ZMOD a] := by
  obtain ⟨g,h⟩ := divided f x
  rw [Int.modEq_iff_dvd,h]
  exact dvd_mul_of_dvd_left e.dvd _

lemma inverse {q u : ℤ} (cop : IsCoprime q u) : ∃ w, w*u ≡ 1 [ZMOD q] := by
  obtain ⟨v,w,h⟩ := cop
  exact ⟨w,Int.modEq_iff_dvd.mpr ⟨v,by linear_combination -h⟩⟩

def Curve.step (F : Curve) (w : ℤ) (f : ℤ[X]) :=
  f - C w*(F.A*f^2+F.B*f+F.D)

lemma Curve.advance (F : Curve) {q w x y : ℤ} (f : ℤ[X])
    (hx : x ≡ a [ZMOD q]) (hy : y ≡ b [ZMOD q]) (hf : f.eval x ≡ b [ZMOD q])
    (inv : w*F.slope a b ≡ 1 [ZMOD q])
    (approx : f.eval x ≡ y [ZMOD q^t]) (sol : q^(t+1) ∣ F.atXY x y) :
    (F.step w f).eval x ≡ y [ZMOD q^(t+1)] := by
  have fact : q ∣ 1 - w*(F.A.eval x*(y+f.eval x)+F.B.eval x) := by
    exact (Int.ModEq.mul_left w (((eval_congr F.A hx).mul (hy.add hf)).add
      (eval_congr F.B hx)) |>.trans inv).dvd
  have dv : q^(t+1) ∣ (y-f.eval x)*(1-w*(F.A.eval x*(y+f.eval x)+F.B.eval x)) := by
    rw [pow_succ]
    exact mul_dvd_mul approx.dvd fact
  rw [Int.modEq_iff_dvd]
  convert dvd_add dv (dvd_mul_of_dvd_right sol w) using 1
  simp only [step,atXY,eval_sub,eval_add,eval_pow,eval_mul,eval_C]
  ring

theorem branch (F : Curve) {q : ℤ} (cop : IsCoprime q (F.slope a b)) (t : ℕ) :
    ∃ f : ℤ[X], ∀ x y, x ≡ a [ZMOD q] → y ≡ b [ZMOD q] → q^t ∣ F.atXY x y →
      f.eval x ≡ y [ZMOD q^t] ∧ f.eval x ≡ b [ZMOD q] := by
  obtain ⟨w,hw⟩ := inverse cop
  induction t with
  | zero =>
    refine ⟨C b,fun x y _ _ _ => ?_⟩
    simp [Int.modEq_iff_dvd]
  | succ t ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨F.step w f,fun x y hx hy sol => ?_⟩
    obtain ⟨est,l⟩ := hf x y hx hy ((pow_dvd_pow q (by omega : t ≤ t+1)).trans sol)
    have e := F.advance f hx hy l hw est sol
    exact ⟨e,(e.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero t))).trans hy⟩

end
end PairBound.Lift

-- LiftTransfer.lean
/-! Transfer the determinant divisibility through congruences and common row factors. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

lemma cast_eq {x y : ℤ} :
    (x:ZMod (p^t)) = y ↔ x ≡ y [ZMOD (p:ℤ)^t] := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.modEq_iff_dvd,Nat.cast_pow]

lemma cast_zero {x : ℤ} :
    (x:ZMod (p^t)) = 0 ↔ (p:ℤ)^t ∣ x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]

lemma det_congr {I : Type} [Fintype I] [DecidableEq I] (B A : Matrix I I ℤ)
    (e : ∀ i j, B i j ≡ A i j [ZMOD (p:ℤ)^t]) (dv : (p:ℤ)^t ∣ A.det) :
    (p:ℤ)^t ∣ B.det := by
  let f := Int.castRingHom (ZMod (p^t))
  have h : f.mapMatrix B = f.mapMatrix A := Matrix.ext (fun i j => cast_eq.mpr (e i j))
  rw [← cast_zero] at dv ⊢
  change f B.det = 0
  rw [f.map_det,h,← f.map_det]
  exact dv

theorem transfer (B : Matrix (Fin n) (Fin n) ℤ) (x v : Fin n → ℤ)
    (f : Fin n → ℤ[X]) (co : ∀ i, x i ≡ a [ZMOD (p:ℤ)])
    (e : ∀ i j, B i j ≡ v i*(f j).eval (x i) [ZMOD (p:ℤ)^(n.choose 2)]) :
    (p:ℤ)^(n.choose 2) ∣ B.det := by
  apply det_congr B (Matrix.of (fun i j => v i*(f j).eval (x i))) e
  erw [det_mul_column v (Matrix.of (fun i j => (f j).eval (x i)))]
  exact dvd_mul_of_dvd_right (vandermonde _ x f (fun i j => ((co j).trans (co i).symm).dvd)) _

end
end PairBound.Lift

-- LiftChart.lean
/-! The row determinants have extra factors p^15 and p^6 on one lifted branch. Ratios are used only after multiplying by their denominators. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {f : ℤ[X]}

def chart (p : ℕ) (a : ℤ) (f : ℤ[X]) (w : Point) : Prop :=
  ∃ x : ℤ, x ≡ a [ZMOD (p:ℤ)] ∧ w.u ≡ w.v*x [ZMOD (p:ℤ)^15] ∧
    w.r ≡ w.s*f.eval x [ZMOD (p:ℤ)^15]

def list6 (f : ℤ[X]) : Fin 6 → ℤ[X] := ![1,X,X^2,f,X*f,X^2*f]
def list4 (f : ℤ[X]) : Fin 4 → ℤ[X] := ![1,X,f,X*f]

lemma pass6 (w : Point) (x : ℤ) (hu : w.u ≡ w.v*x [ZMOD (p:ℤ)^15])
    (hr : w.r ≡ w.s*f.eval x [ZMOD (p:ℤ)^15]) (j : Fin 6) :
    row6 w j ≡ w.v^2*w.s*(list6 f j).eval x [ZMOD (p:ℤ)^15] := by
  rw [← cast_eq]
  fin_cases j <;> simp [list6,row6,eval_pow,eval_mul,cast_eq.mpr hu,cast_eq.mpr hr] <;> ring

lemma pass4 (w : Point) (x : ℤ) (hu : w.u ≡ w.v*x [ZMOD (p:ℤ)^15])
    (hr : w.r ≡ w.s*f.eval x [ZMOD (p:ℤ)^15]) (j : Fin 4) :
    row4 w j ≡ w.v*w.s*(list4 f j).eval x [ZMOD (p:ℤ)^6] := by
  apply Int.ModEq.of_dvd (pow_dvd_pow (p:ℤ) (by decide : 6 ≤ 15))
  rw [← cast_eq]
  fin_cases j <;> simp [list4,row4,eval_mul,cast_eq.mpr hu,cast_eq.mpr hr] <;> ring

theorem lift6 {w : Fin 6 → Point} (fibre : ∀ i, chart p a f (w i)) :
    (p:ℤ)^15 ∣ (Matrix.of fun i => row6 (w i)).det := by
  choose x h u r using fibre
  have d := transfer (Matrix.of fun i => row6 (w i)) x (fun i => (w i).v^2*(w i).s)
    (list6 f) h (fun i j => pass6 _ _ (u i) (r i) j)
  exact d

theorem lift4 {w : Fin 4 → Point} (fibre : ∀ i, chart p a f (w i)) :
    (p:ℤ)^6 ∣ (Matrix.of fun i => row4 (w i)).det := by
  choose x h u r using fibre
  have d := transfer (Matrix.of fun i => row4 (w i)) x (fun i => (w i).v*(w i).s)
    (list4 f) h (fun i j => pass4 _ _ (u i) (r i) j)
  exact d

end
end PairBound.Lift

-- LiftZero.lean
/-! Combine the lowered real resolution and the new prime-power savings. The number of classes uses p, while the savings are p^6 and p^15. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {f : ℤ[X]} {D E R L M : ℕ}

theorem vanish6 {w : Fin 6 → Point}
    (small : ∀ i, Narrow R L (D*E) M c (rescale D E M (w i)))
    (fibre : ∀ i, chart p a f (w i))
    (budget : 5760*R^12*L^4 < M^7*p^15) :
    (Matrix.of (fun i => row6 (w i))).det = 0 := by
  let H := D*E
  have e := centered_bound6 _ small
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 5760*R^12*H^12*M^5*L^4 < (M*H)^12*p^15 := by
    calc
      _ = 5760*R^12*L^4*(H^12*M^5) := by ring
      _ < M^7*p^15*(H^12*M^5) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  have dv := Int.natAbs_le_of_dvd_ne_zero (lift6 fibre) ne
  rw [Int.natAbs_pow,Int.natAbs_natCast] at dv
  exact strict.not_ge ((Nat.mul_le_mul_left _ dv).trans e)

theorem vanish4 {w : Fin 4 → Point}
    (small : ∀ i, Narrow R L (D*E) M c (rescale D E M (w i)))
    (fibre : ∀ i, chart p a f (w i))
    (budget : 192*R^7*L^3 < (D*E)^2*M^3*p^6) :
    (Matrix.of (fun i => row4 (w i))).det = 0 := by
  let H := D*E
  have e := centered_bound4 _ small
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 192*R^7*H^4*M^3*L^3 < (M*H)^6*p^6 := by
    calc
      _ = 192*R^7*L^3*(H^4*M^3) := by ring
      _ < H^2*M^3*p^6*(H^4*M^3) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  have dv := Int.natAbs_le_of_dvd_ne_zero (lift4 fibre) ne
  rw [Int.natAbs_pow,Int.natAbs_natCast] at dv
  exact strict.not_ge ((Nat.mul_le_mul_left _ dv).trans e)

variable {ι : Type} {S : Finset ι} {w : ι → Point}

lemma singular6 (small : ∀ i ∈ S, Narrow R L (D*E) M c (rescale D E M (w i)))
    (fibre : ∀ i ∈ S, chart p a f (w i)) (budget : 5760*R^12*L^4 < M^7*p^15) :
    ShortKernel.singular S (row6 ∘ w) := by
  intro B h
  choose g hg he using h
  have e : B = Matrix.of fun i => row6 (w (g i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => small _ (hg i)) (fun i => fibre _ (hg i)) budget

lemma singular4 (small : ∀ i ∈ S, Narrow R L (D*E) M c (rescale D E M (w i)))
    (fibre : ∀ i ∈ S, chart p a f (w i)) (budget : 192*R^7*L^3 < (D*E)^2*M^3*p^6) :
    ShortKernel.singular S (row4 ∘ w) := by
  intro B h
  choose g hg he using h
  have e : B = Matrix.of fun i => row4 (w (g i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => small _ (hg i)) (fun i => fibre _ (hg i)) budget

end
end PairBound.Lift

-- LiftRows.lean
/-! Fifteen products of the six earlier columns give all monomials of bidegree (4,2).
Ordered first by the second degree, their centered versions have a triangular expansion. -/
namespace PairBound.Lift
open Twins Matrix Finset

def fuse {K : Type} [Mul K] (v : Fin 6 → K) : Fin 15 → K :=
  ![v 0*v 0,v 0*v 1,v 0*v 2,v 1*v 2,v 2*v 2,v 0*v 3,v 0*v 4,v 1*v 4,v 2*v 4,v 2*v 5,v 3*v 3,v 3*v 4,v 4*v 4,v 4*v 5,v 5*v 5]

def row15 (w : Point) := fuse (row6 w)
def center15 (c : ℤ) (w : Point) := fuse (centered6 c w)
def tail15 (c : ℤ) : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of ![![0,-c,c^2,-c^3,c^4,0,-c^3,c^4,-c^5,-c^6,0,0,c^6,c^7,c^8],
    ![0,0,-2*c,3*c^2,-4*c^3,0,3*c^2,-4*c^3,5*c^4,4*c^5,0,0,-6*c^5,-5*c^6,-4*c^7],
    ![0,0,0,-3*c,6*c^2,-1,-2*c,5*c^2,-9*c^3,-6*c^4,0,c^3,13*c^4,9*c^5,6*c^6],
    ![0,0,0,0,-4*c,0,0,-2*c,7*c^2,4*c^3,0,-3*c^2,-12*c^3,-7*c^4,-4*c^5],
    ![0,0,0,0,0,0,0,0,-2*c,-c^2,1,2*c,4*c^2,2*c^3,c^4],
    ![0,0,0,0,0,0,-c,c^2,-c^3,c^4,0,-c^3,2*c^4,0,-2*c^6],
    ![0,0,0,0,0,0,0,-2*c,3*c^2,-4*c^3,0,3*c^2,-8*c^3,2*c^4,8*c^5],
    ![0,0,0,0,0,0,0,0,-3*c,6*c^2,-2,-c,10*c^2,-6*c^3,-12*c^4],
    ![0,0,0,0,0,0,0,0,0,-4*c,0,-1,-4*c,6*c^2,8*c^3],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,-2*c,-2*c^2],
    ![0,0,0,0,0,0,0,0,0,0,0,-c,c^2,-c^3,c^4],
    ![0,0,0,0,0,0,0,0,0,0,0,0,-2*c,3*c^2,-4*c^3],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,-3*c,6*c^2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4*c],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def W15 (c : ℤ) : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if i < j then tail15 c i j else if i = j then 1 else 0

lemma det15 (c : ℤ) : (W15 c).det = 1 := by
  have tri : (W15 c).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [W15,not_lt_of_ge h.le,ne_of_gt h]
  rw [det_of_isUpperTriangular tri]
  exact prod_eq_one fun i _ => by simp [W15]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma columns15 (c : ℤ) (w : Point) (j : Fin 15) :
    ∑ i, row15 w i * W15 c i j = center15 c w j := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,row15,row6,W15,tail15,center15,fuse,centered6,
    delta,Twins.err] <;> ring

end PairBound.Lift

-- LiftLarge.lean
/-! The fifteen-column determinant vanishes at real resolution M whenever M^34 exceeds 15!·2^15·R^60·X^19. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {D E R L M H : ℕ}

lemma scale15 (D E M : ℕ) (w : Point) (j : Fin 15) :
    row15 (rescale D E M w) j = fuse (multiplier6 D ↑(M*E:ℕ)) j * row15 w j := by
  fin_cases j <;> simp [row15,fuse,scale6] <;> ring

set_option maxHeartbeats 1400000 in
lemma integral15 (D E M : ℕ) (c : ℤ) (w : Fin 15 → Point) :
    (Matrix.of (fun i => center15 c (rescale D E M (w i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^60*(Matrix.of (fun i => row15 (w i))).det := by
  have m : ∏ j, fuse (multiplier6 D ↑(M*E:ℕ)) j = (↑(M*(D*E):ℕ):ℤ)^60 := by
    simp [fuse,multiplier6,Fin.prod_univ_succ];ring
  rw [← m]
  apply det_scale _ _ _ (det15 c)
  intro i j
  simp only [Matrix.of_apply,← scale15]
  exact columns15 ..

lemma each15 {w : Point} (g : Narrow R L H M c w) (j : Fin 15) :
    (center15 c w j).natAbs ≤ fuse (cost6 R L H M) j := by
  fin_cases j <;> simp [center15,fuse,Int.natAbs_mul] <;> exact Nat.mul_le_mul (g.each6 _) (g.each6 _)

def largeFactor := (15:ℕ).factorial*2^15

lemma cost_product (A B C D : ℕ) :
    ∏ j, fuse ![A,A,A,B,C,D] j = A^15*B^4*C^7*D^4 := by
  simp [fuse,Fin.prod_univ_succ];ring

lemma cost_eq (R L H M a : ℕ) :
    a * ∏ j, fuse (cost6 R L H M) j = a * 2^15*R^60*H^60*M^26*L^19 := by
  unfold cost6
  rw [cost_product]
  ring

theorem centered_bound15 (w : Fin 15 → Point) (small : ∀ i, Narrow R L H M c (w i)) :
    (Matrix.of (fun i => center15 c (w i))).det.natAbs ≤ largeFactor*R^60*H^60*M^26*L^19 := by
  have h := nat_bound (Matrix.of (fun i => center15 c (w i))) (fuse (cost6 R L H M))
    (fun i => each15 (small i))
  rw [Fintype.card_fin,cost_eq] at h
  exact h

theorem vanish15 {w : Fin 15 → Point}
    (small : ∀ i, Narrow R L (D*E) M c (rescale D E M (w i)))
    (budget : largeFactor*R^60*L^19 < M^34) :
    (Matrix.of (fun i => row15 (w i))).det = 0 := by
  let H := D*E
  have e := centered_bound15 _ small
  rw [integral15,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : largeFactor*R^60*H^60*M^26*L^19 < (M*H)^60 := by
    calc
      _ = largeFactor*R^60*L^19*(H^60*M^26) := by ring
      _ < M^34*(H^60*M^26) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  exact strict.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans e)

lemma singular15 {ι : Type} {S : Finset ι} {w : ι → Point}
    (small : ∀ i ∈ S, Narrow R L (D*E) M c (rescale D E M (w i)))
    (budget : largeFactor*R^60*L^19 < M^34) :
    ShortKernel.singular S (row15 ∘ w) := by
  intro B h
  choose g hg he using h
  have e : B = Matrix.of fun i => row15 (w (g i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish15 (fun i => small _ (hg i)) budget

end
end PairBound.Lift

-- LiftQuart.lean
/-! Binary quartic coefficients and the affine coordinate where the second input is a unit. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Binary Twins

structure Quart where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quart.form (f : Quart) (z : Vec) :=
  f.a*z.2^4+f.b*z.1*z.2^3+f.c*z.1^2*z.2^2+f.d*z.1^3*z.2+f.e*z.1^4
def Quart.poly (f : Quart) : ℤ[X] :=
  C f.a+C f.b*X+C f.c*X^2+C f.d*X^3+C f.e*X^4

lemma Quart.hom (f : Quart) : Hom 4 f.form := by
  have g : Hom 3 (fun z => f.b*z.2^3+f.c*z.1*z.2^2+f.d*z.1^2*z.2+f.e*z.1^3) :=
    ⟨_,_,(Twins.Quad.mk f.e f.d f.c).hom,(Twins.Quad.mk 0 0 f.b).hom,
      fun _ => by simp only [Twins.Quad.eval];ring⟩
  have h : Hom 3 (fun z => f.a*z.2^3) :=
    ⟨_,_,Binary.zero 2,(Twins.Quad.mk 0 0 f.a).hom,fun _ => by simp only [Twins.Quad.eval];ring⟩
  exact ⟨_,_,g,h,fun _ => by simp only [form];ring⟩

lemma Quart.zero {f : Quart} (h : ∀ z, f.form z = 0) :
    f.a = 0 ∧ f.b = 0 ∧ f.c = 0 ∧ f.d = 0 ∧ f.e = 0 := by
  have a := h (0,1)
  have b := h (1,1)
  have c := h (-1,1)
  have d := h (2,1)
  have e := h (1,0)
  norm_num [form] at a b c d e
  omega

lemma Quart.eval (f : Quart) {x : ℤ} {w : Point} (e : w.u ≡ w.v*x [ZMOD (p:ℤ)^t]) :
    f.form (xy w) ≡ w.v^4*f.poly.eval x [ZMOD (p:ℤ)^t] := by
  rw [← cast_eq]
  simp [form,xy,poly,eval_add,eval_mul,eval_pow,cast_eq.mpr e]
  ring

def Quart.bounded (f : Quart) (H : ℕ) :=
  f.a.natAbs ≤ H ∧ f.b.natAbs ≤ H ∧ f.c.natAbs ≤ H ∧ f.d.natAbs ≤ H ∧ f.e.natAbs ≤ H

theorem Quart.size {f : Quart} {H B : ℕ} (bc : f.bounded B) {w : Point}
    (a : w.u.natAbs ≤ H) (b : w.v.natAbs ≤ H) :
    (f.form (xy w)).natAbs ≤ 5*B*H^4 := by
  obtain ⟨ra,rb,rc,rd,re⟩ := bc
  simp only [form,xy]
  have aux (x y z u v : ℤ) : (x+y+z+u+v).natAbs ≤
      x.natAbs+y.natAbs+z.natAbs+u.natAbs+v.natAbs := by
    omega
  apply (aux ..).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  apply le_trans (b:=B*H^4+B*H*H^3+B*H^2*H^2+B*H^3*H+B*H^4)
  · gcongr
  exact le_of_eq (by ring)

end
end PairBound.Lift

-- LiftRelation.lean
/-! Extract the short quadratic equation on the second slope. The coefficients are homogeneous quartics on the first slope. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins Binary

structure Relation where
  A : Quart
  B : Quart
  D : Quart

def Relation.onPt (F : Relation) (w : Point) :=
  F.A.form (xy w)*w.r^2+F.B.form (xy w)*w.r*w.s+F.D.form (xy w)*w.s^2

def Relation.lin (F : Relation) (w : Point) :=
  F.A.form (xy w)*(w.r+w.r)+F.B.form (xy w)*w.s

def Relation.bounded (F : Relation) (B : ℕ) :=
  F.A.bounded B ∧ F.B.bounded B ∧ F.D.bounded B

def Relation.proper (F : Relation) :=
  (∃ z, F.A.form z ≠ 0) ∨ (∃ z, F.B.form z ≠ 0) ∨ (∃ z, F.D.form z ≠ 0)

def Relation.regular (F : Relation) (w : Point) :=
  F.A.form (xy w) ≠ 0 ∨ F.B.form (xy w) ≠ 0 ∨ F.D.form (xy w) ≠ 0

def unpack (v : Fin 15 → ℤ) : Relation :=
  ⟨⟨v 10,v 11,v 12,v 13,v 14⟩,⟨v 5,v 6,v 7,v 8,v 9⟩,⟨v 0,v 1,v 2,v 3,v 4⟩⟩

lemma packed (v : Fin 15 → ℤ) (w : Point) :
    (unpack v).onPt w = ∑ j, row15 w j*v j := by
  simp [unpack,Relation.onPt,Quart.form,xy,Fin.sum_univ_succ,row15,fuse,row6]
  ring

lemma unpack_proper {v : Fin 15 → ℤ} (ne : v ≠ 0) : (unpack v).proper := by
  by_contra h
  unfold Relation.proper at h
  push Not at h
  obtain ⟨a,b,c⟩ := h
  have r := Quart.zero a
  have s := Quart.zero b
  have t := Quart.zero c
  simp only [unpack] at r s t
  apply ne
  funext j
  fin_cases j <;> simp_all

lemma unpack_bound {v : Fin 15 → ℤ} {B : ℕ} (s : ∀ j, (v j).natAbs ≤ B) :
    (unpack v).bounded B := by
  exact ⟨⟨s 10,s 11,s 12,s 13,s 14⟩,⟨s 5,s 6,s 7,s 8,s 9⟩,⟨s 0,s 1,s 2,s 3,s 4⟩⟩

lemma row_bound {w : Point} {Y : ℕ} (s : ∀ j, (row6 w j).natAbs ≤ Y) (j : Fin 15) :
    (row15 w j).natAbs ≤ (Y^2) := by
  rw [sq]
  fin_cases j <;> simp [row15,fuse,Int.natAbs_mul] <;> exact Nat.mul_le_mul (s _) (s _)

variable {ι : Type} {w : ι → Point} {S : Finset ι} {R J Z Y : ℕ} {h : ℤ}

theorem extract {H : ℕ} (b : BudgetAt R J Z Y H) (d : Data w S H J Z Y h)
    (sing : ShortKernel.singular S (row15 ∘ w)) :
    ∃ F : Relation, F.proper ∧ F.bounded (Nat.factorial 15*Y^30) ∧
      ∀ i ∈ S, F.onPt (w i) = 0 := by
  obtain ⟨v,ne,sm,l⟩ := ShortKernel.short (one_le_pow₀ b.yp)
    (fun i hi => row_bound (d.small6 i hi)) sing
  refine ⟨unpack v,unpack_proper ne,unpack_bound ?_,fun i hi => (packed v _).trans (l i hi)⟩
  simpa only [Fintype.card_fin,← pow_mul] using sm

lemma exception (pos : Positions w S J) (hn : h ≠ 0) (small : h.natAbs.divisors.card ≤ R)
    (eq : ∀ i ∈ S, eqn false (w i) = h)
    {F : Relation} (ne : F.proper) (all : ∀ i ∈ S, ¬ F.regular (w i)) :
    S.card ≤ 4*R := by
  rcases ne with a|b|c
  · exact directions pos hn small eq F.A.hom a (fun i hi => Classical.byContradiction fun e => all i hi (.inl e))
  · exact directions pos hn small eq F.B.hom b (fun i hi => Classical.byContradiction fun e => all i hi (.inr (.inl e)))
  exact directions pos hn small eq F.D.hom c (fun i hi => Classical.byContradiction fun e => all i hi (.inr (.inr e)))

end
end PairBound.Lift

-- LiftChoice.lean
/-! A fixed list of auxiliary primes suffices throughout a bin. For each point at least one of them avoids any given bounded nonzero integer. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

theorem menu {A : ℕ} (ap : 0 < A) (t : ℕ) :
    ∃ P : Finset ℕ, P.card ≤ t+1 ∧ (∀ p ∈ P, p.Prime ∧ A < p ∧ p ≤ 2^(t+1)*A) ∧
      ∀ N : ℕ, 0 < N → N ≤ A^t → ∃ p ∈ P, ¬p ∣ N := by
  induction t generalizing A with
  | zero =>
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    refine ⟨{p},by simp,by simpa using And.intro pr (And.intro l h),?_⟩
    intro N n b
    have e : N = 1 := by rw [pow_zero] at b; omega
    exact ⟨p,mem_singleton_self _,e ▸ pr.not_dvd_one⟩
  | succ t ih =>
    obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul A ap.ne'
    obtain ⟨P,u,v,w⟩ := ih (by omega : 0 < 2*A)
    refine ⟨insert p P, (card_insert_le ..).trans (Nat.succ_le_succ u),?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|s
      · exact ⟨pr,l,h.trans (Nat.mul_le_mul_right _
          (Nat.le_self_pow (by omega : t+1+1 ≠ 0) 2))⟩
      obtain ⟨qr,d,e⟩ := v q s
      exact ⟨qr,by omega,by rw [pow_succ,mul_assoc];exact e⟩
    intro N nn b
    by_cases d : p ∣ N
    · obtain ⟨M,rfl⟩ := d
      have ms : M ≤ (2*A)^t := by
        apply le_trans (b:=A^t)
        · apply Nat.le_of_mul_le_mul_left _ pr.pos
          rw [pow_succ'] at b
          exact b.trans (Nat.mul_le_mul_right _ l.le)
        exact Nat.pow_le_pow_left (by omega) _
      obtain ⟨q,m,z⟩ := w M (Nat.pos_of_mul_pos_left nn) ms
      obtain ⟨qr,lo,-⟩ := v q m
      exact ⟨q,mem_insert_of_mem m,fun dv => z ((qr.dvd_mul.mp dv).resolve_left
        (fun d' => (h.trans_lt lo).not_ge (Nat.le_of_dvd pr.pos d')))⟩
    exact ⟨p,mem_insert_self ..,d⟩

lemma cop {z : ℤ} (pr : p.Prime) (ne : ¬p ∣ z.natAbs) : IsCoprime (p:ℤ) z := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact pr.coprime_iff_not_dvd.mpr ne

lemma slope_rep {u v : ℤ} (co : IsCoprime (p:ℤ) v) :
    ∃ x : ℤ, u ≡ v*x [ZMOD (p:ℤ)^t] := by
  obtain ⟨w,r⟩ := inverse (co.pow_left (m:=t))
  refine ⟨w*u,?_⟩
  rw [← mul_assoc,mul_comm v w]
  simpa using (r.mul_right u).symm

end
end PairBound.Lift

-- LiftSmooth.lean
/-! If the derivative in the second variable vanishes, use the derivative equation itself. This loses at most two choices per point. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {F : Relation} {w : Point} {x y : ℤ}

def Relation.curve (F : Relation) (e : Bool) : Curve :=
  if e then ⟨0,C 2*F.A.poly,F.B.poly⟩ else ⟨F.A.poly,F.B.poly,F.D.poly⟩
def Relation.target (F : Relation) (e : Bool) (w : Point) :=
  if e then F.lin w else F.onPt w
def Relation.marker (F : Relation) (e : Bool) (w : Point) :=
  if e then 2*F.A.form (xy w) else F.lin w

lemma choose_derivative (pos : 0 < w.s) (reg : F.regular w) (eq : F.onPt w = 0) :
    ∃ e : Bool, F.target e w = 0 ∧ F.marker e w ≠ 0 := by
  by_cases a : F.lin w = 0
  · refine ⟨true,a,mul_ne_zero (by decide : (2:ℤ) ≠ 0) ?_⟩
    intro z
    have b : F.B.form (xy w) = 0 := by
      unfold Relation.lin at a
      rw [z,zero_mul,zero_add] at a
      exact (mul_eq_zero.mp a).resolve_right pos.ne'
    unfold Relation.onPt at eq
    rw [z,b,zero_mul,zero_mul,zero_mul,add_zero,zero_add] at eq
    have c := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero 2 pos.ne')
    exact reg.elim (fun n => n z) (fun h => h.elim (fun n => n b) (fun n => n c))
  exact ⟨false,eq,a⟩

lemma on_chart (F : Relation) (e : Bool)
    (u : w.u ≡ w.v*x [ZMOD (p:ℤ)^t]) (r : w.r ≡ w.s*y [ZMOD (p:ℤ)^t]) :
    F.target e w ≡ (w.v^4*w.s^(if e then 1 else 2))*(F.curve e).atXY x y [ZMOD (p:ℤ)^t] ∧
    F.marker e w ≡ (w.v^4*w.s^(if e then 0 else 1))*(F.curve e).slope x y [ZMOD (p:ℤ)^t] := by
  have a := cast_eq.mpr (F.A.eval u)
  have b := cast_eq.mpr (F.B.eval u)
  have d := cast_eq.mpr (F.D.eval u)
  cases e <;> constructor <;> rw [← cast_eq] <;>
    simp [Relation.target,Relation.marker,Relation.onPt,Relation.lin,Relation.curve,
      Curve.atXY,Curve.slope,a,b,d,eval_mul,cast_eq.mpr r] <;> ring

def regularPoint (C : Curve) (p : ℕ) (x y : ℤ) :=
  (p:ℤ)^15 ∣ C.atXY x y ∧ IsCoprime (p:ℤ) (C.slope x y)

lemma smooth {e : Bool} (pr : p.Prime) (h : F.target e w = 0)
    (avoid : ¬p ∣ (w.v*w.s*F.marker e w).natAbs) :
    ∃ x y : ℤ, w.u ≡ w.v*x [ZMOD (p:ℤ)^15] ∧ w.r ≡ w.s*y [ZMOD (p:ℤ)^15] ∧
      regularPoint (F.curve e) p x y := by
  rw [Int.natAbs_mul,Int.natAbs_mul] at avoid
  have cv : IsCoprime (p:ℤ) w.v :=
    cop pr (fun d => avoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _))
  have cs : IsCoprime (p:ℤ) w.s :=
    cop pr (fun d => avoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _))
  obtain ⟨x,u⟩ := slope_rep (u:=w.u) (t:=15) cv
  obtain ⟨y,r⟩ := slope_rep (u:=w.r) (t:=15) cs
  obtain ⟨a,b⟩ := on_chart F e u r
  refine ⟨x,y,u,r,?_,cop pr ?_⟩
  · rw [h] at a
    exact ((cv.pow_right.mul_right cs.pow_right).pow_left).dvd_of_dvd_mul_left
      (Int.modEq_zero_iff_dvd.mp a.symm)
  intro bad
  have dv : (p:ℤ) ∣ (F.curve e).slope x y :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using bad)
  have z := (b.of_dvd (dvd_pow_self _ (by decide : 15 ≠ 0))).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv _))
  have j := Int.natAbs_dvd_natAbs.mpr (Int.modEq_zero_iff_dvd.mp z)
  rw [Int.natAbs_natCast] at j
  exact avoid (dvd_mul_of_dvd_right j _)

end
end PairBound.Lift

-- LiftRoots.lean
/-! For a fixed first coordinate modulo the auxiliary prime, at most two smooth second coordinates are possible. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

variable {F : Curve} {x y z u v w : ℤ}

lemma cast_mod : (x:ZMod p) = y ↔ x ≡ y [ZMOD (p:ℤ)] := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.modEq_iff_dvd]

lemma cast_root (r : regularPoint F p u v) (a : (u:ZMod p) = x) :
    ((F.A.eval x:ℤ):ZMod p)*(v:ZMod p)^2 + ((F.B.eval x:ℤ):ZMod p)*v + ((F.D.eval x:ℤ):ZMod p) = 0 := by
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((dvd_pow_self _ (by decide : 15 ≠ 0)).trans r.1)
  have c := cast_mod.mp a
  simpa only [Curve.atXY,Int.cast_add,Int.cast_mul,Int.cast_pow,cast_mod.mpr (eval_congr F.A c),
    cast_mod.mpr (eval_congr F.B c),cast_mod.mpr (eval_congr F.D c)] using z

lemma other [Fact p.Prime] (r : regularPoint F p x y) (s : regularPoint F p u v)
    (a : (u:ZMod p) = x) (ne : (v:ZMod p) ≠ y) :
    ((F.A.eval x:ℤ):ZMod p)*((v:ZMod p)+y) + ((F.B.eval x:ℤ):ZMod p) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination cast_root s a - cast_root r (rfl : (x:ZMod p) = x)

lemma two (pr : p.Prime) (r : regularPoint F p x y) (s : regularPoint F p u v)
    (m : regularPoint F p z w) (a : (u:ZMod p) = x) (b : (z:ZMod p) = x)
    (l : (v:ZMod p) ≠ y) (k : (w:ZMod p) ≠ y) : (v:ZMod p) = w := by
  let _ := Fact.mk pr
  by_contra ne
  have d := other r s a l
  have e := other r m b k
  have j : ((F.A.eval x:ℤ):ZMod p) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination d-e
  have zero : (F.slope x y:ZMod p) = 0 := by
    simp only [Curve.slope,Int.cast_add,Int.cast_mul,j,zero_mul,zero_add]
    simpa only [j,zero_mul,zero_add] using d
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp zero
  have pv := Int.natAbs_dvd_natAbs.mpr dv
  have co := Int.isCoprime_iff_nat_coprime.mp r.2
  rw [Int.natAbs_natCast] at pv co
  exact pr.coprime_iff_not_dvd.mp co pv

theorem two_images {ι : Type} {x y : ι → ℤ} {S : Finset ι}
    (pr : p.Prime) (r : ∀ i ∈ S, regularPoint F p (x i) (y i))
    (a : ∀ i ∈ S, ∀ j ∈ S, (x i:ZMod p) = x j) :
    (S.image (fun i => (y i:ZMod p))).card ≤ 2 := by
  by_contra! gt
  obtain ⟨b,hb,c,hc,d,hd,l,k,n⟩ := two_lt_card.mp gt
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  exact n (two pr (r i hi) (r j hj) (r e he) (a j hj i hi) (a e he i hi) l.symm k.symm)

end
end PairBound.Lift

-- LiftFibres.lean
/-! A uniform estimate per polynomial branch costs at most twice the auxiliary prime for each selected equation. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {ι : Type} {S T : Finset ι} {w : ι → Point} {F : Curve} {x y : ι → ℤ}
  {L A B : ℕ}

def cheap (w : ι → Point) (S : Finset ι) (p L : ℕ) : Prop :=
  ∀ T ⊆ S, ∀ (a : ℤ) (f : ℤ[X]), (∀ i ∈ T, chart p a f (w i)) →
    T.card ≤ L

lemma one_fibre (k : cheap w S p L) (sub : T ⊆ S)
    (u : ∀ i ∈ T, (w i).u ≡ (w i).v*x i [ZMOD (p:ℤ)^15])
    (v : ∀ i ∈ T, (w i).r ≡ (w i).s*y i [ZMOD (p:ℤ)^15])
    (r : ∀ i ∈ T, regularPoint F p (x i) (y i))
    (a : ∀ i ∈ T, ∀ j ∈ T, (x i:ZMod p) = x j)
    (b : ∀ i ∈ T, ∀ j ∈ T, (y i:ZMod p) = y j) :
    T.card ≤ L := by
  rcases T.eq_empty_or_nonempty with e|⟨j,hj⟩
  · simp [e]
  obtain ⟨f,g⟩ := branch F (r j hj).2 15
  apply k T sub (x j) f
  intro i hi
  have e := cast_mod.mp (a i hi j hj)
  have h := (g _ _ e (cast_mod.mp (b i hi j hj)) (r i hi).1).1
  exact ⟨x i,e,u i hi,(v i hi).trans (h.symm.mul_left _)⟩

theorem fibres (k : cheap w S p L) (pr : p.Prime) (sub : T ⊆ S)
    (u : ∀ i ∈ T, (w i).u ≡ (w i).v*x i [ZMOD (p:ℤ)^15])
    (v : ∀ i ∈ T, (w i).r ≡ (w i).s*y i [ZMOD (p:ℤ)^15])
    (r : ∀ i ∈ T, regularPoint F p (x i) (y i)) :
    T.card ≤ L*2*p := by
  let _ := Fact.mk pr
  let α (i : ι) := (x i : ZMod p)
  let β (i : ι) := (y i : ZMod p)
  apply (card_le_mul_card_image_of_maps_to (s:=T) (t:=univ) (f:=α)
    (fun i _ => mem_univ _) (L*2) ?_).trans
  · rw [card_univ,ZMod.card]
  intro a _
  let U := T.filter (fun i => α i = a)
  have small : U ⊆ T := filter_subset ..
  have same (i) (hi : i ∈ U) (j) (hj : j ∈ U) : α i = α j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have z : (U.image β).card ≤ 2 := two_images pr (fun i hi => r i (small hi)) same
  apply (card_le_mul_card_image_of_maps_to (s:=U) (t:=U.image β) (f:=β)
    (fun i hi => mem_image_of_mem _ hi) L ?_).trans (Nat.mul_le_mul_left _ z)
  intro b _
  let V := U.filter (fun i => β i = b)
  have sm : V ⊆ U := filter_subset ..
  have st := sm.trans small
  exact one_fibre k (st.trans sub) (fun i hi => u i (st hi)) (fun i hi => v i (st hi))
    (fun i hi => r i (st hi)) (fun i hi j hj => same i (sm hi) j (sm hj))
    (fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem fixed_prime {F : Relation} {e : Bool}
    (k : cheap w S p L) (pr : p.Prime) (sub : T ⊆ S)
    (good : ∀ i ∈ T, F.target e (w i) = 0 ∧ ¬p ∣ ((w i).v*(w i).s*F.marker e (w i)).natAbs) :
    T.card ≤ L*2*p := by
  choose! x y u v r using fun i hi => smooth pr (good i hi).1 (good i hi).2
  exact fibres k pr sub u v r

end
end PairBound.Lift

-- LiftHeight.lean
/-! A single polynomial height bound for the integer to avoid, including both denominators. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {B Y : ℕ} {w : Point} {F : Relation}

lemma coordinates (s : ∀ j, (row6 w j).natAbs ≤ Y) (vp : 0 < w.v) (sp : 0 < w.s) :
    w.u.natAbs ≤ Y ∧ w.v.natAbs ≤ Y ∧ w.r.natAbs ≤ Y ∧ w.s.natAbs ≤ Y := by
  have a := s 0
  have b := s 2
  have c := s 3
  simp [row6, Int.natAbs_mul,Int.natAbs_pow] at a b c
  have pos := Int.natAbs_pos.mpr sp.ne'
  have vv := pow_pos (Int.natAbs_pos.mpr vp.ne') 2
  exact ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_right _ pos).trans b),
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_right _ pos).trans a),
    (Nat.le_mul_of_pos_left _ vv).trans c,(Nat.le_mul_of_pos_left _ vv).trans a⟩

def height (Y : ℕ) := 15*Nat.factorial 15*Y^37

lemma marker_bound (s : ∀ j, (row6 w j).natAbs ≤ Y) (vp : 0 < w.v) (sp : 0 < w.s)
    (b : F.bounded B) (e : Bool) :
    (F.marker e w).natAbs ≤ 15*B*Y^5 := by
  obtain ⟨u,v,r,g⟩ := coordinates s vp sp
  have yp := (Int.natAbs_pos.mpr sp.ne').trans_le g
  have a := Quart.size b.1 u v
  have d := Quart.size b.2.1 u v
  cases e
  · change (F.A.form (xy w)*(w.r+w.r)+F.B.form (xy w)*w.s).natAbs ≤ _
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul a
      ((Int.natAbs_add_le ..).trans (Nat.add_le_add r r))) (Nat.mul_le_mul d g)).trans
    exact le_of_eq (by ring)
  change (2*F.A.form (xy w)).natAbs ≤ _
  rw [Int.natAbs_mul]
  change 2*(F.A.form (xy w)).natAbs ≤ _
  calc
    _ ≤ 3*(5*B*Y^4)*Y := (Nat.mul_le_mul (by decide : 2 ≤ 3) a).trans (Nat.le_mul_of_pos_right _ yp)
    _ = _ := by ring

lemma height_bound (s : ∀ j, (row6 w j).natAbs ≤ Y) (vp : 0 < w.v) (sp : 0 < w.s)
    (b : F.bounded (Nat.factorial 15*Y^30)) (e : Bool) :
    (w.v*w.s*F.marker e w).natAbs ≤ height Y := by
  obtain ⟨-,v,-,g⟩ := coordinates s vp sp
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul v g) (marker_bound s vp sp b e)).trans
  unfold height;exact le_of_eq (by ring)

end
end PairBound.Lift

-- LiftBin.lean
/-! Charge one auxiliary prime and one of two equations for each regular point. The list of available primes is shared within the real interval. -/
namespace PairBound.Lift
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

variable {p n t m : ℕ} {a b c d : ℤ}

open Twins
variable {ι : Type} {w : ι → Point} {S T : Finset ι} {R J Z Y A G H : ℕ} {h : ℤ}

def Ready (R Y A G : ℕ) := 0 < A ∧ 0 < G ∧ ∃ t : ℕ, height Y*G ≤ A^t ∧ 2^(t+1) ≤ R

lemma regular_count (prep : Ready R Y A G)
    (k : ∀ p : ℕ, p.Prime → A < p → ¬p ∣ G → cheap w S p (R^14)) (d : Data w S H J Z Y h)
    (sub : T ⊆ S) {F : Relation} (b : F.bounded (Nat.factorial 15*Y^30))
    (reg : ∀ i ∈ T, F.regular (w i)) (eq : ∀ i ∈ T, F.onPt (w i) = 0) :
    T.card ≤ 4*R^16*A := by
  obtain ⟨ap,gp,t,size,lt⟩ := prep
  obtain ⟨P,pc,pr,avoid⟩ := menu ap t
  have ok (i) (hi : i ∈ T) : ∃ z : ℕ × Bool, z ∈ P.filter (fun p => ¬p ∣ G) ×ˢ univ ∧ F.target z.2 (w i) = 0 ∧
      ¬z.1 ∣ ((w i).v*(w i).s*F.marker z.2 (w i)).natAbs := by
    have vp := d.vp i (sub hi)
    have sp := d.sp i (sub hi)
    obtain ⟨e,m,ne⟩ := choose_derivative sp (reg i hi) (eq i hi)
    have pos := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero vp.ne' sp.ne') ne)
    obtain ⟨p,hp,dv⟩ := avoid _ (Nat.mul_pos pos gp)
      ((Nat.mul_le_mul_right _ (height_bound (d.small6 i (sub hi)) vp sp b e)).trans size)
    exact ⟨(p,e),mem_product.mpr ⟨mem_filter.mpr ⟨hp,fun v => dv (dvd_mul_of_dvd_right v _)⟩,
      mem_univ _⟩,m,fun v => dv (dvd_mul_of_dvd_left v _)⟩
  choose! key m r dv using ok
  apply (card_le_mul_card_image_of_maps_to m (R^14*2*(R*A)) ?_).trans
  · have lc : (P.filter (fun p => ¬p ∣ G)).card ≤ R := (card_filter_le ..).trans
      (pc.trans ((Nat.lt_two_pow_self (n:=t+1)).le.trans lt))
    rw [card_product,card_univ,Fintype.card_bool]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 lc)).trans
    exact le_of_eq (by ring)
  intro z hz
  obtain ⟨p,lo,up⟩ := pr z.1 (mem_filter.mp (mem_product.mp hz).1).1
  let U := T.filter (fun i => key i = z)
  have su : U ⊆ T := filter_subset ..
  apply le_trans _ (Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_right _ lt)))
  apply fixed_prime (e:=z.2) (F:=F) (k z.1 p lo (mem_filter.mp (mem_product.mp hz).1).2)
    p (su.trans sub)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact ⟨r i (su hi),dv i (su hi)⟩

theorem bin (prep : Ready R Y A G)
    (k : ∀ p : ℕ, p.Prime → A < p → ¬p ∣ G → cheap w S p (R^14)) (b : BudgetAt R J Z Y H)
    (d : Data w S H J Z Y h) (sing : ShortKernel.singular S (row15 ∘ w)) :
    S.card ≤ R^17*A := by
  obtain ⟨F,ne,bd,eq⟩ := extract b d sing
  let T := S.filter (fun i => F.regular (w i))
  let U := S.filter (fun i => ¬F.regular (w i))
  have sub : T ⊆ S := filter_subset ..
  have su : U ⊆ S := filter_subset ..
  have reg : T.card ≤ 4*R^16*A := regular_count prep k d sub bd
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => eq i (sub hi))
  have sing : U.card ≤ 4*R := exception (d.sub su).toPositions d.hn
    (b.tau _ (Int.natAbs_ne_zero.mpr d.hn) (d.hr.trans b.max_shift))
    (d.sub su).eq ne (fun _ hi => (mem_filter.mp hi).2)
  have left : R ≤ R^16*A := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ prep.1)
  have large := b.large
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => F.regular (w i))]
  apply (Nat.add_le_add reg sing).trans
  calc
    _ ≤ 8*(R^16*A) := by rw [mul_assoc];omega
    _ ≤ R*(R^16*A) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end
end PairBound.Lift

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
  error : G ∣ err x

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
  error : (err p).natAbs ≤ R*((M*H)^2*G)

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

-- BlendLarge.lean
/-! The fifteen-column determinant at the real place and the prime powers dividing a shift. Use independent centers. -/
namespace PairBound.Blend
open Twins Mixed Lift Finset Matrix
open scoped Classical
noncomputable section

variable {N G M R X A Y L D E H q : ℕ} {b c a h : ℤ}

lemma each15 {w : Point} (p : Pad G N b w) (j : Fin 15) :
    fuse (factors6 G N) j ∣ center15 b w j := by
  fin_cases j <;> simp [center15,fuse] <;> exact mul_dvd_mul (p.each6 _) (p.each6 _)

lemma local15 {w : Fin 15 → Point} (s : ∀ i, Pad G N b (w i)) :
    (G:ℤ)^11*N^34 ∣ (Matrix.of fun i => row15 (w i)).det := by
  have e : ∏ j, fuse (factors6 G N) j = (G:ℤ)^11*N^34 := by
    simp [factors6,fuse,Fin.prod_univ_succ];ring
  rw [← e]
  apply columns_dvd _ _ _ (det15 b)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns15 b (w i) j).symm ▸ each15 (s i) j

lemma real15 {w : Point} (s : Mixed.Narrow G R X H A c w) (j : Fin 15) :
    (center15 c w j).natAbs ≤ fuse (Mixed.cost6 G R X H A) j := by
  fin_cases j <;> simp [center15,fuse,Int.natAbs_mul] <;> exact Nat.mul_le_mul (s.each6 _) (s.each6 _)

lemma cost_eq (G R X H M a : ℕ) :
    a * ∏ j, fuse (Mixed.cost6 G R X H M) j = a * 2^15*R^60*H^60*M^26*X^19*G^11 := by
  unfold Mixed.cost6
  rw [cost_product]
  ring

theorem centered15 (w : Fin 15 → Point) (small : ∀ i, Mixed.Narrow G R X H A c (w i)) :
    (Matrix.of (fun i => center15 c (w i))).det.natAbs ≤ largeFactor*R^60*H^60*A^26*X^19*G^11 := by
  have t := nat_bound (Matrix.of (fun i => center15 c (w i))) (fuse (Mixed.cost6 G R X H A))
    (fun i => real15 (small i))
  rw [Fintype.card_fin,cost_eq] at t
  exact t

theorem vanish15 {w : Fin 15 → Point}
    (s : ∀ i, Mixed.Narrow G R X (D*E) A c (rescale D E A (w i)))
    (t : ∀ i, Pad G N b (w i)) (gp : 0 < G) (ap : 0 < A)
    (u : largeFactor*R^60*X^19 < (A*N)^34) :
    (Matrix.of (fun i => row15 (w i))).det = 0 := by
  let H := D*E
  have e := centered15 _ s
  rw [integral15,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : largeFactor*R^60*H^60*A^26*X^19*G^11 < (A*H)^60*(G^11*N^34) := by
    calc
      _ = largeFactor*R^60*X^19*(H^60*A^26*G^11) := by ring
      _ < (A*N)^34*(H^60*A^26*G^11) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H;ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local15 t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular15 {ι : Type} {S : Finset ι} {w : ι → Point}
    (s : ∀ i ∈ S, Mixed.Narrow G R X (D*E) A c (rescale D E A (w i)))
    (t : ∀ i ∈ S, Pad G N b (w i)) (gp : 0 < G) (ap : 0 < A)
    (u : largeFactor*R^60*X^19 < (A*N)^34) : ShortKernel.singular S (row15 ∘ w) := by
  intro B r
  choose f hf he using r
  have e : B = Matrix.of fun i => row15 (w (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish15 (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap u

end
end PairBound.Blend

-- BlendZero.lean
/-! The divisibility from lifting along the curve is coprime to the contribution from primes dividing the shift. -/
namespace PairBound.Blend
open Twins Mixed Lift Finset Matrix

variable {G N D E R X A q : ℕ} {c b a : ℤ} {f : Polynomial ℤ}

lemma together {d r u : ℕ} {K : ℤ} (cq : IsCoprime (q:ℤ) (G:ℤ))
    (dv : (N:ℤ) ∣ G) (x : (G:ℤ)^d*N^r ∣ K) (y : (q:ℤ)^u ∣ K) :
    (G:ℤ)^d*N^r*q^u ∣ K := by
  have cn := cq.of_isCoprime_of_dvd_right dv
  exact (cq.pow_right.mul_right cn.pow_right).pow_left.symm.mul_dvd x y

theorem vanish6 {p : Fin 6 → Point}
    (s : ∀ i, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7*q^15) (cq : IsCoprime (q:ℤ) (G:ℤ))
    (hf : ∀ i, chart q a f (p i)) :
    (Matrix.of (fun i => row6 (p i))).det = 0 := by
  let H := D*E
  have e := Mixed.centered_bound6 _ s
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 5760*R^12*H^12*A^5*X^4*G^2 < (A*H)^12*(G^2*N^7*q^15) := by
    calc
      _ = 5760*R^12*X^4*(H^12*A^5*G^2) := by ring
      _ < (A*N)^7*q^15*(H^12*A^5*G^2) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (together cq (t 0).low (local6 t) (lift6 hf)) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular6 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7*q^15) (cq : IsCoprime (q:ℤ) (G:ℤ))
    (hf : ∀ i ∈ S, chart q a f (p i)) : ShortKernel.singular S (row6 ∘ p) := by
  intro B h
  choose g hg he using h
  have e : B = Matrix.of fun i => row6 (p (g i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => s _ (hg i)) (fun i => t _ (hg i)) gp ap u cq (fun i => hf _ (hg i))

theorem vanish4 {p : Fin 4 → Point}
    (s : ∀ i, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3*q^6) (cq : IsCoprime (q:ℤ) (G:ℤ))
    (hf : ∀ i, chart q a f (p i)) :
    (Matrix.of (fun i => row4 (p i))).det = 0 := by
  let H := D*E
  have e := Mixed.centered_bound4 _ s
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 192*R^7*H^4*A^3*X^3*G < (A*H)^6*(G*N^3*q^6) := by
    calc
      _ = 192*R^7*X^3*(H^4*A^3*G) := by ring
      _ < (D*E)^2*(A*N)^3*q^6*(H^4*A^3*G) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have l4 := local4 t
  have dv := together (d:=1) (r:=3) cq (t 0).low (by rw [pow_one];exact l4) (lift4 hf)
  rw [pow_one] at dv
  have ht := Int.natAbs_le_of_dvd_ne_zero dv ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular4 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3*q^6) (cq : IsCoprime (q:ℤ) (G:ℤ))
    (hf : ∀ i ∈ S, chart q a f (p i)) : ShortKernel.singular S (row4 ∘ p) := by
  intro B h
  choose g hg he using h
  have e : B = Matrix.of fun i => row4 (p (g i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => s _ (hg i)) (fun i => t _ (hg i)) gp ap u cq (fun i => hf _ (hg i))

end PairBound.Blend

-- LiftOutside.lean
/-! Count the points outside the exceptional lines. Force an auxiliary curve in each real bin before lifting its smooth branches. -/
namespace PairBound.Lift
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {W U V : ℕ}

variable {P : ℕ}

def four (R D E X M P : ℕ) := 192*R^7*X^3 < (D*E)^2*M^3*P^6
def six (R X M P : ℕ) := 5760*R^12*X^4 < M^7*P^15
def fifteen (R X M : ℕ) := largeFactor*R^60*X^19 < M^34

theorem binned (prep : Ready R Y P 1) (sing : fifteen R X M) (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Partition R D E X M W U)
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : four R D E X M P ∨
      (six R X M P ∧ (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ ∀ i ∈ S, clean4 (p i) D E R V W)) :
    S.card ≤ R^17*P*(M*R+1) := by
  let key (i) := cell D E M (p i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have n (i) (hi : i ∈ S) := narrow (ar i hi) rp l.hp l.low l.high (a.eq i hi) a.hr
  have m (i) (hi : i ∈ S) : key i ∈ range (M*R+1) := by
    apply mem_range.mpr
    have z := (n i hi).l
    rw [Int.natAbs_natCast] at z
    exact Nat.lt_succ_of_le z
  apply (card_le_mul_card_image_of_maps_to m (R^17*P) ?_).trans
  · rw [card_range]
  intro c _
  let T := S.filter (fun i => key i = c)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have nr (i) (hi : i ∈ T) : Narrow R X (D*E) M c (rescale D E M (p i)) := by
    rw [← show key i = c from (mem_filter.mp hi).2]
    exact n i (sub hi)
  apply bin prep _ b d (singular15 nr sing)
  intro q _ ql _ V' sv a' f hf
  have sub' := sv.trans sub
  have g' := d.sub sv
  have nv (i) (hi : i ∈ V') := nr i (sv hi)
  have close : Close p V' D E R X W :=
    ⟨g'.one,fun i hi => ar i (sub' hi),fun i hi j hj =>
      close_cross (nv i hi) (nv j hj) l.size l.mp,l.td,l.te⟩
  have reg := prune3 close a.hn g'.eq l.cubic (fun i hi => good i (sub' hi))
  rcases mode with u|⟨u,cost,g⟩
  · have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 6))
    exact (linear_count b g' reg (Lift.singular4 nv hf v)).trans
      (Nat.pow_le_pow_right rp (by decide))
  have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 15))
  exact quadratic_count b g' reg (prune4 close a.hn g'.eq cost (fun i hi => g i (sub' hi)))
    (Lift.singular6 nv hf v)

end PairBound.Lift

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
  have e : err (rescale D E M x) = -h * (↑(M*(D*E)):ℤ)^2 := by
    rw [← eq]
    simp only [eqn,Bool.false_eq_true,ite_false,rescale,err,Nat.cast_mul]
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
  have f : err x = -h := by rw [← eq];simp [eqn,err]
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

-- BlendBins.lean
/-! Refine the original modular and real cells by lifted branches at an auxiliary prime outside the shift. -/
namespace PairBound.Blend
open Twins Mixed Lift Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z A W N G U V : ℕ} {h : ℤ}

variable {P : ℕ}

theorem binned (prep : Lift.Ready R Y P G) (sing : fifteen R X M) (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Split R D E X A N G M W U)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : four R D E X M P ∨
      (six R X M P ∧ R^14*W^3*X ≤ V^2*(D*E) ∧ ∀ i ∈ S, clean (p i) D E R V N W)) :
    S.card ≤ R^17*P*(M*R+N) := by
  have z (i) (hi : i ∈ S) := local_center l.np (un i hi)
  choose! idx cnt dv using z
  let key (i) := (Mixed.cell D E A (p i),idx i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have bp : 16 ≤ R := le_trans (by decide) b.large
  have n (i) (hi : i ∈ S) := Mixed.narrow (ar i hi) rp (Nat.mul_pos l.dp l.ep)
    l.low l.high (a.eq i hi) hr
  have m (i) (hi : i ∈ S) : key i ∈ range (A*R+1) ×ˢ range N := by
    have e := (n i hi).l
    rw [Int.natAbs_natCast] at e
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (cnt i hi)⟩
  apply (card_le_mul_card_image_of_maps_to m (R^17*P) ?_).trans_eq
  · rw [card_product,card_range,card_range,← l.prod];ring
  rintro ⟨c,f⟩ _
  let T := S.filter (fun i => key i = (c,f))
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have eq (i) (hi : i ∈ T) : Mixed.cell D E A (p i) = c ∧ idx i = f :=
    Prod.mk.inj (mem_filter.mp hi).2
  have nr (i) (hi : i ∈ T) : Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)) := by
    rw [← (eq i hi).1]
    exact n i (sub hi)
  have nt (i) (hi : i ∈ T) : Pad G N f (p i) := by
    rw [← (eq i hi).2]
    exact pad l.div l.sqr (d.eq i hi) div (un i (sub hi)) (dv i (sub hi))
  have sw : 2*R^2*(D*E) ≤ A*(N*W) := by rw [← mul_assoc A,l.prod];exact l.size
  rw [← l.prod] at mode sing
  apply Lift.bin prep _ b d (Blend.singular15 nr nt l.gp l.ap sing)
  intro q pr ql av V' sv a' g hq
  have cq := Lift.cop (z:=(G:ℤ)) pr (by simpa using av)
  have sub' := sv.trans sub
  have g' := d.sub sv
  have nv (i) (hi : i ∈ V') := nr i (sv hi)
  have nw (i) (hi : i ∈ V') := nt i (sv hi)
  have close : Mixed.Close p V' D E R X W N :=
    ⟨g'.one,fun i hi => ar i (sub' hi),l.np,fun i hi => un i (sub' hi),
      fun i hi j hj => pad_cross (nw i hi) (nw j hj),
      fun i hi j hj => Mixed.close_cross (nv i hi) (nv j hj) sw l.ap,l.td,l.te⟩
  have reg := Mixed.prune3 close a.hn bp l.dp l.ep g'.eq l.cubic (fun i hi => good i (sub' hi))
  rcases mode with u|⟨u,cost,clean⟩
  · have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 6))
    exact (linear_count b g' reg (Blend.singular4 nv nw l.gp l.ap v cq hq)).trans
      (Nat.pow_le_pow_right rp (by decide))
  have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 15))
  exact quadratic_count b g' reg (Mixed.prune4 close a.hn bp l.dp l.ep g'.eq cost
    (fun i hi => clean i (sub' hi))) (Blend.singular6 nv nw l.gp l.ap v cq hq)

end PairBound.Blend

-- BlendMiddle.lean
/-! Global cost with a lifted auxiliary equation.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Blend
open Twins Mixed Lift Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A N G : ℕ}
variable {W U V L : ℕ}

structure Costs (R Z D E X A N G M W U V L P : ℕ) : Prop extends Split R D E X A N G M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*X^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  big : fifteen R X M
  bins : R^17*P*(M*R+N) ≤ L
  mode : four R D E X M P ∨ (six R X M P ∧
    R^14*W^3*X ≤ V^2*(D*E) ∧ price R D E V (R*(2*W+1)) ≤ L^2)

theorem middle {Q : ℕ} (prep : Lift.Ready R Y Q G) (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Blend.Costs R Z D E X A N G M W U V L Q) :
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
  · have e := Blend.binned (V:=V) prep c.big b d (fun i hi => ar i (sub hi)) c.toSplit div hr (fun i hi => un i (sub hi)) good (.inl z)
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
    (Blend.binned prep c.big b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toSplit
      div hr (fun i hi => un i (sub (asub hi))) (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Blend

-- LiftMiddle.lean
/-! Reinsert both line families with their original global cost. -/
namespace PairBound.Lift
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {W U V L : ℕ}

structure Costs (R Z D E X M W U V L P : ℕ) : Prop extends Partition R D E X M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*R^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  big : fifteen R X M
  bins : R^17*P*(M*R+1) ≤ L
  mode : four R D E X M P ∨ (six R X M P ∧
    (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ price R D E V (2*W+1) ≤ L^2)

theorem middle {P : ℕ} (prep : Ready R Y P 1) (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Lift.Costs R Z D E X M W U V L P) :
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
  · have e := Lift.binned (V:=V) prep c.big b d (fun i hi => ar i (sub hi)) c.toPartition good (.inl z)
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
    (Lift.binned prep c.big b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toPartition
      (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Lift

-- LiftScales.lean
/-! Power bookkeeping for the middle rectangles. Here R grows slowly,
X = R^(3570k), M = R^(1995k+6), and D E = R^(i+m). -/
namespace PairBound.Lift
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 1785*k) (b : m ≤ 1785*k)
    (lo : 2016*k ≤ i+m) :
    Partition R (R^i) (R^m) (R^(3570*k)) (R^(1995*k+6)) (R^(i+m-1995*k)) (R^(i+m-1610*k)) := by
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

lemma det4_sizes (rp : 5760 ≤ R) (lo : 2300*k ≤ i+m) :
    four R (R^i) (R^m) (R^(3570*k)) (R^(1995*k+6)) (R^(21*k)) := by
  unfold four
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 192 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma det6_sizes (rp : 5760 ≤ R) :
    six R (R^(3570*k)) (R^(1995*k+6)) (R^(21*k)) := by
  unfold six
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using rp : 5760 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma det15_sizes (rp : 5760 ≤ R) (f : largeFactor ≤ R) :
    fifteen R (R^(3570*k)) (R^(1995*k+6)) := by
  unfold fifteen
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using f : largeFactor ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma quartic_sizes (rp : 32 ≤ R) (lo : 2016*k ≤ i+m) :
    (2*R^2*(R^(i+m-1995*k))^3*R^(3570*k))^2 ≤ (R^(i+m-1207*k+2))^4*(R^i*R^m)^2 := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1)))) 2).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end PairBound.Lift

-- LiftCosts.lean
/-! The 48/85 exponent in the critical range. -/
namespace PairBound.Lift
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma costs (rp : 5760 ≤ R) (f : largeFactor ≤ R) (kp : 1 ≤ k) (a : i ≤ 1785*k) (b : m ≤ 1785*k)
    (lo : 2016*k ≤ i+m) (hi : i+m ≤ 2562*k) :
    Lift.Costs R (R^(357000*k)) (R^i) (R^m) (R^(3570*k)) (R^(1995*k+6)) (R^(i+m-1995*k))
      (R^(i+m-1610*k)) (R^(i+m-1207*k+2)) (R^(2016*k+28)) (R^(21*k)) := by
  have pos : 0 < R := by omega
  have r : 32 ≤ R := by omega
  refine ⟨Lift.split_sizes r kp a b lo,?_,?_,Nat.pow_le_pow_right pos (by omega),?_,det15_sizes rp f,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp;omega : 4 ≤ R^1)))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · have e : R^(1995*k+6)*R + 1 ≤ R^(1995*k+8) := by
      rw [← pow_succ,show 1995*k+8 = 1995*k+6+1+1 by omega,pow_succ' R (1995*k+6+1)]
      have d : 0 < R^(1995*k+6+1) := by positivity
      have t := Nat.mul_le_mul_right (R^(1995*k+6+1)) (show 2 ≤ R by omega)
      omega
    apply (Nat.mul_le_mul_left (R^17*R^(21*k)) e).trans
    rw [← pow_add,← pow_add];exact Nat.pow_le_pow_right pos (by omega)
  by_cases big : 2300*k ≤ i+m
  · exact Or.inl (Lift.det4_sizes rp big)
  refine Or.inr ⟨Lift.det6_sizes rp,Lift.quartic_sizes r lo,?_⟩
  have e : 2*R^(i+m-1995*k)+1 ≤ R^(i+m-1995*k+1) := by
    rw [pow_succ']
    have d : 0 < R^(i+m-1995*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-1995*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

theorem critical (prep : Ready R Y (R^(21*k)) 1) (rp : 5760 ≤ R) (f : largeFactor ≤ R) (kp : 1 ≤ k) (a : i ≤ 1785*k) (b : m ≤ 1785*k)
    (lo : 2016*k ≤ i+m) (hi : i+m ≤ 2562*k) (bu : Budget R J (R^(357000*k)) Y)
    (data : Data p S R J (R^(357000*k)) Y h)
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(3570*k)) (p q)) :
    S.card ≤ R^(2016*k+29) := by
  apply (Lift.middle prep bu data ar (Lift.costs rp f kp a b lo hi)).trans
  rw [show 2016*k+29 = 2016*k+28+1 by omega,pow_succ' R (2016*k+28)]
  exact Nat.mul_le_mul_right _ (by omega)

end PairBound.Lift

-- LiftSetup.lean
/-! Work at X = R^(3570k). Reuse the original volume and divisor estimates with parameter 85k. -/
namespace PairBound.Lift
open Twins Binary Finset Filter
open scoped Classical

variable {k j R : ℕ}

structure Environment (k j R : ℕ) : Prop where
  core : Setup (85*k) j R
  fac : largeFactor ≤ R
  large : 2^(20000+1) ≤ R

set_option exponentiation.threshold 21000 in
lemma prepare (kp : 1 ≤ k) : ∀ᶠ j : ℕ in atTop, Environment k j (2^j) := by
  filter_upwards [Twins.prepare (show 1 ≤ 85*k by omega),eventually_ge_atTop largeFactor,
    eventually_ge_atTop 20001] with j c f b
  exact ⟨c,f.trans (Nat.lt_two_pow_self.le),Nat.pow_le_pow_right (by decide : 0 < 2) (show 20000+1 ≤ j from b)⟩

lemma Environment.ready (s : Environment k j R) : Ready R ((R^(3570*k))^3) (R^(21*k)) 1 := by
  have pos := s.core.pos
  have kp := s.core.kp
  refine ⟨by positivity,by decide,20000,?_,s.large⟩
  rw [mul_one]
  have z : 15*Nat.factorial 15 ≤ R^1 := by
    rw [pow_one]
    apply le_trans _ s.fac
    unfold largeFactor
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold height
  apply (Nat.mul_le_mul_right _ z).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

lemma Environment.price (s : Environment k j R) :
    Budget R (bits (85*k) j) (R^(357000*k)) ((R^(3570*k))^3) := by
  have v := s.core.budget
  rwa [show 4200*(85*k) = 357000*k by omega,show 42*(85*k) = 3570*k by omega] at v

end PairBound.Lift

-- LiftTotal.lean
/-! Uniform count of all ordered pairs of large square witnesses,
with multiplicity, at power cutoffs. -/
namespace PairBound.Lift
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
variable {x : Point}

lemma rectangle (w : Environment k j R) (a : Data p S R (bits (85*k) j) (R^(4200*(85*k))) ((R^(42*(85*k)))^3) h)
    (u : i ≤ 21*(85*k)) (v : m ≤ 21*(85*k)) (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*(85*k))) (p q)) :
    S.card ≤ R^(2016*k+29) := by
  have rp := w.core.pos
  have kp := w.core.kp
  by_cases lo : 2016*k ≤ i+m
  · by_cases hi : i+m ≤ 2562*k
    · rw [show 4200*(85*k) = 357000*k by omega,show 42*(85*k) = 3570*k by omega] at a
      rw [show 42*(85*k) = 3570*k by omega] at ar
      exact Lift.critical w.ready w.core.large w.fac (by omega) (by omega) (by omega) lo hi w.price a ar
    apply (upper w.core.limit a (Nat.le_self_pow (by omega) _) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*(85*k)) : R^(42*(85*k))/(R^i)^2 ≤ R^(42*(85*k)-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

theorem full (w : Environment k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R)
    (inj : Set.InjOn p ↑S) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (vol : ∀ i ∈ S, Volume (R^(42*(85*k))) (p i))
    (big : ∀ i ∈ S, R^(42*(85*k)) ≤ (R*((p i).u*(p i).v).natAbs)^2) :
    S.card ≤ R^(2016*k+35) := by
  have large := w.core.large
  have rp : 1 < R := by omega
  let f (i) := (band h (p i),loc R (p i))
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (R^3+1) ×ˢ range (21*(85*k)+1) ×ˢ range (21*(85*k)+1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band_bound (vol i hi) hr (big i hi))),
      logs rp (vol i hi)⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^(2016*k+29)) ?_).trans
  · rw [card_product,card_product,card_range,card_range]
    have hi : R^3+1 ≤ R^4 := by
      rw [pow_succ' R 3]
      have c := Nat.mul_le_mul_right (R^3) (show 2 ≤ R by omega)
      have d : 0 < R^3 := by positivity
      omega
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi
      (Nat.mul_le_mul w.core.index_bound w.core.index_bound))).trans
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
  have d := make_data w.core hn hr (fun q hq => eq q (sub hq)) (fun q hq => vol q (sub hq)) one
  exact Lift.rectangle w d (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (e q hq).2)

end PairBound.Lift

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

-- WideResolution.lean
/-! An arbitrary modulus N = b d for a shift h = b² d. Round the real resolution up so the product remains within a factor of two. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

structure Plan (R k G N A : ℕ) : Prop where
  gp : 0 < G
  np : 0 < N
  ap : 0 < A
  div : N ∣ G
  sqr : G ∣ N^2
  low : G*A ≤ R^(42*k)
  high : R^(42*k) ≤ G*A^2
  left : R^(24*k+6) ≤ A*N
  right : A*N ≤ 2*R^(24*k+6)

theorem choose (w : Setup k j R) (bp : 0 < b) (dp : 0 < d)
    (bs : b ≤ R^(18*k-7)) (ds : d ≤ R^(6*k)) :
    ∃ A, Plan R k (b^2*d) (b*d) A := by
  have kp := w.kp
  have rp := w.pos
  let H := R^(24*k+6)
  let a := H/(b*d)+1
  have left : H ≤ a*(b*d) := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul]
    exact (Nat.lt_div_mul_add (by positivity)).le
  have right : a*(b*d) ≤ 2*H := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul,two_mul]
    apply Nat.add_le_add (Nat.div_mul_le_self ..)
    apply (Nat.mul_le_mul bs ds).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,left,right⟩
  · positivity
  · positivity
  · exact Nat.succ_pos _
  · exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd_rfl
  · rw [mul_pow]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [show b^2*d*a = b*(a*(b*d)) by ring]
    apply (Nat.mul_le_mul bs right).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H
      (show 2 ≤ R^1 by simp;have := w.large;omega))).trans
    unfold H
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_left_iff dp).mp
    rw [show d*(b^2*d*a^2) = (a*(b*d))^2 by ring]
    apply le_trans _ (Nat.pow_le_pow_left left 2)
    apply (Nat.mul_le_mul_right _ ds).trans
    unfold H
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right rp (by omega)


end
end PairBound.Wide

-- WidePrice.lean
/-! Re-use the intermediate determinant bounds at this exact integral product. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem price (w : Setup k j R) (a : i ≤ 21*k) (c : m ≤ 21*k)
    (lo : 24*k ≤ i+m) (hi : i+m ≤ 30*k) (plan : Plan R k G N A) :
    Mixed.Costs R (R^(4200*k)) (R^i) (R^m) (R^(42*k)) A N G (A*N)
      (R^(i+m-24*k)) (R^(i+m-20*k+8)) (R^(i+m-15*k+7)) (R^(24*k+22)) := by
  have f := Mixed.costs w.large w.kp a c lo hi (Nat.zero_le (42*k))
  have rp := w.pos
  have large := w.large
  refine ⟨⟨f.dp,f.ep,plan.ap,plan.np,plan.gp,rfl,plan.div,plan.sqr,plan.low,plan.high,
    f.size.trans (Nat.mul_le_mul_right _ plan.left),f.td,f.te,f.cubic⟩,
    f.cap,f.cap3,f.cap4,f.sum3,?_,?_⟩
  · have e : A*N*R+N ≤ R^(24*k+8) := by
      have ne : N ≤ A*N*R := (Nat.le_mul_of_pos_left N plan.ap).trans
        (Nat.le_mul_of_pos_right _ rp)
      calc
        _ ≤ 2*(A*N*R) := by omega
        _ ≤ 2*(2*R^(24*k+6)*R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ plan.right)
        _ = 4*(R^(24*k+6)*R) := by ring
        _ ≤ R*(R^(24*k+6)*R) := Nat.mul_le_mul_right _ (by omega)
        _ = R^(24*k+8) := by rw [← pow_succ,← pow_succ']
    apply (Nat.mul_le_mul_left _ e).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  rcases f.mode with four|⟨six,dep,cost⟩
  · exact .inl (four.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plan.left 3)))
  exact .inr ⟨six.trans_le (Nat.pow_le_pow_left plan.left 7),dep,cost⟩

end
end PairBound.Wide

-- WideBox.lean
/-! On the large-divisor side the product squared is already bigger than the interval. Each pair of unit divisors determines at most one solution. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Binary
variable {ι : Type} {pts : ι → Point} {S : Finset ι} {z : ℤ}

theorem rectangle (w : Setup k j R) (plan : Plan R k G N A)
    (a : Data pts S (R^(42*k)) (bits k j) (R^(4200*k)) ((R^(42*k))^3) G)
    (un : ∀ i ∈ S, UnitPair G (pts i)) (u : i ≤ 21*k) (v : m ≤ 21*k)
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*k)) (pts q)) :
    S.card ≤ R^(24*k+23) := by
  have rp := w.pos
  have kp := w.kp
  by_cases lo : 24*k ≤ i+m
  · by_cases hi : i+m ≤ 30*k
    · have le : (G:ℤ).natAbs ≤ R*G := by
        rw [Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ rp
      apply (Mixed.middle (Mixed.budget w) a dvd_rfl le
        (fun i hi => (un i hi).sub plan.div) ar (price w u v lo hi plan)).trans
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

theorem count_points (w : Setup k j R) (plan : Plan R k G N A)
    (un : ∀ i ∈ S, UnitPair G (pts i))
    (inj : Set.InjOn (xy ∘ pts) ↑S) (eq : ∀ i ∈ S, eqn false (pts i) = (G:ℤ))
    (vol : ∀ i ∈ S, Volume (R^(42*k)) (pts i)) :
    S.card ≤ R^(24*k+25) := by
  have large := w.large
  have rp : 1 < R := by omega
  have size : (G:ℤ).natAbs ≤ R^(42*k) := by
    rw [Int.natAbs_natCast]
    exact (Nat.le_mul_of_pos_right G plan.ap).trans plan.low
  have ne : (G:ℤ) ≠ 0 := by exact_mod_cast plan.gp.ne'
  have dat := make_data w ne size eq vol inj
  let f (i) := loc R (pts i)
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (21*k+1) ×ˢ range (21*k+1) := logs rp (vol i hi)
  apply (card_le_mul_card_image_of_maps_to maps (R^(24*k+23)) ?_).trans
  · rw [card_product,card_range]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul w.index_bound w.index_bound)).trans
    rw [← sq,← pow_add]
  rintro ⟨i,m⟩ ha
  obtain ⟨hi,hm⟩ := mem_product.mp ha
  have sub : S.filter (fun q => f q = (i,m)) ⊆ S := filter_subset ..
  exact rectangle w plan (dat.sub sub) (fun i hi => un i (sub hi))
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (mem_filter.mp hq).2)

end
end PairBound.Wide

-- WideClean.lean
/-! Drop conditions supported on the prime divisors of the shift before bounding the large-product tail. Restore them later by counting decorations. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def Outside (h : ℕ) (P : Finset ℕ) := ∀ p ∈ P, ¬p ∣ h

lemma units (a : Primes P) (u : Outside h P) (t : U ⊆ P) : h.Coprime (rad U) :=
  Nat.Coprime.prod_right fun p hp => ((a p (t hp)).coprime_iff_not_dvd.mpr
    (u p (t hp))).symm

variable {e : Entry} {y : Point}

lemma unit_witness (a : Primes P) (u : Outside h P) (t : e ∈ events P X h T) :
    UnitPair h (witness h e) := by
  obtain ⟨v,z⟩ := member (get t).1
  exact ⟨(units a u v).isCoprime,(units a u z).isCoprime⟩

lemma witness_eqn (t : e ∈ events P X h T) :
    eqn false (witness h e) = (h:ℤ) := by
  change (witness h e).u^2*(witness h e).s - (witness h e).v^2*(witness h e).r = (h:ℤ)
  rw [(values t).1,(values t).2]
  push_cast
  ring

lemma zero_band (vol : Volume (T^2) y) (gt : T < (y.u*y.v).natAbs) :
    band 1 y = 0 := by
  rw [band,mass,show (1:ℤ).natAbs = 1 by decide,Nat.cast_one,one_mul,
    Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.div_eq_of_lt (vol.left.trans_lt (Nat.pow_lt_pow_left gt (by decide)))

theorem total_hits (w : Setup k j R) (plan : Plan R k h N A)
    (a : Primes P) (u : Outside h P) (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ tail P (R^(21*k)), (occurrences X h z).card ≤ R^(24*k+25) := by
  rw [← card_sigma]
  have vol {e : Entry} (t : e ∈ events P X h (R^(21*k))) := volume a t up
  have tag {e : Entry} (t : e ∈ events P X h (R^(21*k))) :
      band 1 (witness h e) = 0 := by
    apply zero_band (T:=R^(21*k))
    · rw [← pow_mul,show 21*k*2 = 42*k by omega]
      exact vol t
    simp only [witness, Int.natAbs_mul,Int.natAbs_natCast]
    exact (get t).2.1
  change (events P X h (R^(21*k))).card ≤ _
  refine count_points (pts:=witness h) w plan (fun _ t => unit_witness a u t) ?_
    (fun _ t => witness_eqn t) (fun _ t => vol t)
  intro x tx y ty eq
  apply witness_inj a tx ty
  exact tags (d:=1) (by simp) (by exact_mod_cast plan.gp.ne') (unit_witness a u tx)
    (vol tx) (vol ty) (witness_eqn tx) (witness_eqn ty) eq ((tag tx).trans (tag ty).symm)

end
end PairBound.Wide

-- WideDecoration.lean
/-! Every pair of prime sets is recovered from the two predicates outside the shift and two divisors of the shift. Removing conditions can only increase the occurrence count and density. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def away (h : ℕ) (P : Finset ℕ) := P.filter (fun p => ¬p ∣ h)
def onShift (h : ℕ) (P : Finset ℕ) := P.filter (fun p => p ∣ h)
def shorter (h : ℕ) (z : Index) : Index := (away h z.1, away h z.2)
def mark (h : ℕ) (z : Index) :=
  ((rad (onShift h z.1),rad (onShift h z.2)),shorter h z)

lemma away_sub : away h U ⊆ U := filter_subset ..
lemma away_out : Outside h (away h U) := fun _ hp => (mem_filter.mp hp).2
lemma away_pr (a : Primes P) : Primes (away h P) := a.sub away_sub
lemma away_mono (sub : U ⊆ P) : away h U ⊆ away h P := fun _ hp =>
  mem_filter.mpr ⟨sub (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
lemma shift_sub (sub : U ⊆ P) : onShift h U ⊆ P := (filter_subset ..).trans sub

lemma restore (a : Primes P) (l : U ⊆ P) (r : V ⊆ P)
    (stamp : rad (onShift h U) = rad (onShift h V)) (keep : away h U = away h V) : U = V := by
  have e := a.inj (mem_powerset.mpr (shift_sub l)) (mem_powerset.mpr (shift_sub r)) stamp
  ext p
  by_cases b : p ∣ h
  · simpa [onShift,b] using (Finset.ext_iff.mp e p)
  simpa [away,b] using (Finset.ext_iff.mp keep p)

lemma mark_inj (a : Primes P) (h : ℕ) : Set.InjOn (mark h) ↑(pairs P) := by
  intro z hz y hy eq
  obtain ⟨l,r⟩ := member hz
  obtain ⟨s,t⟩ := member hy
  have e := Prod.mk.inj eq
  exact Prod.ext (restore a l s (Prod.mk.inj e.1).1 (Prod.mk.inj e.2).1)
    (restore a r t (Prod.mk.inj e.1).2 (Prod.mk.inj e.2).2)

lemma mark_div (a : Primes U) (hp : 0 < h) : rad (onShift h U) ∈ h.divisors := by
  have incl : onShift h U ⊆ h.primeFactors := fun p h' =>
    Nat.mem_primeFactors.mpr ⟨a p (mem_filter.mp h').1,(mem_filter.mp h').2,hp.ne'⟩
  exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p) incl).trans
    (Nat.prod_primeFactors_dvd h),hp.ne'⟩

theorem stamps (a : Primes P) (hp : 0 < h) : (pairs P).image (mark h) ⊆
    (h.divisors ×ˢ h.divisors) ×ˢ pairs (away h P) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨u,v⟩ := member hw
  exact mem_product.mpr ⟨mem_product.mpr ⟨mark_div (a.sub u) hp,mark_div (a.sub v) hp⟩,
    mem_product.mpr ⟨mem_powerset.mpr (away_mono u),mem_powerset.mpr (away_mono v)⟩⟩

lemma projected_hits (X h : ℕ) (z : Index) :
    occurrences X h z ⊆ occurrences X h (shorter h z) := by
  intro i hi
  obtain ⟨m,e,f⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,(pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _
    (fun p => p) away_sub) 2).trans e,(pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _
    (fun p => p) away_sub) 2).trans f⟩

lemma projected_prob (a : Primes U) (b : Primes V) (h : ℕ) :
    prob h U V ≤ prob 1 (away h U) (away h V) := by
  by_cases ok : valid h U V
  · have vc : valid 1 (away h U) (away h V) := by
      intro p hp
      obtain ⟨u,v⟩ := mem_inter.mp hp
      exact (away_out p u (Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2)
        (ok p (mem_inter.mpr ⟨away_sub u,away_sub v⟩)))).elim
    rw [prob,prob,ite_eq_left ok,ite_eq_left vc]
    have sub : away h U ∪ away h V ⊆ U ∪ V := union_subset_union away_sub away_sub
    have le : rad (away h U ∪ away h V) ≤ rad (U ∪ V) :=
      Nat.le_of_dvd (a.union b).pos (prod_dvd_prod_of_subset _ _ (fun p => p) sub)
    have p := ((a.union b).sub sub).pos
    apply inv_anti₀ (pow_pos (Nat.cast_pos.mpr p) 2)
    exact_mod_cast Nat.pow_le_pow_left le 2
  rw [prob,ite_eq_right ok]
  exact prob_pos ..

end
end PairBound.Wide

-- WideBill.lean
/-! Charge up to τ(h)² for the removed prime conditions. Keep the unit bound for small reduced divisors. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def fee (X h T : ℕ) (z : Index) : ℝ :=
  if size z ≤ T then 1 else ((occurrences X h z).card : ℝ) + X*prob 1 z.1 z.2

lemma fee_nonneg (X h T : ℕ) (z : Index) : 0 ≤ fee X h T z := by
  unfold fee
  split
  · exact zero_le_one
  exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg X) (prob_pos ..))

theorem charge (a : Primes P) (X h T : ℕ) {z : Index} (hz : z ∈ pairs P) :
    |bias X h z| ≤ fee X h T (shorter h z) := by
  obtain ⟨u,v⟩ := member hz
  rw [abs_bias,fee]
  split
  · exact discrepancy (a.sub u) (a.sub v) X h
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ ((occurrences X h z).card:ℝ)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg X) (prob_pos ..))]
  exact add_le_add (Nat.cast_le.mpr (card_le_card (projected_hits X h z)))
    (mul_le_mul_of_nonneg_left (projected_prob (a.sub u) (a.sub v) h) (by positivity))

theorem bill (a : Primes P) (hp : 0 < h) (X T : ℕ) :
    |∑ z ∈ pairs P, bias X h z| ≤
      (h.divisors.card:ℝ)^2 * ∑ z ∈ pairs (away h P), fee X h T z := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum_of_injOn (g:=fun y => fee X h T y.2) (mark h) (mark_inj a h) (stamps a hp)
    (fun _ t => charge a X h T t) (fun _ _ _ => fee_nonneg ..)).trans
  rw [sum_product]
  simp only
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq]

end
end PairBound.Wide

-- WideFinite.lean
/-! Uniform double inclusion-exclusion, then the positive Euler limit. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem reduced (w : Setup k j R) (plan : Plan R k h N A)
    (a : Primes P) (u : Outside h P) (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ pairs P, fee X h (R^(21*k)) z ≤ C*(R:ℝ)^(24*k+25) := by
  have base : 1 ≤ (R:ℝ) := by exact_mod_cast w.pos
  have cap : tauCap (R^(21*k)) R :=
    fun n np e => w.tau n np (e.trans (Nat.pow_le_pow_right w.pos (by omega)))
  have low : ∑ z ∈ head P (R^(21*k)), fee X h (R^(21*k)) z ≤ (R:ℝ)^(21*k+1) := by
    apply le_trans (b:=∑ _ ∈ head P (R^(21*k)), (1:ℝ))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_left (mem_filter.mp t).2])
    rw [sum_const,nsmul_eq_mul,mul_one,pow_succ]
    exact_mod_cast head_count a cap
  have big : ∑ z ∈ tail P (R^(21*k)), fee X h (R^(21*k)) z ≤
      (R:ℝ)^(24*k+25) + (R:ℝ)^(24*k+1)*Correlation.total^2 := by
    apply le_trans (b:=∑ z ∈ tail P (R^(21*k)),
      (((occurrences X h z).card:ℝ) + (X:ℝ)*prob 1 z.1 z.2))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_right (mem_filter.mp t).2])
    rw [sum_add_distrib,← Nat.cast_sum]
    exact add_le_add (by exact_mod_cast total_hits w plan a u up)
      (tail_main w a (by decide : 0 < 1) w.pos ((Nat.add_le_add_left plan.gp X).trans up))
  rw [← sum_filter_add_sum_filter_not (pairs P) (fun z => size z ≤ R^(21*k))]
  apply (add_le_add low big).trans
  unfold C
  have l := pow_le_pow_right₀ base (show 21*k+1 ≤ 24*k+25 by omega)
  have v := pow_le_pow_right₀ base (show 24*k+1 ≤ 24*k+25 by omega)
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg Correlation.total)]

theorem finite (w : Setup k j R) (plan : Plan R k h N A)
    (a : Primes P) (c : Covers P (X+h)) (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*product h P| ≤ C*(R:ℝ)^(24*k+27) := by
  rw [expand_count a c,expand_product,mul_sum,← sum_sub_distrib]
  apply (bill a plan.gp X (R^(21*k))).trans
  have le : h.divisors.card ≤ R :=
    w.tau h plan.gp.ne' (((Nat.le_add_left ..).trans up).trans
      (Nat.pow_le_pow_right w.pos (by omega)))
  have v : (h.divisors.card:ℝ)^2 ≤ (R:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
  apply (mul_le_mul v (reduced w plan (away_pr a) away_out up)
    (sum_nonneg (fun _ _ => fee_nonneg ..)) (by positivity)).trans
  rw [show 24*k+27 = 24*k+25+2 by omega,pow_add]
  exact le_of_eq (by ring)

open Filter Topology

theorem limit (w : Setup k j R) (plan : Plan R k h N A) (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*density h| ≤ C*(R:ℝ)^(24*k+27) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(count X h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X:ℝ))).mul (converges h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite w plan (primes_ok T) (covers t) up

end
end PairBound.Wide

-- WideRange.lean
/-! Absorb fixed constants in the range of the square part and cofactor of the shift. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem feasible (w : Setup k j R) (scale : X ≤ R^(42*k-21)) (mr : M ≤ R)
    (bp : 0 < b) (dp : 0 < d) (bs : b^7 ≤ M^7*X^3) (ds : d^7 ≤ M^7*X) {Y : ℕ} (cut : Y ≤ X) :
    ∃ A, Plan R k (b^2*d) (b*d) A ∧ Y+b^2*d ≤ R^(42*k) := by
  have kp := w.kp
  have rp := w.pos
  have sm := Nat.pow_le_pow_left mr 7
  have u : b ≤ R^(18*k-7) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    apply (bs.trans (Nat.mul_le_mul sm (Nat.pow_le_pow_left scale 3))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have v : d ≤ R^(6*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    apply (ds.trans (Nat.mul_le_mul sm scale)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  obtain ⟨A,plan⟩ := choose w bp dp u v
  refine ⟨A,plan,?_⟩
  have small : b^2*d ≤ R^(42*k-1) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left u 2) v).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have xsmall := scale.trans (Nat.pow_le_pow_right rp (show 42*k-21 ≤ 42*k-1 by omega))
  calc
    _ ≤ 2*R^(42*k-1) := by omega
    _ ≤ R*R^(42*k-1) := Nat.mul_le_mul_right _ (le_trans (by decide) w.large)
    _ = _ := by rw [← pow_succ',show 42*k-1+1 = 42*k by omega]

theorem range_bound (w : Setup k j R) (scale : X ≤ R^(42*k-21)) (mr : M ≤ R)
    (bp : 0 < b) (dp : 0 < d) (bs : b^7 ≤ M^7*X^3) (ds : d^7 ≤ M^7*X) {Y : ℕ} (cut : Y ≤ X) :
    |(count Y (b^2*d):ℝ) - Y*density (b^2*d)| ≤ C*(R:ℝ)^(24*k+27) := by
  obtain ⟨A,plan,up⟩ := feasible w scale mr bp dp bs ds cut
  exact limit w plan up

lemma parameter {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((24*k+27:ℕ):ℝ) ≤ ((42*k-21:ℕ):ℝ)*(4/7+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < (k:ℝ)-1)
  refine ⟨k,kp.le,?_⟩
  rw [Nat.cast_sub (by omega : 21 ≤ 42*k)]
  push_cast
  linarith

end
end PairBound.Wide

-- WideRate.lean
/-! The square part and the cofactor may both exceed the stated scales by a small power depending on the error allowance. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Filter Real

theorem grid {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∃ k j R : ℕ, Setup k j R ∧ X ≤ R^(42*k-21) ∧ (∀ M : ℕ, M^m ≤ X → M ≤ R) ∧
      C*(R:ℝ)^(24*k+27) ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨k,kp,rate⟩ := parameter he
  let L := 42*k-21
  have lp : 0 < L := by unfold L;omega
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (prepare kp)
  have cp := Cpos
  refine ⟨L,lp,C*2^(24*k+27),by positivity,?_⟩
  let B := (2:ℕ)^L
  have bp : 1 < B := Nat.one_lt_pow lp.ne' (by decide)
  have t (m : ℕ) : B^m = (2^m)^L := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X xj
  have xp : 0 < X := (pow_pos (by omega : 0 < B) _).trans_le xj
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+1 := by
    by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B) (by omega : j+1 ≤ J)).trans xj)
  have scale := top.le.trans_eq (t (j+1))
  have lb : ((2:ℝ)^j)^L ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(24*k+27) ≤ (X:ℝ)^(4/7+ε) := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb (by positivity : 0 ≤ 4/7+ε))
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  refine ⟨k,j+1,2^(j+1),hJ _ jj,scale,fun _ mr =>
    (Nat.pow_le_pow_iff_left lp.ne').mp (mr.trans scale),?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) j,mul_comm ((2:ℝ)^j),mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem scaled {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ M b d : ℕ, M^m ≤ X → 0 < b → 0 < d → b^7 ≤ M^7*X^3 → d^7 ≤ M^7*X → ∀ Y : ℕ, Y ≤ X →
      |(count Y (b^2*d):ℝ)-Y*density (b^2*d)| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨m,mp,D,dp,good⟩ := grid he
  refine ⟨m,mp,D,dp,?_⟩
  filter_upwards [good] with X g
  intro M b d mr p q u v Y cut
  obtain ⟨k,j,R,w,scale,small,cost⟩ := g
  exact (range_bound w scale (small M mr) p q u v cut).trans cost

theorem uniform (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^7 ≤ M^7*X^3 → d^7 ≤ M^7*X → ∀ Y : ℕ, Y ≤ X →
      |(count Y (b^2*d):ℝ)-Y*density (b^2*d)| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨m,_,D,dp,good⟩ := scaled he
  refine ⟨D,dp,?_⟩
  filter_upwards [good,eventually_ge_atTop (M^m)] with X g l
  exact fun b d => g M b d l

end
end PairBound.Wide

-- WideSmooth.lean
/-! Splitting m times a short factor for m supported on a fixed finite set of primes. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def smooth (M m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ M
def slack (M : ℕ) := max (M^2) (rad (primes M))

theorem select (mp : 0 < m) (xp : 0 < X) (sm : smooth M m) :
    ∃ b r : ℕ, 0 < b ∧ 0 < r ∧ m = b^2*r ∧ b^7 ≤ X^3 ∧
      (r ≤ rad (primes M) ∨ X^3 ≤ (b*M)^7) := by
  let S := m.divisors.filter fun a => a^2 ∣ m ∧ a^7 ≤ X^3
  have mem : (1:ℕ) ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,mp.ne'⟩,by
    simp only [one_pow,one_dvd,true_and];exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  let b := S.max' ⟨1,mem⟩
  have bp : 0 < b := S.le_max' _ mem
  obtain ⟨-,⟨r,eq⟩,bs⟩ := mem_filter.mp (show b ∈ S from S.max'_mem _)
  have rp : 0 < r := Nat.pos_of_ne_zero (fun z => by rw [eq,z,mul_zero] at mp;omega)
  have sub : r ∣ m := ⟨b^2,eq.trans (mul_comm ..)⟩
  refine ⟨b,r,bp,rp,eq,bs,?_⟩
  by_cases sqf : Squarefree r
  · left
    have incl : r.primeFactors ⊆ primes M := by
      intro p hp
      obtain ⟨pp,dv,-⟩ := Nat.mem_primeFactors.mp hp
      exact covers le_rfl p pp (sm p pp (dv.trans sub))
    have dv := prod_dvd_prod_of_subset _ _ (fun p => p) incl
    rw [Nat.prod_primeFactors_of_squarefree sqf] at dv
    exact Nat.le_of_dvd (primes_ok M).pos dv
  right
  rw [Nat.squarefree_iff_prime_squarefree] at sqf
  push Not at sqf
  obtain ⟨p,pp,div⟩ := sqf
  have dv : (b*p)^2 ∣ m := by
    rw [eq,mul_pow,sq p]
    exact Nat.mul_dvd_mul dvd_rfl div
  have gt : X^3 < (b*p)^7 := by
    by_contra! le
    have mx : b*p ≤ b := S.le_max' _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv,mp.ne'⟩,dv,le⟩)
    have le := Nat.mul_le_mul_left b pp.two_le
    omega
  exact gt.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left b
    (sm p pp (((dvd_mul_right p p).trans div).trans sub))) _)

end
end PairBound.Wide

-- WideFactor.lean
/-! The smooth multiplier can occupy the entire range up to X. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem factor (mp : 0 < m) (np : 0 < n) (size : m*n ≤ X) (u : n^7 ≤ X)
    (sm : smooth M m) : ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ m*n = b^2*d ∧
    b^7 ≤ (slack M)^7*X^3 ∧ d^7 ≤ (slack M)^7*X := by
  have xp := (Nat.mul_pos mp np).trans_le size
  obtain ⟨b,r,bp,rp,e,bs,left⟩ := select mp xp sm
  have eq : m*n = b^2*(r*n) := by rw [e,mul_assoc]
  have lp := (primes_ok M).pos.trans_le (le_max_right (M^2) _)
  refine ⟨b,r*n,bp,Nat.mul_pos rp np,eq,bs.trans (Nat.le_mul_of_pos_left _
    (pow_pos lp 7)),?_⟩
  rcases left with a|a
  · rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (a.trans (le_max_right _ _)) 7) u
  apply (Nat.mul_le_mul_left_iff (show 0 < (b^2)^7 from by positivity)).mp
  calc
    _ = (m*n)^7 := by rw [eq,← mul_pow]
    _ ≤ X^7 := Nat.pow_le_pow_left size _
    _ = (X^3)^2*X := by ring
    _ ≤ ((b*M)^7)^2*X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 2)
    _ = (b^2)^7*((M^2)^7*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (le_max_left _ _) _))

open Filter

theorem smooth_shift (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m n : ℕ, 0 < m → 0 < n → m*n ≤ X → n^7 ≤ X → smooth M m → ∀ Y : ℕ, Y ≤ X →
      |(count Y (m*n):ℝ)-Y*density (m*n)| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨D,dp,good⟩ := uniform (slack M) he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro m n mp np size u sm
  obtain ⟨b,d,bp,dp,eq,bs,ds⟩ := factor mp np size u sm
  rw [eq]
  exact g b d bp dp bs ds

end
end PairBound.Wide

-- WidePowers.lean
/-! For two powers of any fixed base the relevant condition is on their ratio. The longer shift can reach X. -/
namespace PairBound.Wide
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem geom {g : ℕ} (gp : 1 < g) (ij : i < j) (lim : g^j ≤ X)
    (ratio : (g^(j-i)-1)^7 ≤ X) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ g^j-g^i = m*n ∧ m*n ≤ X ∧ n^7 ≤ X ∧ smooth g m := by
  have pos : 0 < g := by omega
  have e : g^j - g^i = g^i*(g^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  refine ⟨g^i, g^(j-i)-1,pow_pos pos _,Nat.sub_pos_of_lt
    (Nat.one_lt_pow (by omega) gp),e,?_,ratio,?_⟩
  · omega
  intro p pp d
  exact Nat.le_of_dvd pos (pp.dvd_of_dvd_pow d)

open Filter

theorem nearby {g : ℕ} (gp : 1 < g) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ i j : ℕ, i < j → g^j ≤ X → (g^(j-i)-1)^7 ≤ X → ∀ Y : ℕ, Y ≤ X →
      |(count Y (g^j-g^i):ℝ)-Y*density (g^j-g^i)| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨D,dp,good⟩ := smooth_shift g he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X ok
  intro i j ij lim ratio
  obtain ⟨m,n,mp,np,e,size,u,s⟩ := geom gp ij lim ratio
  rw [e]
  exact ok m n mp np size u s

end
end PairBound.Wide

-- WideStatement.lean
/-! Uniform estimates with a common ambient scale X and endpoints Y ≤ X. -/
namespace SquarefreePairs
open Finset Filter PairBound
open scoped Classical Topology
noncomputable section

theorem wide :
    ∃ c : ℕ → ℝ, (∀ h : ℕ, 1/8 ≤ c h ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c h))) ∧
    ∀ (ε : ℝ), 0 < ε →
    (∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ b d : ℕ, 0 < b → 0 < d →
      b^7 ≤ M^7*X^3 → d^7 ≤ M^7*X → ∀ Y : ℕ, Y ≤ X →
      |(((Icc 1 Y).filter fun n => Squarefree n ∧ Squarefree (n+b^2*d)).card:ℝ)
        - Y*c (b^2*d)| ≤ D*(X:ℝ)^(4/7+ε)) ∧
    (∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ m d : ℕ, 0 < m → 0 < d →
      m*d ≤ X → d^7 ≤ X → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ M) → ∀ Y : ℕ, Y ≤ X →
      |(((Icc 1 Y).filter fun n => Squarefree n ∧ Squarefree (n+m*d)).card:ℝ)
        - Y*c (m*d)| ≤ D*(X:ℝ)^(4/7+ε)) ∧
    (∀ g : ℕ, 1 < g → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ i j : ℕ, i < j →
      g^j ≤ X → (g^(j-i)-1)^7 ≤ X → ∀ Y : ℕ, Y ≤ X →
      |(((Icc 1 Y).filter fun n => Squarefree n ∧ Squarefree (n+(g^j-g^i))).card:ℝ)
        - Y*c (g^j-g^i)| ≤ D*(X:ℝ)^(4/7+ε)) := by
  refine ⟨Correlation.density,fun h =>
    ⟨Correlation.density_lower h,Correlation.converges h⟩,?_⟩
  intro ε ep
  simp_rw [← interval]
  exact ⟨fun M => Wide.uniform M ep,fun M => Wide.smooth_shift M ep,fun _ gp => Wide.nearby gp ep⟩

end
end SquarefreePairs

-- SliceGcd.lean
/-! Intersecting the square-divisor tests with an arbitrary progression. No coprimality between the shift and the modulus is required. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def sectionMod (W p : ℕ) := W.gcd (p^2)
def align (W a : ℕ) (U : Finset ℕ) : Prop := ∀ p ∈ U, sectionMod W p ∣ a
def allowed (W a h : ℕ) (U V : Finset ℕ) : Prop :=
  valid h U V ∧ align W (h+a) U ∧ align W a V
def loc (W : ℕ) (U : Finset ℕ) : ℝ := (W.gcd (rad U ^ 2) : ℝ) / (rad U:ℝ)^2
def chance (W a h : ℕ) (U V : Finset ℕ) : ℝ :=
  if allowed W a h U V then loc W (U ∪ V) else 0
def rows (X W a h : ℕ) (z : Index) :=
  (occurrences X h z).filter fun i => 1+i ≡ a [MOD W]

lemma pairwise (a : Primes U) (pr : p.Prime) (hp : p ∉ U) : p.Coprime (rad U) :=
  pr.coprime_iff_not_dvd.mpr (mt (a.mem pr).mp hp)

lemma modGcd (s : Primes U) (W x y : ℕ) :
    x ≡ y [MOD W.gcd (rad U ^ 2)] ↔ ∀ p ∈ U, x ≡ y [MOD sectionMod W p] := by
  induction U using Finset.induction_on with
  | empty => simp [rad,Nat.modEq_one]
  | @insert p U hp ih =>
    have a := s.sub (subset_insert p U)
    have u := (pairwise a (s p (mem_insert_self ..)) hp).pow 2 2
    have co := (u.coprime_dvd_left (Nat.gcd_dvd_right W _)).coprime_dvd_right
      (Nat.gcd_dvd_right W _)
    rw [show rad (insert p U) = p*rad U by exact prod_insert hp,mul_pow,
      u.gcd_mul W,← Nat.modEq_and_modEq_iff_modEq_mul co,ih a,forall_mem_insert]
    rfl

lemma both :
    x ≡ y [MOD W.lcm L] ↔ x ≡ y [MOD W] ∧ x ≡ y [MOD L] := by
  rcases le_total x y with e|e
  · simp only [Nat.modEq_iff_dvd' e]
    exact ⟨fun h => ⟨(Nat.dvd_lcm_left ..).trans h,(Nat.dvd_lcm_right ..).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  rw [Nat.ModEq.comm, Nat.ModEq.comm (n:=W), Nat.ModEq.comm (n:=L)]
  simp only [Nat.modEq_iff_dvd' e]
  exact ⟨fun t => ⟨(Nat.dvd_lcm_left ..).trans t,(Nat.dvd_lcm_right ..).trans t⟩,
    fun t => Nat.lcm_dvd t.1 t.2⟩

lemma mul_loc (s : Primes U) (pr : p.Prime) (hp : p ∉ U) (W : ℕ) :
    loc W (insert p U) = (sectionMod W p / (p:ℝ)^2)*loc W U := by
  have u := (pairwise s pr hp).pow 2 2
  unfold loc sectionMod
  rw [show rad (insert p U) = p*rad U by exact prod_insert hp,mul_pow,
    u.gcd_mul W, Nat.cast_mul, Nat.cast_mul, mul_pow,mul_div_mul_comm]

end
end PairBound.Slice

-- SliceClass.lean
/-! When the local restrictions agree the combined event is one residue class modulo the least common multiple. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

lemma admitted (s : Primes U) (t : Primes V) (w : i ∈ rows X W a h (U,V)) :
    allowed W a h U V := by
  obtain ⟨z,r⟩ := mem_filter.mp w
  have e := r.add_left h
  rw [← add_assoc] at e
  obtain ⟨l,u⟩ := (matches_iff s t i h).mp (mem_filter.mp z).2
  refine ⟨compatible s t z,?_,?_⟩
  · intro p hp
    exact Nat.modEq_zero_iff_dvd.mp ((e.symm.of_dvd (Nat.gcd_dvd_left ..)).trans
      ((l p hp).of_dvd (Nat.gcd_dvd_right ..)))
  intro p hp
  have v : h+a ≡ h [MOD sectionMod W p] := (e.symm.of_dvd (Nat.gcd_dvd_left ..)).trans
    ((u p hp).of_dvd (Nat.gcd_dvd_right ..))
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left] at v
  exact v

theorem one_class (s : Primes U) (t : Primes V) (ok : allowed W a h U V) :
    ∃ z, ∀ X, rows X W a h (U,V) = WeightedGap.ap (h+1) X (W.lcm (rad (U ∪ V)^2)) z := by
  have u := s.union t
  let f (p : ℕ) := if p ∈ U then 0 else h
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset f (fun p => p^2) (U ∪ V)
    (fun p hp => pow_ne_zero _ (u p hp).ne_zero)
    (fun p hp q hq e => ((Nat.coprime_primes (u p hp) (u q hq)).mpr e).pow 2 2)
  have l (p) (hp : p ∈ U) : z ≡ 0 [MOD p^2] := by
    simpa only [f,ite_eq_left hp] using hz p (mem_union_left V hp)
  have r (p) (hp : p ∈ V) : z ≡ h [MOD p^2] := by
    by_cases pa : p ∈ U
    · exact (l p pa).trans (Nat.modEq_zero_iff_dvd.mpr (ok.1 p (mem_inter.mpr ⟨pa,hp⟩))).symm
    simpa only [f,ite_eq_right pa] using hz p (mem_union_right U hp)
  have co : h+a ≡ z [MOD W.gcd (rad (U ∪ V)^2)] := by
    apply (modGcd u ..).mpr
    intro p hp
    rcases mem_union.mp hp with v|v
    · exact (Nat.modEq_zero_iff_dvd.mpr (ok.2.1 p v)).trans
        ((l p v).symm.of_dvd (Nat.gcd_dvd_right ..))
    have d := (Nat.modEq_zero_iff_dvd.mpr (ok.2.2 p v)).add_left h
    rw [add_zero] at d
    exact d.trans ((r p v).symm.of_dvd (Nat.gcd_dvd_right ..))
  obtain ⟨y,yw,yz⟩ := Nat.chineseRemainder' co
  refine ⟨y,fun X => ?_⟩
  ext i
  have loc : h+1+i ≡ y [MOD W] ↔ 1+i ≡ a [MOD W] := by
    rw [add_assoc]
    exact ⟨fun e => Nat.ModEq.add_left_cancel' h (e.trans yw),fun e => (e.add_left h).trans yw.symm⟩
  have eq : h+1+i ≡ y [MOD rad (U ∪ V)^2] ↔ h+1+i ≡ z [MOD rad (U ∪ V)^2] :=
    ⟨fun e => e.trans yz, fun e => e.trans yz.symm⟩
  simp only [rows,occurrences,hits,WeightedGap.ap,mem_filter,both,loc,eq,matches_iff s t]
  rw [u.cong]
  constructor
  · rintro ⟨⟨hi,w,v⟩,m⟩
    exact ⟨hi,m,fun p hp => (mem_union.mp hp).elim (fun d => (w p d).trans (l p d).symm)
      (fun d => (v p d).trans (r p d).symm)⟩
  rintro ⟨hi,m,g⟩
  exact ⟨⟨hi,fun p hp => (g p (mem_union_left V hp)).trans (l p hp),
    fun p hp => (g p (mem_union_right U hp)).trans (r p hp)⟩,m⟩

end
end PairBound.Slice

-- SliceDiscrepancy.lean
/-! The exact local probability on the progression times its density is at most the unrestricted probability. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

lemma ratio (s : Primes U) (wp : 0 < W) (X : ℕ) :
    X/(W:ℝ) * loc W U = X/(W.lcm (rad U^2):ℝ) := by
  have rp := s.pos
  have lp := Nat.lcm_pos wp (pow_pos rp 2)
  have rel : (W.gcd (rad U ^ 2) : ℝ) * W.lcm (rad U^2) = W*(rad U:ℝ)^2 := by
    exact_mod_cast Nat.gcd_mul_lcm W (rad U^2)
  unfold loc
  field_simp
  linear_combination (X:ℝ)*rel

theorem discrepancy (s : Primes U) (t : Primes V) (wp : 0 < W) (X a h : ℕ) :
    |((rows X W a h (U,V)).card:ℝ) - X/(W:ℝ)*chance W a h U V| ≤ 1 := by
  unfold chance
  by_cases ok : allowed W a h U V
  · obtain ⟨z,w⟩ := one_class s t ok
    have e := WeightedGap.apBounds (h+1) X (W.lcm (rad (U ∪ V)^2)) z
      (Nat.lcm_pos wp (pow_pos (s.union t).pos 2))
    rw [w,ite_eq_left ok,ratio (s.union t) wp,abs_le]
    constructor <;> linarith
  have e : rows X W a h (U,V) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hi => ok (admitted s t hi)
  simp [e,ok]

lemma chance_pos (W a h : ℕ) (U V : Finset ℕ) : 0 ≤ chance W a h U V := by
  unfold chance loc
  split <;> positivity

theorem chance_le (s : Primes U) (t : Primes V) (wp : 0 < W) (X a h : ℕ) :
    X/(W:ℝ)*chance W a h U V ≤ X*prob h U V := by
  by_cases ok : allowed W a h U V
  · have p := pow_pos (s.union t).pos 2
    rw [chance,ite_eq_left ok,ratio (s.union t) wp,prob,ite_eq_left ok.1,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast p)
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos wp p) (Nat.dvd_lcm_right _ _)
  rw [chance,ite_eq_right ok,mul_zero]
  exact mul_nonneg (by positivity) (prob_pos ..)

end
end PairBound.Slice

-- SliceEuler.lean
/-! A compatible prime may forbid zero, one or two classes in a progression. Inclusion-exclusion counts a repeated forbidden class once. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def frequency (W a h p : ℕ) : ℝ :=
  (if sectionMod W p ∣ a then 1 else 0) +
  (if sectionMod W p ∣ h+a then 1 else 0) -
  (if sectionMod W p ∣ a ∧ sectionMod W p ∣ h+a ∧ p^2 ∣ h then 1 else 0)
def entry (W a h p : ℕ) := 1 - frequency W a h p * (sectionMod W p / (p:ℝ)^2)
def mass (W a h : ℕ) (U V : Finset ℕ) := sign U*sign V*chance W a h U V
def model (W a h : ℕ) (P : Finset ℕ) := ∏ p ∈ P, entry W a h p

lemma four (s : Primes U) (t : Primes V) (pr : p.Prime) (l : p ∉ U) (r : p ∉ V)
    (W a h : ℕ) :
    mass W a h U V + mass W a h U (insert p V) +
      (mass W a h (insert p U) V + mass W a h (insert p U) (insert p V)) =
      entry W a h p * mass W a h U V := by
  have e1 : allowed W a h (insert p U) V ↔
      sectionMod W p ∣ h+a ∧ allowed W a h U V := by
    have eq : insert p U ∩ V = U ∩ V := by grind
    simp only [allowed,align,Correlation.valid,eq,forall_mem_insert]
    tauto
  have e2 : allowed W a h U (insert p V) ↔
      sectionMod W p ∣ a ∧ allowed W a h U V := by
    have eq : U ∩ insert p V = U ∩ V := by grind
    simp only [allowed,align,Correlation.valid,eq,forall_mem_insert]
    tauto
  have e3 : allowed W a h (insert p U) (insert p V) ↔
      (sectionMod W p ∣ a ∧ sectionMod W p ∣ h+a ∧ p^2 ∣ h) ∧ allowed W a h U V := by
    have eq : insert p U ∩ insert p V = insert p (U ∩ V) := by grind
    simp only [allowed,align,Correlation.valid,eq,forall_mem_insert]
    tauto
  have u1 : insert p U ∪ V = insert p (U ∪ V) := by grind
  have u2 : U ∪ insert p V = insert p (U ∪ V) := by grind
  have u3 : insert p U ∪ insert p V = insert p (U ∪ V) := by grind
  have c : p ∉ U ∪ V := by simp [l,r]
  have g (A) (e : p ∉ A) : sign (insert p A) = -sign A := by
    simp [sign,card_insert_of_notMem e,pow_succ]
  simp only [mass,chance,entry,frequency,e1,e2,e3,u1,u2,u3,mul_loc (s.union t) pr c,
    g U l,g V r]
  by_cases ok : allowed W a h U V
  · by_cases x : sectionMod W p ∣ a <;> by_cases y : sectionMod W p ∣ h+a <;>
      by_cases z : p^2 ∣ h <;> simp [ok,x,y,z] <;> ring
  simp [ok]

lemma expand_model (s : Primes P) (W a h : ℕ) :
    model W a h P = ∑ z ∈ pairs P, mass W a h z.1 z.2 := by
  simp only [model,pairs,sum_product]
  induction P using Finset.induction_on with
  | empty => simp [mass,sign,chance,loc,allowed,Correlation.valid,align,rad]
  | @insert p P hp ih =>
    have t := s.sub (subset_insert p P)
    rw [prod_insert hp,ih t]
    simp only [sum_powerset_insert hp,mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro U hu
    have l : p ∉ U := fun e => hp (mem_powerset.mp hu e)
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro V hv
    exact (four (t.sub (mem_powerset.mp hu)) (t.sub (mem_powerset.mp hv))
      (s p (mem_insert_self ..)) l (fun e => hp (mem_powerset.mp hv e)) W a h).symm

end
end PairBound.Slice

-- SliceExpansion.lean
/-! Translate the original squarefree predicate on a progression into the finite double sieve. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def amount (X W a h : ℕ) :=
  (((range X).filter fun i => 1+i ≡ a [MOD W]).filter
    fun i => Squarefree (1+i) ∧ Squarefree (h+1+i)).card

def amountTerm (X W a h : ℕ) (z : Index) := sign z.1*sign z.2*((rows X W a h z).card:ℝ)

theorem expand (s : Primes P) (c : Covers P (X+h)) (W a : ℕ) :
    (amount X W a h:ℝ) = ∑ z ∈ pairs P, amountTerm X W a h z := by
  let g (i : ℕ) (z : Index) := test (h+1+i) z.1 * test (1+i) z.2
  let I := (range X).filter fun i => 1+i ≡ a [MOD W]
  have e : (amount X W a h:ℝ) = ∑ i ∈ I, ∑ z ∈ pairs P, g i z := by
    unfold amount
    rw [← sum_boole]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    simp only [g,pairs,sum_product,← mul_sum,← sum_mul,
      test_squarefree s c (n:=h+1+i) (by omega) (by omega),
      test_squarefree s c (n:=1+i) (by omega) (by omega)]
    by_cases w : Squarefree (1+i) <;> by_cases r : Squarefree (h+1+i) <;> simp [w,r]
  rw [e,sum_comm]
  apply sum_congr rfl
  rintro ⟨U,V⟩ _
  calc
    _ = ∑ i ∈ I, if (rad U)^2 ∣ h+1+i ∧ (rad V)^2 ∣ 1+i then sign U*sign V else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases w : (rad U)^2 ∣ h+1+i <;> by_cases r : (rad V)^2 ∣ 1+i <;> simp [g,test,w,r]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      unfold amountTerm rows occurrences hits I
      rw [filter_comm]

end
end PairBound.Slice

-- SliceLimit.lean
/-! Convergence includes the case of a zero local factor. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Filter
open scoped Topology

def constant (W a h : ℕ) : ℝ := ⨅ T : ℕ, model W a h (primes T)

lemma freq_max (W a h p : ℕ) : 0 ≤ frequency W a h p ∧ frequency W a h p ≤ 2 := by
  unfold frequency
  by_cases x : sectionMod W p ∣ a <;> by_cases y : sectionMod W p ∣ h+a <;>
    by_cases z : p^2 ∣ h <;> norm_num [x,y,z]

lemma freq_full (w : sectionMod W p = p^2) (a h : ℕ) : frequency W a h p ≤ 1 := by
  unfold frequency
  rw [w]
  by_cases x : p^2 ∣ a
  · by_cases y : p^2 ∣ h+a
    · have z := (Nat.dvd_add_iff_left x).mpr y
      norm_num [x,y,z]
    norm_num [x,y]
  by_cases y : p^2 ∣ h+a <;> norm_num [x,y]

lemma bounds (pr : p.Prime) (W a h : ℕ) : 0 ≤ entry W a h p ∧ entry W a h p ≤ 1 := by
  have pos := pow_pos pr.pos 2
  have f := freq_max W a h p
  unfold entry
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (mul_nonneg f.1 (by positivity))⟩
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<(p:ℝ)^2),one_mul]
  by_cases full : sectionMod W p = p^2
  · apply (mul_le_mul_of_nonneg_right (freq_full full a h)
      (Nat.cast_nonneg (α:=ℝ) (sectionMod W p))).trans
    rw [one_mul,full,Nat.cast_pow]
  obtain ⟨k,e⟩ : sectionMod W p ∣ p^2 := Nat.gcd_dvd_right ..
  have b : 2 ≤ k := by
    by_contra! ne
    rcases (show k = 0 ∨ k = 1 by omega) with z|z
    · rw [z,mul_zero] at e;omega
    rw [z,mul_one] at e;exact full e.symm
  apply (mul_le_mul_of_nonneg_right f.2 (Nat.cast_nonneg _)).trans
  have rel : 2*sectionMod W p ≤ p^2 := (Nat.mul_le_mul_right _ b).trans_eq
    ((mul_comm ..).trans e.symm)
  exact_mod_cast rel

theorem tendsto (W a h : ℕ) :
    Tendsto (fun T => model W a h (primes T)) atTop (𝓝 (constant W a h)) := by
  apply tendsto_atTop_ciInf _ ⟨0,by
    rintro _ ⟨T,rfl⟩
    exact prod_nonneg fun p hp => (bounds (primes_ok T p hp) W a h).1⟩
  intro U V le
  have sub : primes U ⊆ primes V := fun p hp =>
    covers le p (primes_ok U p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
  apply prod_le_prod_of_subset_of_le_one₀ sub
  · exact fun p hp => (bounds (primes_ok V p hp) W a h).1
  exact fun p hp _ => (bounds (primes_ok V p hp) W a h).2

end
end PairBound.Slice

-- SliceBound.lean
/-! Both the short and long terms are bounded by the same charges as in the original unrestricted sum. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

def residual (X W a h : ℕ) (z : Index) :=
  amountTerm X W a h z - X/(W:ℝ) * mass W a h z.1 z.2

theorem charge (s : Primes P) (wp : 0 < W) (X a h T : ℕ) {z : Index} (hz : z ∈ pairs P) :
    |residual X W a h z| ≤ fee X h T (shorter h z) := by
  obtain ⟨u,v⟩ := member hz
  have eq : residual X W a h z =
      sign z.1*sign z.2*(((rows X W a h z).card:ℝ) - X/(W:ℝ)*chance W a h z.1 z.2) := by
    unfold residual amountTerm mass;ring
  rw [eq,abs_mul,abs_mul,abs_sign,abs_sign,one_mul,one_mul,fee]
  split
  · exact discrepancy (s.sub u) (s.sub v) wp X a h
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ ((rows X W a h z).card:ℝ)),
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ X/(W:ℝ)) (chance_pos ..))]
  exact add_le_add (Nat.cast_le.mpr (card_le_card ((filter_subset ..).trans (projected_hits X h z))))
    ((chance_le (s.sub u) (s.sub v) wp X a h).trans
      (mul_le_mul_of_nonneg_left (projected_prob (s.sub u) (s.sub v) h) (by positivity)))

lemma fee_total {f : Index → ℝ} (s : Primes P) (hp : 0 < h) (X T : ℕ)
    (u : ∀ z ∈ pairs P, |f z| ≤ fee X h T (shorter h z)) :
    |∑ z ∈ pairs P, f z| ≤
      (h.divisors.card:ℝ)^2 * ∑ z ∈ pairs (away h P), fee X h T z := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum_of_injOn (g:=fun y => fee X h T y.2) (mark h) (mark_inj s h) (stamps s hp)
    u (fun _ _ _ => fee_nonneg ..)).trans
  rw [sum_product]
  simp only
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq]

theorem finite (w : Setup k j R) (plan : Plan R k h N A)
    (s : Primes P) (c : Covers P (X+h)) (up : X+h ≤ R^(42*k)) (wp : 0 < W) (a : ℕ) :
    |(amount X W a h:ℝ) - X/(W:ℝ)*model W a h P| ≤ C*(R:ℝ)^(24*k+27) := by
  rw [expand s c,expand_model s,mul_sum,← sum_sub_distrib]
  apply (fee_total (f:=residual X W a h) s plan.gp X (R^(21*k))
    (fun _ hz => charge s wp X a h _ hz)).trans
  have le : h.divisors.card ≤ R :=
    w.tau h plan.gp.ne' (((Nat.le_add_left ..).trans up).trans
      (Nat.pow_le_pow_right w.pos (by omega)))
  have v : (h.divisors.card:ℝ)^2 ≤ (R:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
  apply (mul_le_mul v (Wide.reduced w plan (away_pr s) away_out up)
    (sum_nonneg (fun _ _ => fee_nonneg ..)) (by positivity)).trans
  rw [show 24*k+27 = 24*k+25+2 by omega,pow_add]
  exact le_of_eq (by ring)

open Filter

theorem limit (w : Setup k j R) (plan : Plan R k h N A) (up : X+h ≤ R^(42*k))
    (wp : 0 < W) (a : ℕ) :
    |(amount X W a h:ℝ) - X/(W:ℝ)*constant W a h| ≤ C*(R:ℝ)^(24*k+27) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(amount X W a h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X/(W:ℝ)))).mul (tendsto W a h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite w plan (primes_ok T) (covers t) up wp a

end
end PairBound.Slice

-- SliceRate.lean
/-! The implied constant is independent of the modulus, residue, endpoint and eligible shift. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Filter

def Accurate (X h : ℕ) (E : ℝ) : Prop := ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
    |(amount Y W a h:ℝ)-Y/(W:ℝ)*constant W a h| ≤ E

theorem uniform (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^7 ≤ M^7*X^3 → d^7 ≤ M^7*X →
      Accurate X (b^2*d) (D*(X:ℝ)^(4/7+ε)) := by
  obtain ⟨m,_,D,dp,good⟩ := Wide.grid he
  refine ⟨D,dp,?_⟩
  filter_upwards [good,eventually_ge_atTop (M^m)] with X g l
  intro b d bp dp bs ds Y cut W wp a
  obtain ⟨k,j,R,w,scale,small,cost⟩ := g
  obtain ⟨A,plan,up⟩ := feasible w scale (small M l) bp dp bs ds cut
  exact (limit w plan up wp a).trans cost

theorem smooth_shift (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m n : ℕ, 0 < m → 0 < n → m*n ≤ X → n^7 ≤ X → smooth M m →
      Accurate X (m*n) (D*(X:ℝ)^(4/7+ε)) := by
  obtain ⟨D,dp,good⟩ := uniform (slack M) he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro m n mp np size u sm
  obtain ⟨b,d,bp,dp,eq,bs,ds⟩ := Wide.factor mp np size u sm
  rw [eq]
  exact g b d bp dp bs ds

theorem nearby {g : ℕ} (gp : 1 < g) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, i < j → g^j ≤ X → (g^(j-i)-1)^7 ≤ X →
        Accurate X (g^j-g^i) (D*(X:ℝ)^(4/7+ε)) := by
  obtain ⟨D,dp,good⟩ := smooth_shift g he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X ok
  intro i j ij lim ratio
  obtain ⟨m,n,mp,np,e,size,u,s⟩ := geom gp ij lim ratio
  rw [e]
  exact ok m n mp np size u s

lemma interval (Y W a h : ℕ) :
    amount Y W a h =
      ((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧ Squarefree n ∧ Squarefree (n+h)).card := by
  apply card_bij (fun i _ => 1+i)
  · intro i hi
    obtain ⟨t,h2,h3⟩ := mem_filter.mp hi
    obtain ⟨h1,e⟩ := mem_filter.mp t
    have := mem_range.mp h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,h2,
      by rw [show 1+i+h = h+1+i by omega];exact h3⟩
  · intro i _ j _ e
    exact Nat.add_left_cancel e
  intro n hn
  obtain ⟨h1,e,h2,h3⟩ := mem_filter.mp hn
  obtain ⟨_,_⟩ := mem_Icc.mp h1
  refine ⟨n-1,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_,?_⟩,by omega⟩
  · rwa [show 1+(n-1) = n by omega]
  · rwa [show 1+(n-1) = n by omega]
  rwa [show h+1+(n-1) = n+h by omega]

end
end PairBound.Slice

-- SliceOdd.lean
/-! On odd inputs and positive exponents the density depends only on the difference of exponents. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Filter
open scoped Topology

def lag (k : ℕ) := constant 2 1 (2*(2^k-1))
def oddPrimes (T : ℕ) := (Icc 3 T).filter Nat.Prime
def lagProduct (k T : ℕ) := ∏ p ∈ oddPrimes T, Correlation.factor (2^k-1) p

lemma entry_two (d : 2 ∣ h) : entry 2 1 h 2 = 1 := by
  have ne : ¬2 ∣ h+1 := by omega
  norm_num [entry,frequency,show sectionMod 2 2 = 2 from rfl,ne]

lemma entry_odd (pp : p.Prime) (ne : p ≠ 2) (i h : ℕ) :
    entry 2 1 (2^i*h) p = Correlation.factor h p := by
  have co := (Nat.coprime_primes pp Nat.prime_two).mpr ne
  have e : sectionMod 2 p = 1 := (co.symm.pow_right 2).gcd_eq_one
  have f : p^2 ∣ 2^i*h ↔ p^2 ∣ h :=
    ⟨(co.pow 2 i).dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
  by_cases d : p^2 ∣ h <;>
    norm_num [entry,frequency,Correlation.factor,e,f,d,div_eq_mul_inv]

lemma compare_model (ip : 0 < i) (T h : ℕ) :
    model 2 1 (2^i*h) (primes T) = ∏ p ∈ oddPrimes T, Correlation.factor h p := by
  have e : oddPrimes T = (primes T).erase 2 := by
    ext p
    simp only [oddPrimes,primes,mem_filter,mem_erase,mem_Icc]
    by_cases hp : p.Prime <;> simp [hp]
    omega
  have d : 2 ∣ 2^i*h := dvd_mul_of_dvd_left (dvd_pow_self _ ip.ne') _
  rw [e,model]
  have eq : ∏ p ∈ (primes T).erase 2, entry 2 1 (2^i*h) p =
      ∏ p ∈ primes T, entry 2 1 (2^i*h) p := by
    apply prod_subset (erase_subset ..)
    intro p hp ne
    have pe : p = 2 := by by_contra l;exact ne (mem_erase.mpr ⟨l,hp⟩)
    rw [pe,entry_two d]
  rw [← eq]
  exact prod_congr rfl fun p hp => entry_odd (primes_ok T p (mem_erase.mp hp).2)
    (mem_erase.mp hp).1 _ _

lemma lag_eq (ip : 0 < i) (k : ℕ) : constant 2 1 (2^i*(2^k-1)) = lag k := by
  unfold lag constant
  congr 1
  funext T
  exact (compare_model ip T _).trans (by simpa using
    (compare_model (show 0 < 1 by decide) T (2^k-1)).symm)

lemma lag_tendsto (k : ℕ) :
    Tendsto (fun T => lagProduct k T) atTop (𝓝 (lag k)) := by
  apply (tendsto 2 1 (2*(2^k-1))).congr'
  filter_upwards with T
  simpa [lagProduct] using compare_model (show 0 < 1 by decide) T (2^k-1)

lemma lag_lower (k : ℕ) : 1/8 ≤ lag k := by
  apply ge_of_tendsto (lag_tendsto k)
  filter_upwards with T
  apply (product_lower T (2^k-1)).trans
  have sub : oddPrimes T ⊆ primes T := by
    intro p hp
    exact covers le_rfl p (mem_filter.mp hp).2 (mem_Icc.mp (mem_filter.mp hp).1).2
  apply prod_le_prod_of_subset_of_le_one₀ sub
  · intro p hp
    have e := Correlation.compare (primes_ok T p hp).two_le (2^k-1)
    exact (pow_nonneg e.1 3).trans e.2.2.1
  exact fun p hp _ => (Correlation.compare (primes_ok T p hp).two_le _).2.2.2

end
end PairBound.Slice

-- SliceJoint.lean
/-! Simultaneous squarefree remainders for two legal positive exponents. -/
namespace PairBound.Slice
open Twins Correlation Wide Finset
open scoped Classical
noncomputable section

variable {W a y x B L R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Filter

def joint (X i j : ℕ) :=
  ((Ioc (2^j) X).filter fun n => Odd n ∧ Squarefree (n-2^i) ∧ Squarefree (n-2^j)).card

lemma joint_eq (ij : i < j) (X : ℕ) :
    joint X i j = amount (X-2^j) 2 1 (2^j-2^i) := by
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) ij.le
  have e : 2 ∣ 2^j := dvd_pow_self _ (by omega)
  rw [interval]
  apply card_bij (fun n _ => n-2^j)
  · intro n hn
    obtain ⟨m,h1,h2,h3⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := mem_Ioc.mp m
    rw [Nat.odd_iff] at h1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,h3,?_⟩
    · change (n-2^j)%2 = 1
      omega
    rwa [show n-2^j+(2^j-2^i) = n-2^i by omega]
  · intro n hn m hm eq
    have := mem_Ioc.mp (mem_filter.mp hn).1
    have := mem_Ioc.mp (mem_filter.mp hm).1
    omega
  intro n hn
  obtain ⟨m,h1,h2,h3⟩ := mem_filter.mp hn
  obtain ⟨a,b⟩ := mem_Icc.mp m
  change n%2 = 1 at h1
  refine ⟨n+2^j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,?_,?_⟩,by omega⟩
  · rw [Nat.odd_iff];omega
  · rwa [show n+2^j-2^i = n+(2^j-2^i) by omega]
  rwa [Nat.add_sub_cancel]

theorem joint_estimate {ε : ℝ} (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^7 ≤ X →
        |(joint X i j:ℝ) - ((X-2^j:ℕ):ℝ)/2*lag (j-i)| ≤ D*(X:ℝ)^(4/7+ε) := by
  obtain ⟨D,dp,good⟩ := nearby (show 1 < 2 by decide) ep
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro i j ip ij lim ratio
  have r := g i j ij lim ratio (X-2^j) (Nat.sub_le ..) 2 (by decide) 1
  have eq : 2^j - 2^i = 2^i*(2^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  rw [joint_eq ij,eq,← lag_eq ip]
  rw [eq,Nat.cast_ofNat] at r
  exact r

end
end PairBound.Slice

-- SliceStatement.lean
/-! Complete statements of the progression and two-exponent results in mathlib notation. -/
namespace SquarefreePairs
open Finset Filter PairBound
open scoped Classical Topology
noncomputable section

theorem progressions :
    ∃ c : ℕ → ℕ → ℕ → ℝ,
    (∀ W a h : ℕ, Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      let g := W.gcd (p^2)
      1 - ((if g ∣ a then 1 else 0) + (if g ∣ h+a then 1 else 0) -
        (if g ∣ a ∧ g ∣ h+a ∧ p^2 ∣ h then 1 else 0)) * (g/(p:ℝ)^2))
      atTop (𝓝 (c W a h))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^7 ≤ M^7*X^3 → d^7 ≤ M^7*X →
    ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
      |(((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧
        Squarefree n ∧ Squarefree (n+b^2*d)).card:ℝ)
        - Y/(W:ℝ)*c W a (b^2*d)| ≤ D*(X:ℝ)^(4/7+ε) := by
  refine ⟨Slice.constant,fun W a h => Slice.tendsto W a h,?_⟩
  intro ε ep M
  simp_rw [← Slice.interval]
  exact Slice.uniform M ep

theorem two_exponents :
    ∃ c : ℕ → ℝ, (∀ k : ℕ, 1/8 ≤ c k ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 3 T).filter Nat.Prime,
        (1 - (if p^2 ∣ 2^k-1 then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^7 ≤ X →
      |(((Ioc (2^j) X).filter fun n => Odd n ∧
        Squarefree (n-2^i) ∧ Squarefree (n-2^j)).card:ℝ)
        - ((X-2^j:ℕ):ℝ)/2*c (j-i)| ≤ D*(X:ℝ)^(4/7+ε) := by
  exact ⟨Slice.lag,fun k => ⟨Slice.lag_lower k,Slice.lag_tendsto k⟩,
    fun _ ep => Slice.joint_estimate ep⟩

end
end SquarefreePairs

-- LiftTail.lean
/-! Use the slightly higher product cutoff R^(1827k) so that the original absolutely convergent majorant suffices for the new exponent. -/
namespace PairBound.Lift
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}

def cutoffPower (R k : ℕ) := R^(21*(87*k))

def TailBound (R k X h : ℕ) : Prop :=
  ∀ P, Primes P → Outside h P →
    ∑ z ∈ tail P (cutoffPower R k), (occurrences X h z).card ≤ R^(2016*k+35)

theorem hit_bound (s : Environment k j R) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*(85*k))) : TailBound R k X h := by
  intro P a _
  rw [← card_sigma]
  apply Lift.full s (h:=h) (by positivity) (by simpa using hr) (witness_inj a)
  · exact fun _ t => witness_eqn t
  · exact fun _ t => volume a t up
  intro w t
  have g := (get t).2.1
  rw [show R^(42*(85*k)) = (R^(21*(85*k)))^2 by rw [← pow_mul];congr 1;omega]
  apply Nat.pow_le_pow_left
  simp only [witness,Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.pow_le_pow_right s.core.pos (show 21*(85*k) ≤ 21*(87*k) by omega)).trans
    (g.le.trans (Nat.le_mul_of_pos_left _ s.core.pos))

open Real

lemma density_tail (s : Environment k j R) (a : Primes P) (up : X ≤ R^(42*(85*k))) :
    ∑ z ∈ tail P (cutoffPower R k), (X:ℝ)*prob 1 z.1 z.2 ≤
      (R:ℝ)^(2016*k)*Correlation.total^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_bound a (cutoffPower R k)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨u,l⟩ := mem_filter.mp hz
  obtain ⟨b,c⟩ := member u
  have low : R^(21*(87*k)) < rad z.1 * rad z.2 := lt_of_not_ge l
  have rp := s.core.pos
  have pos : 0 < (rad z.1:ℝ)*rad z.2 :=
    by exact_mod_cast (lt_trans (by positivity) low : 0 < rad z.1*rad z.2)
  unfold decay
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (by positivity) (by positivity),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(18*(87*k)))
  rw [← pow_add]
  apply le_trans (b:=(R:ℝ)^(42*(85*k)))
  · have high := mul_le_mul_of_nonneg_left (prob_le (a.sub b) (a.sub c)
      (show 0 < 1 by decide)) (Nat.cast_nonneg (α:=ℝ) X)
    rw [← mul_assoc,Nat.cast_one,mul_one] at high
    apply le_trans _ (high.trans (by exact_mod_cast up))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (prob_pos ..))
    apply (mul_le_mul_of_nonneg_left (cutoff rp low) (by positivity :
      0 ≤ ((rad z.1:ℝ)*rad z.2)^(8/7:ℝ))).trans
    rw [← Real.rpow_add pos,show (8/7:ℝ)+6/7 = (↑(2:ℕ):ℝ) by norm_num,rpow_natCast]
  exact_mod_cast Nat.pow_le_pow_right rp (show 42*(85*k) ≤ 2016*k+18*(87*k) by omega)

end
end PairBound.Lift

-- LiftEstimate.lean
/-! From actual tail occurrences to the absolute error on each progression. The same argument works if the shift exceeds the short-prime cutoff. -/
namespace PairBound.Lift
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}
theorem reduced (w : Environment k j R) (est : TailBound R k X h)
    (a : Primes P) (u : Outside h P) (up : X ≤ R^(42*(85*k))) :
    ∑ z ∈ pairs P, fee X h (cutoffPower R k) z ≤ C*(R:ℝ)^(2016*k+35) := by
  have base : 1 ≤ (R:ℝ) := by exact_mod_cast w.core.pos
  have cap : tauCap (cutoffPower R k) R :=
    fun n np e => w.core.tau n np (e.trans (Nat.pow_le_pow_right w.core.pos (by omega)))
  have low : ∑ z ∈ head P (cutoffPower R k), fee X h (cutoffPower R k) z ≤ (R:ℝ)^(21*(87*k)+1) := by
    apply le_trans (b:=∑ _ ∈ head P (cutoffPower R k), (1:ℝ))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_left (mem_filter.mp t).2])
    rw [sum_const,nsmul_eq_mul,mul_one,pow_succ]
    exact_mod_cast head_count a cap
  have big : ∑ z ∈ tail P (cutoffPower R k), fee X h (cutoffPower R k) z ≤
      (R:ℝ)^(2016*k+35) + (R:ℝ)^(2016*k)*Correlation.total^2 := by
    apply le_trans (b:=∑ z ∈ tail P (cutoffPower R k),
      (((occurrences X h z).card:ℝ) + (X:ℝ)*prob 1 z.1 z.2))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_right (mem_filter.mp t).2])
    rw [sum_add_distrib,← Nat.cast_sum]
    exact add_le_add (by exact_mod_cast est P a u)
      (density_tail w a up)
  rw [← sum_filter_add_sum_filter_not (pairs P) (fun z => size z ≤ cutoffPower R k)]
  apply (add_le_add low big).trans
  unfold C
  have l := pow_le_pow_right₀ base (show 21*(87*k)+1 ≤ 2016*k+35 by omega)
  have v := pow_le_pow_right₀ base (show 2016*k ≤ 2016*k+35 by omega)
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg Correlation.total)]

theorem finite (w : Environment k j R) (est : TailBound R k X h)
    (s : Primes P) (c : Covers P (X+h)) (hp : 0 < h)
    (up : X+h ≤ R^(42*(85*k))) (wp : 0 < W) (a : ℕ) :
    |(Slice.amount X W a h:ℝ) - X/(W:ℝ)*Slice.model W a h P| ≤ C*(R:ℝ)^(2016*k+37) := by
  rw [Slice.expand s c,Slice.expand_model s,mul_sum,← sum_sub_distrib]
  apply (Slice.fee_total (f:=Slice.residual X W a h) s hp X (cutoffPower R k)
    (fun _ hz => Slice.charge s wp X a h _ hz)).trans
  have le : h.divisors.card ≤ R :=
    w.core.tau h hp.ne' (((Nat.le_add_left ..).trans up).trans
      (Nat.pow_le_pow_right w.core.pos (by omega)))
  have v : (h.divisors.card:ℝ)^2 ≤ (R:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
  apply (mul_le_mul v (Lift.reduced w est (away_pr s) away_out ((Nat.le_add_right ..).trans up))
    (sum_nonneg (fun _ _ => fee_nonneg ..)) (by positivity)).trans
  rw [show 2016*k+37 = 2016*k+35+2 by omega,pow_add]
  exact le_of_eq (by ring)

theorem estimate (w : Environment k j R) (est : TailBound R k X h) (hp : 0 < h)
    (up : X+h ≤ R^(42*(85*k))) (wp : 0 < W) (a : ℕ) :
    |(Slice.amount X W a h:ℝ) - X/(W:ℝ)*Slice.constant W a h| ≤ C*(R:ℝ)^(2016*k+37) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(Slice.amount X W a h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X/(W:ℝ)))).mul (Slice.tendsto W a h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite w est (primes_ok T) (covers t) hp up wp a

end
end PairBound.Lift

-- LiftRate.lean
/-! Uniform error 48/85 + ε for all sufficiently small power shifts and every arithmetic progression. -/
namespace PairBound.Lift
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}

open Real

lemma parameter {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((2016*k+37:ℕ):ℝ) ≤ ((3570*k-170:ℕ):ℝ)*(48/85+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < (k:ℝ)-1)
  refine ⟨k,kp.le,?_⟩
  rw [Nat.cast_sub (by omega : 170 ≤ 3570*k)]
  push_cast
  linarith

theorem grid {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∃ k j R : ℕ, Environment k j R ∧ X ≤ R^(3570*k-170) ∧ (∀ M : ℕ, M^m ≤ X → M ≤ R) ∧
      C*(R:ℝ)^(2016*k+37) ≤ D*(X:ℝ)^(48/85+ε) := by
  obtain ⟨k,kp,rate⟩ := parameter he
  let L := 3570*k-170
  have lp : 0 < L := by unfold L;omega
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Lift.prepare kp)
  have cp := Cpos
  refine ⟨L,lp,C*2^(2016*k+37),by positivity,?_⟩
  let B := (2:ℕ)^L
  have bp : 1 < B := Nat.one_lt_pow lp.ne' (by decide)
  have t (m : ℕ) : B^m = (2^m)^L := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X xj
  have xp : 0 < X := (pow_pos (by omega : 0 < B) _).trans_le xj
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+1 := by
    by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B) (by omega : j+1 ≤ J)).trans xj)
  have scale := top.le.trans_eq (t (j+1))
  have lb : ((2:ℝ)^j)^L ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(2016*k+37) ≤ (X:ℝ)^(48/85+ε) := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb (by positivity : 0 ≤ 48/85+ε))
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  refine ⟨k,j+1,2^(j+1),hJ _ jj,scale,fun _ mr =>
    (Nat.pow_le_pow_iff_left lp.ne').mp (mr.trans scale),?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) j,mul_comm ((2:ℝ)^j),mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem short {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → h^m ≤ X →
      Slice.Accurate X h (D*(X:ℝ)^(48/85+ε)) := by
  obtain ⟨m,mp,D,dp,good⟩ := Lift.grid he
  refine ⟨m,mp,D,dp,?_⟩
  filter_upwards [good] with X g
  obtain ⟨k,j,R,s,scale,small,cost⟩ := g
  intro h hp hl Y cut W wp a
  have hr := small h hl
  have kp := s.core.kp
  have big := s.core.large
  have up : Y+h ≤ R^(42*(85*k)) := by
    have lo := (Nat.le_self_pow (show 3570*k-170 ≠ 0 by omega) R)
    calc
      _ ≤ 2*R^(3570*k-170) := by omega
      _ ≤ R*R^(3570*k-170) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right s.core.pos (by omega)
  exact (estimate s (hit_bound s hp hr up) hp up wp a).trans cost

lemma ordinary_constant (h : ℕ) : Slice.constant 1 0 h = density h := by
  unfold Slice.constant density
  congr 1
  funext T
  apply prod_congr rfl
  intro p hp
  by_cases d : p^2 ∣ h <;>
    norm_num [Slice.entry,Slice.frequency,Slice.sectionMod,Correlation.factor,d,div_eq_mul_inv]

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ h : ℕ, 0 < h → h^m ≤ X → ∀ Y : ℕ, Y ≤ X →
        |(count Y h:ℝ)-Y*density h| ≤ D*(X:ℝ)^(48/85+ε) := by
  obtain ⟨m,mp,D,dp,good⟩ := short he
  refine ⟨m,mp,D,dp,?_⟩
  filter_upwards [good] with X g
  intro h hp hl Y cut
  have v := g h hp hl Y cut 1 (by decide) 0
  rw [Slice.interval,ordinary_constant] at v
  rw [SquarefreePairs.interval]
  simpa [Nat.modEq_one] using v

end
end PairBound.Lift

-- LiftStatement.lean
/-! The 48/85 theorem with the Euler product and the original squarefree predicate. -/
namespace SquarefreePairs
open Finset Filter PairBound
open scoped Classical Topology
noncomputable section

theorem lifted :
    ∃ c : ℕ → ℝ, (∀ h : ℕ, 1/8 ≤ c h ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c h))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h^m ≤ X → ∀ Y : ℕ, Y ≤ X →
      |(((Icc 1 Y).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ)
        - Y*c h| ≤ D*(X:ℝ)^(48/85+ε) := by
  refine ⟨Correlation.density,fun h => ⟨Correlation.density_lower h,Correlation.converges h⟩,?_⟩
  intro ε ep
  simp_rw [← interval]
  exact Lift.uniform ep

theorem fixed (h : ℕ) (hp : 0 < h) :
    ∃ c : ℝ, 1/8 ≤ c ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 c) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      |(((Icc 1 X).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ)
        - X*c| ≤ D*(X:ℝ)^(48/85+ε) := by
  obtain ⟨c,a,b⟩ := lifted
  refine ⟨c h,(a h).1,(a h).2,?_⟩
  intro ε ep
  obtain ⟨m,_,D,dp,g⟩ := b ε ep
  refine ⟨D,dp,?_⟩
  filter_upwards [g,eventually_ge_atTop (h^m)] with X v w
  exact v h hp w X le_rfl

end
end SquarefreePairs

-- BlendResolution.lean
/-! An arbitrary modulus N = b d for a shift h = b² d. Round the real resolution up so the product remains within a factor of two. -/
namespace PairBound.Blend
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

structure Plan (R k G N A : ℕ) : Prop where
  gp : 0 < G
  np : 0 < N
  ap : 0 < A
  div : N ∣ G
  sqr : G ∣ N^2
  low : G*A ≤ R^(3570*k)
  high : R^(3570*k) ≤ G*A^2
  left : R^(1995*k+6) ≤ A*N
  right : A*N ≤ 2*R^(1995*k+6)

theorem choose (w : Lift.Environment k j R) (bp : 0 < b) (dp : 0 < d)
    (bs : b ≤ R^(1575*k-7)) (ds : d ≤ R^(420*k)) :
    ∃ A, Plan R k (b^2*d) (b*d) A := by
  have t := w.core.kp
  have kp : 1 ≤ k := by omega
  have rp := w.core.pos
  let H := R^(1995*k+6)
  let a := H/(b*d)+1
  have left : H ≤ a*(b*d) := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul]
    exact (Nat.lt_div_mul_add (by positivity)).le
  have right : a*(b*d) ≤ 2*H := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul,two_mul]
    apply Nat.add_le_add (Nat.div_mul_le_self ..)
    apply (Nat.mul_le_mul bs ds).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,left,right⟩
  · positivity
  · positivity
  · exact Nat.succ_pos _
  · exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd_rfl
  · rw [mul_pow]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [show b^2*d*a = b*(a*(b*d)) by ring]
    apply (Nat.mul_le_mul bs right).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H
      (show 2 ≤ R^1 by simp;have := w.core.large;omega))).trans
    unfold H
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_left_iff dp).mp
    rw [show d*(b^2*d*a^2) = (a*(b*d))^2 by ring]
    apply le_trans _ (Nat.pow_le_pow_left left 2)
    apply (Nat.mul_le_mul_right _ ds).trans
    unfold H
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right rp (by omega)


theorem ready (w : Lift.Environment k j R) (plan : Plan R k G N A) :
    Lift.Ready R ((R^(3570*k))^3) (R^(21*k)) G := by
  have pos := w.core.pos
  have kp := w.core.kp
  refine ⟨by positivity,plan.gp,20000,?_,w.large⟩
  have z : 15*Nat.factorial 15 ≤ R^1 := by
    rw [pow_one]
    apply le_trans _ w.fac
    unfold Lift.largeFactor
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold Lift.height
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ z)
    ((Nat.le_mul_of_pos_right _ plan.ap).trans plan.low)).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

end
end PairBound.Blend

-- BlendPrice.lean
/-! The same two determinant costs apply at the product of the integral and real resolutions. -/
namespace PairBound.Blend
open Twins Mixed Lift Finset Matrix
open scoped Classical
noncomputable section

variable {N G M R X A Y L D E H q : ℕ} {b c a h : ℤ}

variable {k j i m : ℕ}

theorem costs (w : Lift.Environment k j R) (a : i ≤ 1785*k) (c : m ≤ 1785*k)
    (lo : 2016*k ≤ i+m) (hi : i+m ≤ 2562*k) (plan : Plan R k G N A) :
    Blend.Costs R (R^(357000*k)) (R^i) (R^m) (R^(3570*k)) A N G (A*N)
      (R^(i+m-1995*k)) (R^(i+m-1610*k+8)) (R^(i+m-1207*k+7)) (R^(2016*k+28)) (R^(21*k)) := by
  have rp := w.core.pos
  have large := w.core.large
  have r : 32 ≤ R := by omega
  have kp := w.core.kp
  have f := Lift.split_sizes r (by omega : 1 ≤ k) a c lo
  refine ⟨⟨by positivity,by positivity,plan.ap,plan.np,plan.gp,rfl,plan.div,plan.sqr,plan.low,
    plan.high,f.size.trans (Nat.mul_le_mul_right _ plan.left),f.td,f.te,?_⟩,
    ?_,?_,Nat.pow_le_pow_right rp (by omega),?_,?_,?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp;omega : 4 ≤ R^1)))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · exact (Lift.det15_sizes large w.fac).trans_le (Nat.pow_le_pow_left plan.left 34)
  · have e : A*N*R+N ≤ R^(1995*k+8) := by
      have ne : N ≤ A*N*R := (Nat.le_mul_of_pos_left N plan.ap).trans
        (Nat.le_mul_of_pos_right _ rp)
      calc
        _ ≤ 2*(A*N*R) := by omega
        _ ≤ 2*(2*R^(1995*k+6)*R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ plan.right)
        _ = 4*(R^(1995*k+6)*R) := by ring
        _ ≤ R*(R^(1995*k+6)*R) := Nat.mul_le_mul_right _ (by omega)
        _ = R^(1995*k+8) := by rw [← pow_succ,← pow_succ']
    apply (Nat.mul_le_mul_left _ e).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  by_cases big : 2300*k ≤ i+m
  · exact .inl ((Lift.det4_sizes large big).trans_le (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plan.left 3))))
  refine .inr ⟨(Lift.det6_sizes large).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left plan.left 7)),?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have e : R*(2*R^(i+m-1995*k)+1) ≤ R^(i+m-1995*k+2) := by
    rw [show i+m-1995*k+2 = i+m-1995*k+1+1 by omega,pow_succ']
    apply Nat.mul_le_mul_left
    rw [pow_succ']
    have d : 0 < R^(i+m-1995*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(i+m-1995*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

end
end PairBound.Blend

-- BlendBox.lean
/-! On the large-divisor side the product squared is already bigger than the interval. Each pair of unit divisors determines at most one solution. -/
namespace PairBound.Blend
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Binary
variable {ι : Type} {pts : ι → Point} {S : Finset ι} {z : ℤ}

theorem rectangle (w : Lift.Environment k j R) (plan : Plan R k G N A)
    (a : Data pts S (R^(42*(85*k))) (bits (85*k) j) (R^(4200*(85*k))) ((R^(42*(85*k)))^3) G)
    (un : ∀ i ∈ S, UnitPair G (pts i)) (u : i ≤ 21*(85*k)) (v : m ≤ 21*(85*k))
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*(85*k))) (pts q)) :
    S.card ≤ R^(2016*k+29) := by
  have rp := w.core.pos
  have kp := w.core.kp
  by_cases lo : 2016*k ≤ i+m
  · by_cases hi : i+m ≤ 2562*k
    · have le : (G:ℤ).natAbs ≤ R*G := by
        rw [Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ rp
      have budget := Mixed.budget w.core
      rw [show 4200*(85*k) = 357000*k by omega,show 42*(85*k) = 3570*k by omega] at a budget
      rw [show 42*(85*k) = 3570*k by omega] at ar
      apply (Blend.middle (ready w plan) budget a dvd_rfl le
        (fun i hi => (un i hi).sub plan.div) ar (Blend.costs w (by omega) (by omega) lo hi plan)).trans
      rw [show 2016*k+29 = 2016*k+28+1 by omega,pow_succ' R (2016*k+28)]
      exact Nat.mul_le_mul_right _ (by have := w.core.large;omega)
    apply (upper w.core.limit a (Nat.pow_le_pow_right rp (by omega)) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*(85*k)) : R^(42*(85*k))/(R^i)^2 ≤ R^(42*(85*k)-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

theorem count_points (w : Lift.Environment k j R) (plan : Plan R k G N A)
    (un : ∀ i ∈ S, UnitPair G (pts i))
    (inj : Set.InjOn (xy ∘ pts) ↑S) (eq : ∀ i ∈ S, eqn false (pts i) = (G:ℤ))
    (vol : ∀ i ∈ S, Volume (R^(42*(85*k))) (pts i)) :
    S.card ≤ R^(2016*k+31) := by
  have large := w.core.large
  have rp : 1 < R := by omega
  have size : (G:ℤ).natAbs ≤ R^(42*(85*k)) := by
    rw [Int.natAbs_natCast]
    rw [show 42*(85*k) = 3570*k by omega]
    exact (Nat.le_mul_of_pos_right G plan.ap).trans plan.low
  have ne : (G:ℤ) ≠ 0 := by exact_mod_cast plan.gp.ne'
  have dat := Mixed.make_data w.core ne size eq vol inj
  let f (i) := loc R (pts i)
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (21*(85*k)+1) ×ˢ range (21*(85*k)+1) := logs rp (vol i hi)
  apply (card_le_mul_card_image_of_maps_to maps (R^(2016*k+29)) ?_).trans
  · rw [card_product,card_range]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul w.core.index_bound w.core.index_bound)).trans
    rw [← sq,← pow_add]
  rintro ⟨i,m⟩ ha
  obtain ⟨hi,hm⟩ := mem_product.mp ha
  have sub : S.filter (fun q => f q = (i,m)) ⊆ S := filter_subset ..
  exact rectangle w plan (dat.sub sub) (fun i hi => un i (sub hi))
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (mem_filter.mp hq).2)

end
end PairBound.Blend

-- BlendTail.lean
/-! Convert large-shift witnesses to the same tail hypothesis as in the short-shift theorem. -/
namespace PairBound.Blend
open Twins Mixed Lift Finset Matrix
open scoped Classical
noncomputable section

variable {N G M R X A Y L D E H q : ℕ} {b c a h : ℤ}

open Wide Correlation
variable {k j : ℕ}

theorem tail (w : Lift.Environment k j R) (plan : Blend.Plan R k G N A)
    (up : X+G ≤ R^(42*(85*k))) : Lift.TailBound R k X G := by
  intro P s u
  rw [← card_sigma]
  have vol {e : Entry} (t : e ∈ events P X G (Lift.cutoffPower R k)) := volume s t up
  have tag {e : Entry} (t : e ∈ events P X G (Lift.cutoffPower R k)) :
      band 1 (witness G e) = 0 := by
    apply zero_band (T:=R^(21*(85*k)))
    · rw [← pow_mul,show 21*(85*k)*2 = 42*(85*k) by omega]
      exact vol t
    simp only [witness,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right w.core.pos (show 21*(85*k) ≤ 21*(87*k) by omega)).trans_lt
      (get t).2.1
  change (events P X G (Lift.cutoffPower R k)).card ≤ _
  refine (Blend.count_points (pts:=witness G) w plan (fun _ t => unit_witness s u t) ?_
    (fun _ t => witness_eqn t) (fun _ t => vol t)).trans
      (Nat.pow_le_pow_right w.core.pos (by omega))
  intro x tx y ty eq
  apply witness_inj s tx ty
  exact tags (d:=1) (by simp) (by exact_mod_cast plan.gp.ne') (unit_witness s u tx)
    (vol tx) (vol ty) (witness_eqn tx) (witness_eqn ty) eq ((tag tx).trans (tag ty).symm)

end
end PairBound.Blend

-- BlendRate.lean
/-! Absorb fixed constants in the range of the square part and cofactor of the shift. -/
namespace PairBound.Blend
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem feasible (w : Lift.Environment k j R) (scale : X ≤ R^(3570*k-170)) (mr : M ≤ R)
    (bp : 0 < b) (dp : 0 < d) (bs : b^34 ≤ M^34*X^15) (ds : d^17 ≤ M^17*X^2) {Y : ℕ} (cut : Y ≤ X) :
    ∃ A, Plan R k (b^2*d) (b*d) A ∧ Y+b^2*d ≤ R^(3570*k) := by
  have kp := w.core.kp
  have rp := w.core.pos
  have u : b ≤ R^(1575*k-7) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 34 ≠ 0)).mp
    apply (bs.trans (Nat.mul_le_mul (Nat.pow_le_pow_left mr 34) (Nat.pow_le_pow_left scale 15))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have v : d ≤ R^(420*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 17 ≠ 0)).mp
    apply (ds.trans (Nat.mul_le_mul (Nat.pow_le_pow_left mr 17) (Nat.pow_le_pow_left scale 2))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  obtain ⟨A,plan⟩ := choose w bp dp u v
  refine ⟨A,plan,?_⟩
  have small : b^2*d ≤ R^(3570*k-1) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left u 2) v).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have xsmall := scale.trans (Nat.pow_le_pow_right rp (show 3570*k-170 ≤ 3570*k-1 by omega))
  calc
    _ ≤ 2*R^(3570*k-1) := by omega
    _ ≤ R*R^(3570*k-1) := Nat.mul_le_mul_right _ (le_trans (by decide) w.core.large)
    _ = _ := by rw [← pow_succ',show 3570*k-1+1 = 3570*k by omega]


open Filter

theorem uniform (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^34 ≤ M^34*X^15 → d^17 ≤ M^17*X^2 →
      Slice.Accurate X (b^2*d) (D*(X:ℝ)^(48/85+ε)) := by
  obtain ⟨m,_,D,dp,good⟩ := Lift.grid he
  refine ⟨D,dp,?_⟩
  filter_upwards [good,eventually_ge_atTop (M^m)] with X g l
  intro b d bp dp bs ds Y cut W wp a
  obtain ⟨k,j,R,w,scale,small,cost⟩ := g
  obtain ⟨A,plan,up⟩ := feasible w scale (small M l) bp dp bs ds cut
  rw [show 3570*k = 42*(85*k) by omega] at up
  exact (Lift.estimate w (Blend.tail w plan up) plan.gp up wp a).trans cost

end
end PairBound.Blend

-- BlendSmooth.lean
/-! Splitting m times a short factor for m supported on a fixed finite set of primes. -/
namespace PairBound.Blend
open Twins Mixed Correlation Wide Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem select (mp : 0 < m) (xp : 0 < X) (sm : smooth M m) :
    ∃ b r : ℕ, 0 < b ∧ 0 < r ∧ m = b^2*r ∧ b^34 ≤ X^15 ∧
      (r ≤ rad (primes M) ∨ X^15 ≤ (b*M)^34) := by
  let S := m.divisors.filter fun a => a^2 ∣ m ∧ a^34 ≤ X^15
  have mem : (1:ℕ) ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,mp.ne'⟩,by
    simp only [one_pow,one_dvd,true_and];exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  let b := S.max' ⟨1,mem⟩
  have bp : 0 < b := S.le_max' _ mem
  obtain ⟨-,⟨r,eq⟩,bs⟩ := mem_filter.mp (show b ∈ S from S.max'_mem _)
  have rp : 0 < r := Nat.pos_of_ne_zero (fun z => by rw [eq,z,mul_zero] at mp;omega)
  have sub : r ∣ m := ⟨b^2,eq.trans (mul_comm ..)⟩
  refine ⟨b,r,bp,rp,eq,bs,?_⟩
  by_cases sqf : Squarefree r
  · left
    have incl : r.primeFactors ⊆ primes M := by
      intro p hp
      obtain ⟨pp,dv,-⟩ := Nat.mem_primeFactors.mp hp
      exact covers le_rfl p pp (sm p pp (dv.trans sub))
    have dv := prod_dvd_prod_of_subset _ _ (fun p => p) incl
    rw [Nat.prod_primeFactors_of_squarefree sqf] at dv
    exact Nat.le_of_dvd (primes_ok M).pos dv
  right
  rw [Nat.squarefree_iff_prime_squarefree] at sqf
  push Not at sqf
  obtain ⟨p,pp,div⟩ := sqf
  have dv : (b*p)^2 ∣ m := by
    rw [eq,mul_pow,sq p]
    exact Nat.mul_dvd_mul dvd_rfl div
  have gt : X^15 < (b*p)^34 := by
    by_contra! le
    have mx : b*p ≤ b := S.le_max' _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv,mp.ne'⟩,dv,le⟩)
    have le := Nat.mul_le_mul_left b pp.two_le
    omega
  exact gt.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left b
    (sm p pp (((dvd_mul_right p p).trans div).trans sub))) _)

theorem factor (mp : 0 < m) (np : 0 < n) (size : m*n ≤ X) (u : n^17 ≤ X^2)
    (sm : smooth M m) : ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ m*n = b^2*d ∧
    b^34 ≤ (slack M)^34*X^15 ∧ d^17 ≤ (slack M)^17*X^2 := by
  have xp := (Nat.mul_pos mp np).trans_le size
  obtain ⟨b,r,bp,rp,e,bs,left⟩ := Blend.select mp xp sm
  have eq : m*n = b^2*(r*n) := by rw [e,mul_assoc]
  have lp := (primes_ok M).pos.trans_le (le_max_right (M^2) _)
  refine ⟨b,r*n,bp,Nat.mul_pos rp np,eq,bs.trans (Nat.le_mul_of_pos_left _
    (pow_pos lp 34)),?_⟩
  rcases left with a|a
  · rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (a.trans (le_max_right _ _)) 17) u
  apply (Nat.mul_le_mul_left_iff (show 0 < (b^2)^17 from by positivity)).mp
  calc
    _ = (m*n)^17 := by rw [eq,← mul_pow]
    _ ≤ X^17 := Nat.pow_le_pow_left size _
    _ = X^15*X^2 := by ring
    _ ≤ (b*M)^34*X^2 := Nat.mul_le_mul_right _ a
    _ = (b^2)^17*((M^2)^17*X^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (le_max_left _ _) _))

open Filter

theorem smooth_shift (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m n : ℕ, 0 < m → 0 < n → m*n ≤ X → n^17 ≤ X^2 → smooth M m →
      Slice.Accurate X (m*n) (D*(X:ℝ)^(48/85+ε)) := by
  obtain ⟨D,dp,good⟩ := Blend.uniform (slack M) he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro m n mp np size u sm
  obtain ⟨b,d,bp,dp,eq,bs,ds⟩ := Blend.factor mp np size u sm
  rw [eq]
  exact g b d bp dp bs ds

theorem geom {g : ℕ} (gp : 1 < g) (ij : i < j) (lim : g^j ≤ X)
    (ratio : (g^(j-i)-1)^17 ≤ X^2) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ g^j-g^i = m*n ∧ m*n ≤ X ∧ n^17 ≤ X^2 ∧ smooth g m := by
  have pos : 0 < g := by omega
  have e : g^j - g^i = g^i*(g^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  refine ⟨g^i, g^(j-i)-1,pow_pos pos _,Nat.sub_pos_of_lt
    (Nat.one_lt_pow (by omega) gp),e,?_,ratio,?_⟩
  · omega
  intro p pp d
  exact Nat.le_of_dvd pos (pp.dvd_of_dvd_pow d)

theorem nearby {g : ℕ} (gp : 1 < g) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, i < j → g^j ≤ X → (g^(j-i)-1)^17 ≤ X^2 →
        Slice.Accurate X (g^j-g^i) (D*(X:ℝ)^(48/85+ε)) := by
  obtain ⟨D,dp,good⟩ := Blend.smooth_shift g he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X ok
  intro i j ij lim ratio
  obtain ⟨m,n,mp,np,e,size,u,s⟩ := Blend.geom gp ij lim ratio
  rw [e]
  exact ok m n mp np size u s

open Slice

theorem joint_estimate {ε : ℝ} (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^17 ≤ X^2 →
        |(joint X i j:ℝ) - ((X-2^j:ℕ):ℝ)/2*lag (j-i)| ≤ D*(X:ℝ)^(48/85+ε) := by
  obtain ⟨D,dp,good⟩ := Blend.nearby (show 1 < 2 by decide) ep
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro i j ip ij lim ratio
  have r := g i j ij lim ratio (X-2^j) (Nat.sub_le ..) 2 (by decide) 1
  have eq : 2^j - 2^i = 2^i*(2^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  rw [joint_eq ij,eq,← lag_eq ip]
  rw [eq,Nat.cast_ofNat] at r
  exact r

end
end PairBound.Blend

-- BlendStatement.lean
/-! Complete statements of the progression and two-exponent results in mathlib notation. -/
namespace SquarefreePairs
open Finset Filter PairBound
open scoped Classical Topology
noncomputable section

theorem lifted_progressions :
    ∃ c : ℕ → ℕ → ℕ → ℝ,
    (∀ W a h : ℕ, Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      let g := W.gcd (p^2)
      1 - ((if g ∣ a then 1 else 0) + (if g ∣ h+a then 1 else 0) -
        (if g ∣ a ∧ g ∣ h+a ∧ p^2 ∣ h then 1 else 0)) * (g/(p:ℝ)^2))
      atTop (𝓝 (c W a h))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^34 ≤ M^34*X^15 → d^17 ≤ M^17*X^2 →
    ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
      |(((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧
        Squarefree n ∧ Squarefree (n+b^2*d)).card:ℝ)
        - Y/(W:ℝ)*c W a (b^2*d)| ≤ D*(X:ℝ)^(48/85+ε) := by
  refine ⟨Slice.constant,fun W a h => Slice.tendsto W a h,?_⟩
  intro ε ep M
  simp_rw [← Slice.interval]
  exact Blend.uniform M ep

theorem lifted_smooth :
    ∃ c : ℕ → ℕ → ℕ → ℝ,
    (∀ W a h : ℕ, Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      let g := W.gcd (p^2)
      1 - ((if g ∣ a then 1 else 0) + (if g ∣ h+a then 1 else 0) -
        (if g ∣ a ∧ g ∣ h+a ∧ p^2 ∣ h then 1 else 0)) * (g/(p:ℝ)^2))
      atTop (𝓝 (c W a h))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m d : ℕ, 0 < m → 0 < d → m*d ≤ X → d^17 ≤ X^2 →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ M) →
    ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
      |(((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧
        Squarefree n ∧ Squarefree (n+m*d)).card:ℝ)
        - Y/(W:ℝ)*c W a (m*d)| ≤ D*(X:ℝ)^(48/85+ε) := by
  refine ⟨Slice.constant,fun W a h => Slice.tendsto W a h,?_⟩
  intro ε ep M
  simp_rw [← Slice.interval]
  exact Blend.smooth_shift M ep

theorem lifted_exponents :
    ∃ c : ℕ → ℝ, (∀ k : ℕ, 1/8 ≤ c k ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 3 T).filter Nat.Prime,
        (1 - (if p^2 ∣ 2^k-1 then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^17 ≤ X^2 →
      |(((Ioc (2^j) X).filter fun n => Odd n ∧
        Squarefree (n-2^i) ∧ Squarefree (n-2^j)).card:ℝ)
        - ((X-2^j:ℕ):ℝ)/2*c (j-i)| ≤ D*(X:ℝ)^(48/85+ε) := by
  exact ⟨Slice.lag,fun k => ⟨Slice.lag_lower k,Slice.lag_tendsto k⟩,
    fun _ ep => Blend.joint_estimate ep⟩

end
end SquarefreePairs

-- MeshBasis.lean
/-! The rectangular family of bidegrees (2d,d) as products of d of the six
basic columns. Use the last column only when forced by the total degree. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical

abbrev Index (d : ℕ) := Fin (d+1) × Fin (2*d+1)
abbrev Word (d : ℕ) := Fin d → Fin 6

def ix (k : Fin 6) := k.val % 3
def iy (k : Fin 6) := k.val / 3
def ie (k : Fin 6) : ℕ := if k = 5 then 1 else 0
def excess {d : ℕ} (v : Index d) : ℕ := v.1.val + v.2.val - 2*d

variable {d : ℕ}

def project (f : Word d) : Index d :=
  (⟨∑ t, iy (f t),by
    apply Nat.lt_succ_of_le
    simpa using sum_le_sum (s:=univ) (g:=fun _ => 1)
      (fun i _ => show iy (f i) ≤ 1 by unfold iy;omega)⟩,
   ⟨∑ t, ix (f t),by
    apply Nat.lt_succ_of_le
    simpa [mul_comm] using sum_le_sum (s:=univ) (g:=fun _ => 2)
      (fun i _ => show ix (f i) ≤ 2 by unfold ix;omega)⟩)

lemma split_letter {i j : ℕ} (hi : i ≤ 2*(d+1)) (hj : j ≤ d+1) :
    ∃ k : Fin 6, iy k ≤ j ∧ ix k ≤ i ∧ j-iy k ≤ d ∧ i-ix k ≤ 2*d ∧
    j+i-2*(d+1) = ie k + ((j-iy k)+(i-ix k)-2*d) := by
  by_cases h : 2*(d+1) < j+i
  · exact ⟨5,by norm_num [ix,iy,ie];omega⟩
  by_cases a : j = 0
  · by_cases b : 2 ≤ i
    · exact ⟨2,by norm_num [ix,iy,ie];omega⟩
    by_cases c : i = 0
    · exact ⟨0,by norm_num [ix,iy,ie];omega⟩
    exact ⟨1,by norm_num [ix,iy,ie];omega⟩
  by_cases b : i = 0
  · exact ⟨3,by norm_num [ix,iy,ie];omega⟩
  exact ⟨4,by norm_num [ix,iy,ie];omega⟩

lemma letters {i j : ℕ} (hi : i ≤ 2*d) (hj : j ≤ d) :
    ∃ f : Word d, (∑ t, iy (f t)) = j ∧ (∑ t, ix (f t)) = i ∧
      (∑ t, ie (f t)) = j+i-2*d := by
  induction d generalizing i j with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    simp;omega
  | succ d ih =>
    obtain ⟨k,hj',hi',a,b,e⟩ := split_letter hi hj
    obtain ⟨f,u,v,w⟩ := ih b a
    refine ⟨Fin.cons k f,?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,u,v,w]
    omega

noncomputable def word (v : Index d) : Word d :=
  (letters (Nat.le_of_lt_succ v.2.isLt) (Nat.le_of_lt_succ v.1.isLt)).choose

lemma word_ok (v : Index d) :
    project (word v) = v ∧ ∑ t, ie (word v t) = excess v := by
  have h := (letters (Nat.le_of_lt_succ v.2.isLt) (Nat.le_of_lt_succ v.1.isLt)).choose_spec
  exact ⟨Prod.ext (Fin.ext h.1) (Fin.ext h.2.1),h.2.2⟩

end PairBound.Mesh

-- MeshRows.lean
/-! The products of centered columns form an integral unit triangular transformation in every bidegree (2d,d). -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

def row (p : Point) (z : Index d) : ℤ :=
  p.u^z.2.val*p.v^(2*d-z.2.val)*p.r^z.1.val*p.s^(d-z.1.val)

def center (c : ℤ) (p : Point) (z : Index d) : ℤ :=
  ∏ t, centered6 c p (word z t)

lemma mono (p : Point) (j : Fin 6) :
    row6 p j = p.u^(ix j)*p.v^(2-ix j)*p.r^(iy j)*p.s^(1-iy j) := by
  fin_cases j <;> norm_num [ix,iy,row6]

lemma from_word (f : Word d) (p : Point) :
    ∏ t, row6 p (f t) = row p (project f) := by
  have x : (∑ t, (2-ix (f t))) = 2*d-∑ t, ix (f t) := by
    rw [sum_tsub_distrib _ (fun i _ => show ix (f i) ≤ 2 by unfold ix;omega)]
    simp [mul_comm]
  have y : (∑ t, (1-iy (f t))) = d-∑ t, iy (f t) := by
    rw [sum_tsub_distrib _ (fun i _ => show iy (f i) ≤ 1 by unfold iy;omega)]
    simp
  simp only [mono,prod_mul_distrib,prod_pow_eq_pow_sum,x,y,row,project]

lemma triangular {c : ℤ} {i j : Fin 6} (ne : W6 c i j ≠ 0) : i ≤ j := by
  fin_cases i <;> fin_cases j <;> first | decide | exact (ne rfl).elim

lemma strict {f g : Word d} {c : ℤ} (ne : (∏ t, W6 c (f t) (g t)) ≠ 0)
    (diff : f ≠ g) : toLex (project f) < toLex (project g) := by
  have l (t) : f t ≤ g t :=
    triangular (fun h => ne (prod_eq_zero (mem_univ t) h))
  rw [Prod.Lex.lt_iff]
  by_cases e : ∀ t, iy (f t) = iy (g t)
  · right
    refine ⟨Fin.ext (sum_congr (s₁:=univ) rfl (fun i _ => e i)),?_⟩
    change ∑ t, ix (f t) < ∑ t, ix (g t)
    apply sum_lt_sum
    · intro t _
      have a := e t
      have b := l t
      unfold ix iy at *
      omega
    obtain ⟨t,ht⟩ := Function.ne_iff.mp diff
    refine ⟨t,mem_univ t,?_⟩
    have a := e t
    have b := l t
    unfold ix iy at *
    omega
  left
  change ∑ t, iy (f t) < ∑ t, iy (g t)
  push Not at e
  obtain ⟨t,ht⟩ := e
  have m (i) : iy (f i) ≤ iy (g i) := Nat.div_le_div_right (l i)
  exact sum_lt_sum (fun i _ => m i) ⟨t,mem_univ t,lt_of_le_of_ne (m t) ht⟩

def shift (d : ℕ) (c : ℤ) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of fun z w =>
    ∑ f : Word d with project f = z, ∏ t, W6 c (f t) (word w t)

theorem unit_shift (d : ℕ) (c : ℤ) : (shift d c).det = 1 := by
  have diag (v : Index d) : shift d c v v = 1 := by
    unfold shift
    rw [Matrix.of_apply,sum_eq_single_of_mem (word v)
      (mem_filter.mpr ⟨mem_univ _,(word_ok v).1⟩)]
    · apply prod_eq_one
      intro t _
      generalize word v t = i
      fin_cases i <;> rfl
    intro f hf ne
    by_contra nz
    have h := strict nz ne
    rw [(mem_filter.mp hf).2,(word_ok v).1] at h
    exact lt_irrefl _ h
  have up : (Matrix.reindex toLex toLex (shift d c)).IsUpperTriangular := by
    intro v w h
    change w < v at h
    change shift d c (ofLex v) (ofLex w) = 0
    apply sum_eq_zero
    intro f hf
    have ee := (mem_filter.mp hf).2
    by_contra nz
    by_cases diff : f = word (ofLex w)
    · rw [diff,(word_ok _).1] at ee
      exact h.ne (toLex.symm.injective ee)
    have lt := strict nz diff
    rw [ee,(word_ok _).1] at lt
    exact lt.asymm h
  rw [← det_reindex_self toLex (shift d c), det_of_isUpperTriangular up]
  exact prod_eq_one fun i _ => diag _

theorem columns (c : ℤ) (p : Point) (v : Index d) :
    ∑ z, row p z * shift d c z v = center c p v := by
  unfold center
  simp_rw [← columns6]
  rw [Fintype.prod_sum,← sum_fiberwise univ (@project d)]
  apply sum_congr rfl
  intro z _
  rw [shift,Matrix.of_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro f hf
  rw [prod_mul_distrib,from_word,(mem_filter.mp hf).2]

end
end PairBound.Mesh

-- MeshWeights.lean
/-! Total weights of the centered columns, including the correction from the last factor. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

def count (d : ℕ) := (d+1)*(2*d+1)
def volume (d : ℕ) := d*count d

lemma card_index (d : ℕ) : Fintype.card (Index d) = count d := by
  simp [Index,count]

def tri (n : ℕ) := ∑ i ∈ range (n+1), i
lemma twice (n : ℕ) : 2*tri n = n*(n+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [show tri (n+1) = tri n+(n+1) from sum_range_succ ..,mul_add,ih]
    ring

lemma excess_sum (n j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin (n+1), (j+i.val-n) = tri j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => j+i-n),
    show n+1 = (n-j)+(j+1) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range (n-j)) (by
    intro a ha;have := mem_range.mp ha;omega), zero_add]
  apply sum_congr rfl
  intro a _
  omega

lemma x_sum (d : ℕ) : ∑ z : Index d, z.2.val = volume d := by
  rw [Fintype.sum_prod_type]
  have h : ∑ i : Fin (2*d+1), i.val = d*(2*d+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc]
    exact twice (2*d)
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,volume,count]
  ring

lemma y_sum (d : ℕ) : 2*∑ z : Index d, z.1.val = volume d := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),mul_left_comm,← show tri d = ∑ i ∈ range (d+1), i from rfl,twice]
  unfold volume count
  ring

lemma pyramid (d : ℕ) : 6*(∑ j ∈ range (d+1), tri j) = d*(d+1)*(d+2) := by
  induction d with
  | zero => simp [tri]
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    rw [show 6 * tri (d+1) = 3*(2*tri (d+1)) by ring, twice]
    ring

lemma e_sum (d : ℕ) : 6*∑ z : Index d, excess z = d*(d+1)*(d+2) := by
  rw [Fintype.sum_prod_type]
  have h (j : Fin (d+1)) : ∑ i : Fin (2*d+1), excess (d:=d) (j,i) = tri j.val :=
    excess_sum (2*d) j.val (by omega)
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range tri,pyramid]

def weightX (d : ℕ) := ∑ z : Index d, (z.2.val + excess z)
def weightG (d : ℕ) := ∑ z : Index d, (z.1.val - excess z)
def weightH (d : ℕ) := volume d - weightG d

lemma low (z : Index d) : excess z ≤ z.1.val := by unfold excess;omega

lemma wx (d : ℕ) : 6*weightX d = d*(d+1)*(13*d+8) := by
  rw [weightX,sum_add_distrib,x_sum,mul_add,e_sum]
  unfold volume count
  ring

lemma wg (d : ℕ) : 6*weightG d = d*(d+1)*(5*d+1) := by
  have h := y_sum d
  have a := e_sum d
  rw [weightG,sum_tsub_distrib _ (fun i _ => low i)]
  unfold volume count at h
  ring_nf at h a ⊢
  omega

lemma wg_le (d : ℕ) : weightG d ≤ volume d := by
  have h := y_sum d
  rw [weightG,sum_tsub_distrib _ (fun i _ => low i)]
  omega

theorem wh (d : ℕ) : 6*weightH d = d*(d+1)*(7*d+5) := by
  have h := wg d
  have a : weightH d + weightG d = volume d := Nat.sub_add_cancel (wg_le d)
  unfold volume count at a
  ring_nf at a h ⊢
  omega

lemma save (d : ℕ) :
    (∑ z : Index d, (2*z.1.val-excess z)) + weightX d = 2*volume d := by
  rw [weightX,← sum_add_distrib]
  have h (z : Index d) :
      2*z.1.val-excess z+(z.2.val+excess z) = 2*z.1.val+z.2.val := by
    have := low z;omega
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,y_sum,x_sum,two_mul]

end
end PairBound.Mesh

-- MeshExact.lean
/-! The integral normalization and divisibility hold for the entire rectangle of columns. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed
variable {G N c : ℤ} {p : Point}

lemma x_word (z : Index d) : (∑ t, ix (word z t)) = z.2.val :=
  congrArg (fun v : Index d => v.2.val) (word_ok z).1

lemma y_word (z : Index d) : (∑ t, iy (word z t)) = z.1.val :=
  congrArg (fun v : Index d => v.1.val) (word_ok z).1

lemma letter_low (k : Fin 6) : ie k ≤ iy k := by fin_cases k <;> decide

lemma factor (k : Fin 6) :
    factors6 G N k = G^(iy k-ie k) * N^(ix k+ie k) := by
  fin_cases k <;> norm_num [ix,iy,ie,factors6,mul_comm]

lemma local_centered (a : Pad G N c p) (z : Index d) :
    G^(z.1.val-excess z)*N^(z.2.val+excess z) ∣ center c p z := by
  have k := prod_dvd_prod_of_dvd (s:=univ) (fun t => factors6 G N (word z t))
    (fun t => centered6 c p (word z t)) (fun _ _ => a.each6 _)
  simp only [factor,prod_mul_distrib,prod_pow_eq_pow_sum,sum_add_distrib] at k
  rw [sum_tsub_distrib _ (fun i _ => letter_low (word z i)),x_word,y_word,
    (word_ok z).2] at k
  exact k

theorem local_det {p : Index d → Point} (a : ∀ i, Pad G N c (p i)) :
    G^(weightG d)*N^(weightX d) ∣ (Matrix.of fun i => row (p i)).det := by
  rw [weightG,weightX,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply columns_dvd _ _ _ (unit_shift d c)
  intro i j
  rw [Matrix.mul_apply]
  exact (columns c (p i) j).symm ▸ local_centered (a i) j

def degree (z : Index d) := z.2.val + 2*z.1.val

lemma scale (D E M : ℕ) (p : Point) (z : Index d) :
    row (rescale D E M p) z =
      ((D:ℤ)^(4*d-degree z)*↑(M*E:ℕ)^degree z)*row p z := by
  have e : 4*d-degree z = (2*d-z.2.val)+2*(d-z.1.val) := by unfold degree;omega
  rw [e]
  simp only [row,rescale,degree,mul_pow,pow_add,pow_mul]
  ring

lemma multi (d : ℕ) (D L : ℤ) :
    (∏ z : Index d, D^(4*d-degree z)*L^degree z) = (D*L)^(2*volume d) := by
  have e : ∑ z : Index d, degree z = 2*volume d := by
    simp only [degree,sum_add_distrib,← mul_sum,x_sum,y_sum]
    rw [two_mul]
  have f : ∑ z : Index d, (4*d-degree z) = 2*volume d := by
    rw [sum_tsub_distrib _ (fun z _ => show degree z ≤ 4*d by unfold degree;omega),
      e,sum_const,card_univ,card_index,smul_eq_mul,volume]
    rw [show count d*(4*d) = 4*(d*count d) by ring]
    omega
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,f,e,mul_pow]

theorem integral (D E M : ℕ) (c : ℤ) (p : Index d → Point) :
    (Matrix.of (fun i => center c (rescale D E M (p i)))).det =
      (↑(M*(D*E):ℕ):ℤ)^(2*volume d)*(Matrix.of (fun i => row (p i))).det := by
  rw [show (↑(M*(D*E):ℕ):ℤ) = (D:ℤ)*↑(M*E:ℕ) by push_cast;ring,← multi]
  apply det_scale _ _ _ (unit_shift d c)
  intro i j
  simp only [Matrix.of_apply,← scale]
  exact columns ..

end
end PairBound.Mesh

-- MeshReal.lean
/-! Size at the real place for every positive degree. All powers and bounds are integral. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed
variable {G N A R H X : ℕ} {c : ℤ} {p : Point}

def magnitude : ℤ →* ℕ := ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩

lemma mag_prod {ι : Type} [Fintype ι] (f : ι → ℤ) :
    (∏ i, f i).natAbs = ∏ i, (f i).natAbs := map_prod magnitude f univ

def budget (G R X H A : ℕ) (z : Index d) :=
  (R^4*H^2)^d * X^(d-(z.1.val-excess z)) * G^(z.1.val-excess z) * A^(2*z.1.val-excess z)

lemma basic (rp : 4 ≤ R) (k : Fin 6) :
    Mixed.cost6 G R X H A k ≤
    R^4*H^2 * X^(1-(iy k-ie k)) * G^(iy k-ie k) * A^(2*iy k-ie k) := by
  have r1 : 0 < R := by omega
  have r2 : 2*R^2 ≤ R^4 := by
    rw [show R^4 = R^2*R^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have r3 : 4*R^3 ≤ R^4 := by rw [show R^4 = R*R^3 by ring];gcongr
  have h : R^2 ≤ R^4 := Nat.pow_le_pow_right r1 (by decide)
  have s : R ≤ R^4 := Nat.le_self_pow (by decide) _
  fin_cases k <;> norm_num [ix,iy,ie,Mixed.cost6,mul_pow]
  · gcongr
  · gcongr
  · gcongr
  · apply (Nat.mul_le_mul_right (A^2*H^2*G) s).trans_eq
    ring
  · apply (Nat.mul_le_mul_right G (Nat.mul_le_mul_right (A^2)
      (Nat.mul_le_mul_right (H^2) r2))).trans_eq
    ring
  · apply (Nat.mul_le_mul_right X (Nat.mul_le_mul_right A
      (Nat.mul_le_mul_right (H^2) r3))).trans_eq
    ring

lemma real_centered (n : Mixed.Narrow G R X H A c p) (rp : 4 ≤ R) (z : Index d) :
    (center c p z).natAbs ≤ budget G R X H A z := by
  rw [center,mag_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun t _ => (n.each6 (word z t)).trans (basic rp _))).trans_eq
  have a (t) : iy (word z t)-ie (word z t) ≤ 1 := by
    unfold iy;omega
  have b (t) : ie (word z t) ≤ 2*iy (word z t) := by have := letter_low (word z t);omega
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [sum_tsub_distrib _ (fun i _ => a i),
    sum_tsub_distrib _ (fun i _ => letter_low (word z i)),
    sum_tsub_distrib _ (fun i _ => b i),← mul_sum,y_word,(word_ok z).2]
  simp only [budget,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  ring

lemma total (G R X H A d : ℕ) :
    (∏ z : Index d, budget G R X H A z)*A^(weightX d) =
    R^(4*volume d)*H^(2*volume d)*X^(weightH d)*G^(weightG d)*A^(2*volume d) := by
  have e : (∑ z : Index d, (d-(z.1.val-excess z))) = weightH d := by
    rw [sum_tsub_distrib _ (fun z _ => show z.1.val-excess z ≤ d by omega),
      sum_const,card_univ,card_index,smul_eq_mul,mul_comm]
    rfl
  simp only [budget,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [e,mul_assoc _ (A^_) _,← pow_add,save,sum_const,card_univ,card_index,
    smul_eq_mul,mul_comm (count d) d,mul_pow,← pow_mul,← pow_mul]
  rfl

end
end PairBound.Mesh

-- MeshZero.lean
/-! The first auxiliary determinant in arbitrary bidegrees (2d,d). The powers of the shift cancel exactly. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed
variable {G N A R D E X : ℕ} {c b : ℤ}

def sufficient (d R X M : ℕ) :=
  (count d).factorial*R^(4*volume d)*X^(weightH d) < M^(weightX d)

theorem vanish {p : Index d → Point}
    (s : ∀ i, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A) (rp : 4 ≤ R)
    (u : sufficient d R X (A*N)) :
    (Matrix.of (fun i => row (p i))).det = 0 := by
  let H := D*E
  have hp : 0 < D*E := (s (0,0)).hp
  have v := nat_bound (Matrix.of (fun i => center c (rescale D E A (p i))))
    (budget G R X H A) (fun i => real_centered (s i) rp)
  rw [integral,card_index,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at v
  have e := Nat.mul_le_mul_right (A^(weightX d)) v
  rw [mul_assoc (count d).factorial,total] at e
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local_det t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have f := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)).trans e
  apply (not_lt_of_ge f)
  unfold H
  calc
    _ = (count d).factorial*R^(4*volume d)*X^(weightH d)*
        ((D*E)^(2*volume d)*G^(weightG d)*A^(2*volume d)) := by ring
    _ < (A*N)^(weightX d)*((D*E)^(2*volume d)*G^(weightG d)*A^(2*volume d)) :=
      Nat.mul_lt_mul_of_pos_right u (by positivity)
    _ = _ := by rw [mul_pow,mul_pow A];ring

theorem singular {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A) (rp : 4 ≤ R)
    (u : sufficient d R X (A*N)) : ShortKernel.singular S ((@row d) ∘ p) := by
  intro B r
  choose f hf he using r
  have e : B = Matrix.of fun i => row (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap rp u

end
end PairBound.Mesh

-- MeshBranch.lean
/-! Simultaneous lifting for a curve of arbitrary degree in the second variable. The marker is the Euler derivative y ∂F/∂y. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Polynomial
abbrev Curve (d : ℕ) := Fin (d+1) → ℤ[X]

def value (F : Curve d) (x y : ℤ) : ℤ :=
  ∑ i, (F i).eval x*y^i.val
def euler (F : Curve d) (x y : ℤ) : ℤ :=
  ∑ i, (F i).eval x*i.val*y^i.val

lemma mod_sum {ι : Type} [Fintype ι] {a : ℤ} {f g : ι → ℤ} (h : ∀ i, f i ≡ g i [ZMOD a]) :
    ∑ i, f i ≡ ∑ i, g i [ZMOD a] := by
  rw [Int.modEq_iff_dvd,← sum_sub_distrib]
  exact dvd_sum fun i _ => (h i).dvd

lemma euler_congr (F : Curve d) {x y z w a : ℤ}
    (h : x ≡ z [ZMOD a]) (g : y ≡ w [ZMOD a]) : euler F x y ≡ euler F z w [ZMOD a] :=
  mod_sum fun i => ((Lift.eval_congr (F i) h).mul_right _).mul (g.pow _)

lemma first (x y : ℤ) (j : ℕ) :
    (x-y)^2 ∣ y*(x^j-y^j)-(x-y)*(j:ℤ)*y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    convert dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_right ((x-y)^2) ((j:ℤ)*y^j)) using 1
    push_cast
    ring

lemma expand (F : Curve d) (x y z : ℤ) :
    (y-z)^2 ∣ z*(value F x y-value F x z)-(y-z)*euler F x z := by
  simp only [value,euler,← sum_sub_distrib,mul_sum]
  apply dvd_sum
  intro i _
  convert dvd_mul_of_dvd_right (first y z i.val) ((F i).eval x) using 1
  ring

def step (F : Curve d) (w : ℤ) (f : ℤ[X]) :=
  f - C w*f*(∑ j, F j*f^j.val)

variable {q a b : ℤ} {t : ℕ}

lemma advance (F : Curve d) {w x y : ℤ} (f : ℤ[X])
    (hx : x ≡ a [ZMOD q]) (hy : y ≡ b [ZMOD q]) (hf : f.eval x ≡ b [ZMOD q])
    (inv : w*euler F a b ≡ 1 [ZMOD q])
    (approx : f.eval x ≡ y [ZMOD q^t]) (sol : q^(t+1) ∣ value F x y) :
    (step F w f).eval x ≡ y [ZMOD q^(t+1)] := by
  let z := f.eval x
  have fact : q ∣ 1 - w*euler F x z :=
    ((Int.ModEq.mul_left w (euler_congr F hx hf)).trans inv).dvd
  have dv : q^(t+1) ∣ (y-z)*(1-w*euler F x z) := by
    rw [pow_succ]
    exact mul_dvd_mul approx.dvd fact
  have g : q^(t+1) ∣ (y-z)^2 := by
    rw [pow_succ,sq]
    exact mul_dvd_mul approx.dvd (hf.trans hy.symm).dvd
  have h := dvd_sub (dvd_add dv (dvd_mul_of_dvd_right sol (w*z)))
    (dvd_mul_of_dvd_right (g.trans (expand F x y z)) w)
  rw [Int.modEq_iff_dvd]
  convert h using 1
  simp only [step,value,z,eval_sub,eval_pow,eval_mul,eval_C,eval_finsetSum]
  ring

theorem branch (F : Curve d) (cop : IsCoprime q (euler F a b)) (t : ℕ) :
    ∃ f : ℤ[X], ∀ x y, x ≡ a [ZMOD q] → y ≡ b [ZMOD q] → q^t ∣ value F x y →
      f.eval x ≡ y [ZMOD q^t] ∧ f.eval x ≡ b [ZMOD q] := by
  obtain ⟨w,hw⟩ := Lift.inverse cop
  induction t with
  | zero =>
    refine ⟨C b,fun x y _ _ _ => ?_⟩
    simp [Int.modEq_iff_dvd]
  | succ t ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨step F w f,fun x y hx hy sol => ?_⟩
    obtain ⟨est,l⟩ := hf x y hx hy ((pow_dvd_pow q (by omega : t ≤ t+1)).trans sol)
    have e := advance F f hx hy l hw est sol
    exact ⟨e,(e.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero t))).trans hy⟩

end
end PairBound.Mesh

-- MeshRoots.lean
/-! Bound the number of residue classes using Vandermonde over the prime field. The same branch lemma can be used with other sets of points. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Polynomial
variable {ι : Type} {S T : Finset ι} {p t L : ℕ} {F : Curve d} {x y : ι → ℤ}

def smooth (F : Curve d) (p t : ℕ) (x y : ℤ) :=
  (p:ℤ)^t ∣ value F x y ∧ IsCoprime (p:ℤ) (euler F x y)

theorem image_bound (pr : p.Prime) (tp : 0 < t)
    (r : ∀ i ∈ S, smooth F p t (x i) (y i))
    (a : ∀ i ∈ S, ∀ j ∈ S, (x i:ZMod p) = x j) :
    (S.image (fun i => (y i:ZMod p))).card ≤ d := by
  let _ := Fact.mk pr
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  let c (i : Fin (d+1)) := (((F i).eval (x j):ℤ):ZMod p)
  let U := S.image (fun i => (y i:ZMod p))
  by_contra! h
  have big : d+1 ≤ U.card := h
  let f : Fin (d+1) → ZMod p := fun i => (U.equivFin.symm (Fin.castLE big i)).val
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (U.equivFin.symm.injective.comp (Fin.castLE_injective big))
  have z : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro k
    obtain ⟨i,hi,m⟩ := mem_image.mp (show f k ∈ U from
      (U.equivFin.symm (Fin.castLE big k)).property)
    rw [← m]
    have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((dvd_pow_self _ tp.ne').trans (r i hi).1)
    unfold value at g
    rw [Int.cast_sum] at g
    apply Eq.trans _ g
    apply sum_congr rfl
    intro l _
    rw [Int.cast_mul,Int.cast_pow]
    exact congrArg (fun u : ZMod p => u*(y i : ZMod p)^l.val)
      (Lift.cast_mod.mpr (Lift.eval_congr (F l) (Lift.cast_mod.mp (a j hj i hi))))
  have zero : (euler F (x j) (y j):ZMod p) = 0 := by
    rw [euler,Int.cast_sum]
    apply sum_eq_zero
    intro i _
    have m : (((F i).eval (x j):ℤ):ZMod p) = 0 := congrFun z i
    rw [Int.cast_mul,Int.cast_mul,m,zero_mul,zero_mul]
  have pv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp zero)
  have co := Int.isCoprime_iff_nat_coprime.mp (r j hj).2
  rw [Int.natAbs_natCast] at pv co
  exact pr.coprime_iff_not_dvd.mp co pv

def inChart (p t : ℕ) (a : ℤ) (f : ℤ[X]) (x y : ℤ) :=
  x ≡ a [ZMOD (p:ℤ)] ∧ f.eval x ≡ y [ZMOD (p:ℤ)^t]

theorem fibres (pr : p.Prime) (tp : 0 < t)
    (r : ∀ i ∈ S, smooth F p t (x i) (y i))
    (cheap : ∀ U ⊆ S, ∀ (a : ℤ) (f : ℤ[X]), (∀ i ∈ U, inChart p t a f (x i) (y i)) →
      U.card ≤ L) : S.card ≤ L*d*p := by
  let _ := Fact.mk pr
  let α (i : ι) := (x i : ZMod p)
  let β (i : ι) := (y i : ZMod p)
  apply (card_le_mul_card_image_of_maps_to (s:=S) (t:=univ) (f:=α)
    (fun i _ => mem_univ _) (L*d) ?_).trans
  · rw [card_univ,ZMod.card]
  intro a _
  let U := S.filter (fun i => α i = a)
  have small : U ⊆ S := filter_subset ..
  have same (i) (hi : i ∈ U) (j) (hj : j ∈ U) : α i = α j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have z : (U.image β).card ≤ d := image_bound pr tp (fun i hi => r i (small hi)) same
  apply (card_le_mul_card_image_of_maps_to (s:=U) (t:=U.image β) (f:=β)
    (fun i hi => mem_image_of_mem _ hi) L ?_).trans (Nat.mul_le_mul_left _ z)
  intro b _
  let V := U.filter (fun i => β i = b)
  have sm : V ⊆ U := filter_subset ..
  have st := sm.trans small
  change V.card ≤ L
  rcases V.eq_empty_or_nonempty with e|⟨j,hj⟩
  · simp [e]
  obtain ⟨f,g⟩ := branch F (r j (st hj)).2 t
  apply cheap V st (x j) f
  intro i hi
  have e := Lift.cast_mod.mp (same i (sm hi) j (sm hj))
  have b' := Lift.cast_mod.mp (show β i = β j from
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact ⟨e,(g _ _ e b' (r i (st hi)).1).1⟩

end
end PairBound.Mesh

-- MeshMoment.lean
/-! Successive Euler derivatives find a smooth equation at every nonvertical point, with no squarefree-factor assumption on the equation. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Binary
abbrev Form (d : ℕ) := Index d → ℤ

def moment (a : Fin (d+1) → ℤ) (k : ℕ) := ∑ j, a j*(j.val:ℤ)^k

theorem separate {a : Fin (d+1) → ℤ} (ne : a ≠ 0) (zero : moment a 0 = 0) :
    ∃ k : Fin d, moment a k.val = 0 ∧ moment a (k.val+1) ≠ 0 := by
  have some : ∃ n, n ≤ d ∧ moment a n ≠ 0 := by
    by_contra! z
    apply ne
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f:=fun j : Fin (d+1) => (j.val:ℤ))
    · exact fun i j e => Fin.ext (Int.ofNat_inj.mp e)
    intro i
    exact z i.val (Nat.le_of_lt_succ i.isLt)
  let m := Nat.find some
  have h : m ≤ d ∧ moment a m ≠ 0 := Nat.find_spec some
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e;exact h.2 (e.symm ▸ zero))
  refine ⟨⟨m-1,by omega⟩,?_,?_⟩
  · change moment a (m-1) = 0
    by_contra n
    have : m ≤ m-1 := Nat.find_min' some ⟨by omega,n⟩
    omega
  simpa only [Nat.sub_add_cancel mp] using (show moment a (m-1+1) ≠ 0 by
    rw [Nat.sub_add_cancel mp];exact h.2)

def coefficient (c : Form d) (j : Fin (d+1)) (v : Vec) : ℤ :=
  ∑ i : Fin (2*d+1), c (j,i)*v.1^i.val*v.2^(2*d-i.val)

def terms (c : Form d) (p : Point) (j : Fin (d+1)) :=
  coefficient c j (xy p)*p.r^j.val*p.s^(d-j.val)

lemma zero_moment (c : Form d) (p : Point) :
    moment (terms c p) 0 = ∑ z, row p z * c z := by
  rw [Fintype.sum_prod_type]
  unfold moment
  apply sum_congr rfl
  intro j _
  simp only [terms,coefficient,pow_zero,mul_one,sum_mul,row,xy]
  apply sum_congr rfl
  intro i _
  ring

lemma homogeneous (c : Form d) (j : Fin (d+1)) : Hom (2*d) (coefficient c j) := by
  have a (i : Fin (2*d+1)) :
      Hom (2*d) (fun v => c (j,i)*v.1^i.val*v.2^(2*d-i.val)) := by
    have t := ((Binary.fst.power i.val).scale (c (j,i))).mul (Binary.snd.power (2*d-i.val))
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at t
    exact t
  suffices b : ∀ S : Finset (Fin (2*d+1)), Hom (2*d) (fun v =>
      ∑ i ∈ S, c (j,i)*v.1^i.val*v.2^(2*d-i.val)) from b univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Binary.zero (2*d)
  | @insert i s h ih => simpa [sum_insert h] using (a i).add ih

lemma nonzero_coeff {c : Form d} (ne : c ≠ 0) :
    ∃ j v, coefficient c j v ≠ 0 := by
  by_contra! zero
  apply ne
  funext z
  have e : (fun i => c (z.1,i)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f:=fun i : Fin (2*d+1) => (i.val:ℤ))
    · exact fun i j h => Fin.ext (Int.ofNat_inj.mp h)
    intro i
    simpa [coefficient] using zero z.1 ((i.val:ℤ),1)
  exact congrFun e z.2

lemma exception {ι : Type} {p : ι → Point} {S : Finset ι} {R J : ℕ} {h : ℤ}
    (pos : Positions p S J) (hn : h ≠ 0) (small : h.natAbs.divisors.card ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h)
    (rp : ∀ i ∈ S, 0 < (p i).r) (sp : ∀ i ∈ S, 0 < (p i).s)
    {c : Form d} (ne : c ≠ 0) (all : ∀ i ∈ S, terms c (p i) = 0) :
    S.card ≤ 2*d*R := by
  obtain ⟨j,g⟩ := nonzero_coeff ne
  apply directions pos hn small eq (homogeneous c j) g
  intro i hi
  by_contra v
  exact mul_ne_zero (mul_ne_zero v (pow_ne_zero j.val (rp i hi).ne'))
    (pow_ne_zero (d-j.val) (sp i hi).ne') (congrFun (all i hi) j)

end
end PairBound.Mesh

-- MeshTransfer.lean
/-! Pass from the homogeneous equation to an integral polynomial in two affine slopes, at a prime chosen separately for each point. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Polynomial
variable {c : Form d} {k : ℕ} {x y q : ℤ} {w : Point}

def poly (c : Form d) (j : Fin (d+1)) : ℤ[X] :=
  ∑ i : Fin (2*d+1), C (c (j,i))*X^i.val

def curve (c : Form d) (k : ℕ) : Curve d := fun j => poly c j*C ((j.val:ℤ)^k)

lemma coeff_transfer (u : w.u ≡ w.v*x [ZMOD q]) (j : Fin (d+1)) :
    coefficient c j (xy w) ≡ w.v^(2*d)*(poly c j).eval x [ZMOD q] := by
  rw [poly,eval_finsetSum,mul_sum]
  apply mod_sum
  intro i
  simp only [xy,eval_mul,eval_pow,eval_X,eval_C]
  apply (((u.pow i.val).mul_left _).mul_right _).trans
  rw [mul_pow,show w.v^(2*d) = w.v^i.val*w.v^(2*d-i.val) by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]]
  rw [Int.modEq_iff_dvd]
  convert dvd_zero q using 1
  ring

lemma transfer (u : w.u ≡ w.v*x [ZMOD q]) (v : w.r ≡ w.s*y [ZMOD q]) :
    moment (terms c w) k ≡ w.v^(2*d)*w.s^d*value (curve c k) x y [ZMOD q] := by
  rw [value,mul_sum]
  apply mod_sum
  intro j
  simp only [terms,curve,eval_mul,eval_C]
  apply ((((coeff_transfer (c:=c) u j).mul (v.pow j.val)).mul_right _).mul_right _).trans
  rw [mul_pow,show w.s^d = w.s^j.val*w.s^(d-j.val) by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]]
  rw [Int.modEq_iff_dvd]
  convert dvd_zero q using 1
  ring

lemma diff (c : Form d) (k : ℕ) (x y : ℤ) :
    value (curve c (k+1)) x y = euler (curve c k) x y := by
  unfold value euler
  apply sum_congr rfl
  intro j _
  simp only [curve,eval_mul,eval_C,pow_succ,mul_assoc]

lemma point {p : ℕ} (pr : p.Prime) (eq : moment (terms c w) k = 0)
    (avoid : ¬p ∣ (w.v*w.s*moment (terms c w) (k+1)).natAbs) :
    ∃ x y : ℤ, w.u ≡ w.v*x [ZMOD (p:ℤ)^15] ∧ w.r ≡ w.s*y [ZMOD (p:ℤ)^15] ∧
      smooth (curve c k) p 15 x y := by
  rw [Int.natAbs_mul,Int.natAbs_mul] at avoid
  have cv : IsCoprime (p:ℤ) w.v := Lift.cop pr (fun z => avoid
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _))
  have cs : IsCoprime (p:ℤ) w.s := Lift.cop pr (fun z => avoid
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z _) _))
  obtain ⟨x,u⟩ := Lift.slope_rep (u:=w.u) (t:=15) cv
  obtain ⟨y,v⟩ := Lift.slope_rep (u:=w.r) (t:=15) cs
  have a := transfer (c:=c) (k:=k) u v
  have b := transfer (c:=c) (k:=k+1) u v
  rw [diff] at b
  refine ⟨x,y,u,v,?_,Lift.cop pr ?_⟩
  · rw [eq] at a
    exact ((cv.pow_right.mul_right cs.pow_right).pow_left).dvd_of_dvd_mul_left
      (Int.modEq_zero_iff_dvd.mp a.symm)
  intro bad
  have dv : (p:ℤ) ∣ euler (curve c k) x y :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using bad)
  have z := (b.of_dvd (dvd_pow_self _ (by decide : 15 ≠ 0))).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv _))
  have f := Int.natAbs_dvd_natAbs.mpr (Int.modEq_zero_iff_dvd.mp z)
  rw [Int.natAbs_natCast] at f
  exact avoid (dvd_mul_of_dvd_right f _)

theorem fixed_prime {ι : Type} {w : ι → Point} {S T : Finset ι} {p L : ℕ}
    (m : Lift.cheap w S p L) (pr : p.Prime) (sub : T ⊆ S)
    (good : ∀ i ∈ T, moment (terms c (w i)) k = 0 ∧
      ¬p ∣ ((w i).v*(w i).s*moment (terms c (w i)) (k+1)).natAbs) :
    T.card ≤ L*d*p := by
  choose! a b u v r using fun i hi => point pr (good i hi).1 (good i hi).2
  apply fibres pr (by decide : 0 < 15) r
  intro U s z f g
  apply m U (s.trans sub) z f
  intro i hi
  exact ⟨a i,(g i hi).1,u i (s hi),(v i (s hi)).trans ((g i hi).2.symm.mul_left _)⟩

end
end PairBound.Mesh

-- MeshHeight.lean
/-! The selected marker is a nonzero integer of polynomial size, uniformly in the chosen bin. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

variable {Y k R J Z H : ℕ} {p : Point} {c : Form d}

lemma row_bound (s : ∀ j, (row6 p j).natAbs ≤ Y) (z : Index d) :
    (row p z).natAbs ≤ Y^d := by
  rw [← (word_ok z).1,← from_word,mag_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => s (word z i))).trans_eq
  simp

def sizeFactor (d : ℕ) := count d*(count d).factorial*d^d
def height (d Y : ℕ) := sizeFactor d*Y^(volume d+d+2)
def bounded (c : Form d) (Y : ℕ) := ∀ z, (c z).natAbs ≤ (count d).factorial*Y^(volume d)

lemma mag_sum {ι : Type} [Fintype ι] (f : ι → ℤ) (B : ℕ) (a : ∀ i, (f i).natAbs ≤ B) :
    (∑ i, f i).natAbs ≤ Fintype.card ι*B := by
  have b : |∑ i, f i| ≤ (Fintype.card ι:ℤ)*B := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (B:ℤ)) ?_).trans_eq
    · simp
    intro i _
    rw [← Int.natCast_natAbs]
    exact_mod_cast a i
  rw [← Int.natCast_natAbs] at b
  exact_mod_cast b

lemma as_sum (c : Form d) (p : Point) (k : ℕ) :
    moment (terms c p) k = ∑ z, row p z * c z * (z.1.val:ℤ)^k := by
  rw [Fintype.sum_prod_type]
  unfold moment
  apply sum_congr rfl
  intro j _
  simp only [terms,coefficient,sum_mul,row,xy]
  apply sum_congr rfl
  intro i _
  ring

theorem height_bound (s : ∀ j, (row6 p j).natAbs ≤ Y) (vp : 0 < p.v) (sp : 0 < p.s)
    (b : bounded c Y) (l : k < d) :
    (p.v*p.s*moment (terms c p) (k+1)).natAbs ≤ height d Y := by
  obtain ⟨_,v,_,r⟩ := Lift.coordinates s vp sp
  rw [Int.natAbs_mul,Int.natAbs_mul,as_sum]
  have h (z : Index d) : (row p z*c z*(z.1.val:ℤ)^(k+1)).natAbs ≤
      Y^d*((count d).factorial*Y^(volume d))*d^d := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul (row_bound s z) (b z))
      ((Nat.pow_le_pow_left (Nat.le_of_lt_succ z.1.isLt) _).trans
        (Nat.pow_le_pow_right (by omega) l))
  apply (Nat.mul_le_mul (Nat.mul_le_mul v r) (mag_sum _ _ h)).trans_eq
  rw [card_index,height,sizeFactor,pow_add,pow_add]
  ring

variable {ι : Type} {w : ι → Point} {S : Finset ι} {h : ℤ}

theorem extract (b : BudgetAt R J Z Y H) (a : Data w S H J Z Y h)
    (sing : ShortKernel.singular S ((@row d) ∘ w)) :
    ∃ c : Form d, c ≠ 0 ∧ bounded c Y ∧ ∀ i ∈ S, moment (terms c (w i)) 0 = 0 := by
  obtain ⟨v,ne,sm,l⟩ := ShortKernel.short (one_le_pow₀ b.yp)
    (fun i hi => row_bound (d:=d) (a.small6 i hi)) sing
  refine ⟨v,ne,?_,fun i hi => (zero_moment v _).trans (l i hi)⟩
  simpa only [card_index,← pow_mul,volume,bounded] using sm

end
end PairBound.Mesh

-- MeshBin.lean
/-! Bound the entire bin. The auxiliary prime is allowed to depend on the point, and the derivative order is at most d−1. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

variable {ι : Type} {w : ι → Point} {S T : Finset ι} {R J Z Y A G H : ℕ} {h : ℤ}

structure Ready (d R Y A G : ℕ) : Prop where
  dp : 0 < d
  ds : 4*d^2 ≤ R
  ap : 0 < A
  gp : 0 < G
  primes : ∃ t : ℕ, height d Y*G ≤ A^t ∧ 2^(t+1) ≤ R

lemma regular_count (prep : Ready d R Y A G)
    (k : ∀ p : ℕ, p.Prime → A < p → ¬p ∣ G → Lift.cheap w S p (R^14)) (a : Data w S H J Z Y h)
    (sub : T ⊆ S) {c : Form d} (b : bounded c Y)
    (reg : ∀ i ∈ T, terms c (w i) ≠ 0) (eq : ∀ i ∈ T, moment (terms c (w i)) 0 = 0) :
    T.card ≤ d^2*R^16*A := by
  obtain ⟨ap,gp,t,size,lt⟩ : 0 < A ∧ 0 < G ∧ ∃ t : ℕ, height d Y*G ≤ A^t ∧ 2^(t+1) ≤ R :=
    ⟨prep.ap,prep.gp,prep.primes⟩
  obtain ⟨P,pc,pr,avoid⟩ := Lift.menu ap t
  let _ : NeZero d := ⟨prep.dp.ne'⟩
  have ok (i) (hi : i ∈ T) : ∃ z : ℕ × Fin d, z ∈ P.filter (fun p => ¬p ∣ G) ×ˢ univ ∧
      moment (terms c (w i)) z.2.val = 0 ∧
      ¬z.1 ∣ ((w i).v*(w i).s*moment (terms c (w i)) (z.2.val+1)).natAbs := by
    have vp := a.vp i (sub hi)
    have sp := a.sp i (sub hi)
    obtain ⟨e,m,ne⟩ := separate (reg i hi) (eq i hi)
    have pos := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero vp.ne' sp.ne') ne)
    obtain ⟨p,hp,dv⟩ := avoid _ (Nat.mul_pos pos gp)
      ((Nat.mul_le_mul_right _ (height_bound (a.small6 i (sub hi)) vp sp b e.isLt)).trans size)
    exact ⟨(p,e),mem_product.mpr ⟨mem_filter.mpr ⟨hp,fun v => dv (dvd_mul_of_dvd_right v _)⟩,
      mem_univ _⟩,m,fun v => dv (dvd_mul_of_dvd_left v _)⟩
  choose! key m r dv using ok
  apply (card_le_mul_card_image_of_maps_to m (R^14*d*(R*A)) ?_).trans
  · have lc : (P.filter (fun p => ¬p ∣ G)).card ≤ R := (card_filter_le ..).trans
      (pc.trans ((Nat.lt_two_pow_self (n:=t+1)).le.trans lt))
    rw [card_product,card_univ,Fintype.card_fin]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d lc)).trans
    exact le_of_eq (by ring)
  intro z hz
  obtain ⟨p,lo,up⟩ := pr z.1 (mem_filter.mp (mem_product.mp hz).1).1
  let U := T.filter (fun i => key i = z)
  have su : U ⊆ T := filter_subset ..
  apply le_trans _ (Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_right _ lt)))
  apply fixed_prime (k:=z.2.val) (c:=c) (k z.1 p lo (mem_filter.mp (mem_product.mp hz).1).2)
    p (su.trans sub)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact ⟨r i (su hi),dv i (su hi)⟩

theorem bin (prep : Ready d R Y A G)
    (k : ∀ p : ℕ, p.Prime → A < p → ¬p ∣ G → Lift.cheap w S p (R^14)) (b : BudgetAt R J Z Y H)
    (a : Data w S H J Z Y h) (sing : ShortKernel.singular S ((@row d) ∘ w)) :
    S.card ≤ R^17*A := by
  obtain ⟨c,ne,bd,eq⟩ := extract b a sing
  let T := S.filter (fun i => terms c (w i) ≠ 0)
  let U := S.filter (fun i => ¬terms c (w i) ≠ 0)
  have sub : T ⊆ S := filter_subset ..
  have su : U ⊆ S := filter_subset ..
  have reg : T.card ≤ d^2*R^16*A := regular_count prep k a sub bd
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => eq i (sub hi))
  have sing : U.card ≤ 2*d*R := exception (a.sub su).toPositions a.hn
    (b.tau _ (Int.natAbs_ne_zero.mpr a.hn) (a.hr.trans b.max_shift))
    (a.sub su).eq (a.sub su).rp (a.sub su).sp ne
    (fun _ hi => Classical.byContradiction (mem_filter.mp hi).2)
  have left : R ≤ R^16*A := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ prep.ap)
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => terms c (w i) ≠ 0)]
  apply (Nat.add_le_add reg sing).trans
  calc
    _ ≤ d^2*(R^16*A)+2*d^2*(R^16*A) := by
      rw [mul_assoc (d^2)]
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.le_self_pow (by decide) _)) left) _
    _ ≤ R*(R^16*A) := by
      rw [← add_mul]
      have := prep.ds
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end
end PairBound.Mesh

-- MeshDiv.lean
/-! A global divisibility condition for the entire cube of the intercept. It uses both points on a pure quartic line. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed

variable {x y : Point} {D E R X W N g : ℕ} {a b t k u h : ℤ}

lemma cubes {f m z t : ℤ} (dv : t ∣ f+2*z) (j : t^3 ∣ m*f) : t^3 ∣ 8*m*z^3 := by
  have e : 8*m*z^3 = m*(f+2*z)^3 - m*f*(f^2+6*f*z+12*z^2) := by ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dv 3) _) (dvd_mul_of_dvd_left j _)

lemma reduce (l : b*x.u-a*x.v = t) (e : eqn false x = h) :
    ∃ m : ℤ, x.v*m ≡ b^2*h [ZMOD t] := by
  refine ⟨x.v*(a^2*x.s-b^2*x.r),?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨(b*x.u+a*x.v)*x.s,?_⟩
  rw [← l,← e]
  simp only [eqn,Bool.false_eq_true,ite_false]
  ring

lemma clip_mod {v w z m n : ℤ} (s : v*m ≡ z [ZMOD t]) (r : w*n ≡ z [ZMOD t]) :
    t ∣ (t*(v+w)-2*a*v*w)*(m*n)+2*(a*z^2) := by
  have e := dvd_mul_of_dvd_right (s.mul r).dvd (2*a)
  convert dvd_add (dvd_mul_right t ((v+w)*(m*n))) e using 1
  ring

lemma global_cube (q : Link D E R X W N g x y a b t k u)
    (ex : eqn false x = h) (ey : eqn false y = h)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v) :
    t.natAbs^3 ∣ 8*h.natAbs*k.natAbs*(h.natAbs^2*(a*b).natAbs^5)^3 := by
  let L := t*(x.v+y.v)-2*a*x.v*y.v
  have e : t^3*pairDiff x.s y.s x.v y.v = h*k*b^3*L := by
    rw [l,divided,← q.bk];unfold L;ring
  obtain ⟨m,s⟩ := reduce q.l ex
  obtain ⟨n,r⟩ := reduce q.m ey
  have v := cubes (clip_mod (a:=a) s r) (m:=h*k*b^3) (by
    rw [← mul_assoc,← e];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have z : t^3 ∣ 8*h*k*(h^2*(a*b)^5)^3 := by
    convert dvd_mul_of_dvd_left v (a^12) using 1
    ring
  simpa only [Int.natAbs_mul,Int.natAbs_pow,show (8:ℤ).natAbs = 8 by decide] using
    Int.natAbs_dvd_natAbs.mpr z

lemma local_cube (q : Link D E R X W N g x y a b t k u)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v) :
    g^3 ∣ 8*h.natAbs*k.natAbs := by
  have d : (g:ℤ) ∣ t := ⟨u,q.et⟩
  let L := t*(x.v+y.v)-2*a*x.v*y.v
  have e : t^3*pairDiff x.s y.s x.v y.v = h*k*b^3*L := by
    rw [l,divided,← q.bk];unfold L;ring
  have p := recover ((q.ua.mul_right q.ux.snd).mul_right q.uy.snd) (P:=h*k*b^3) (L:=L)
    (by unfold L; rw [← mul_assoc 2,← mul_assoc 2,sub_add_cancel];exact dvd_mul_of_dvd_left d _)
    (by rw [← e];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
  rw [← mul_assoc,← mul_assoc] at p
  have v := (q.ub.pow_left.pow_right).dvd_of_dvd_mul_right p
  simpa only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,show (8:ℤ).natAbs = 8 by decide]
    using Int.natAbs_dvd_natAbs.mpr v

end
end PairBound.Mesh

-- MeshResidual.lean
/-! Only the part of u shared with a polynomial in the direction and shift enters the real bound. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed

lemma reduce_cube {U C g P : ℕ} (gp : 0 < g) (cp : 0 < C) (pp : 0 < P)
    (a : (g*U)^3 ∣ P*C^3) (b : g^3 ∣ P) :
    (g*U)^3 ≤ P*(U.gcd C)^3 := by
  let d := U.gcd C
  have dp : 0 < d := Nat.gcd_pos_of_pos_right U cp
  have u : U/d*d = U := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have v : C/d*d = C := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cop : Nat.Coprime (U/d) (C/d) := Nat.coprime_div_gcd_div_gcd dp
  obtain ⟨m,e⟩ := b
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at e;omega)
  have r : (U/d)^3 ∣ m*(C/d)^3 := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < g^3*d^3 by positivity)
    convert a using 1
    · rw [mul_right_comm, mul_assoc,← mul_pow,u,mul_pow]
    · rw [e]
      calc
        _ = g^3*m*(C/d*d)^3 := by ring
        _ = _ := by rw [v]
  have z := (cop.pow 3 3).dvd_of_dvd_mul_right r
  calc
    _ = g^3*(U/d)^3*d^3 := by rw [mul_assoc,← mul_pow,u,mul_pow]
    _ ≤ g^3*m*d^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd mp z))
    _ = _ := by rw [← e]

def charge (h : ℤ) (m : ℕ) := h.natAbs^2*m^5

variable {x y : Point} {D E R X W N g : ℕ} {a b t k u h : ℤ}

theorem refined (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (ex : eqn false x = h) (ey : eqn false y = h)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v) :
    t.natAbs^3 ≤ 8*h.natAbs*k.natAbs*(u.natAbs.gcd (charge h (a*b).natAbs))^3 := by
  have a1 := global_cube q ex ey l
  have a2 := local_cube q l
  have hp := Int.natAbs_pos.mpr hn
  have kp := Int.natAbs_pos.mpr q.kn
  have mp := Int.natAbs_pos.mpr (mul_ne_zero q.dir.an q.dir.bn)
  have gp : 0 < g := Nat.pos_of_ne_zero (by
    intro e;have j := q.et;rw [e,Int.natCast_zero,zero_mul] at j;exact q.tn j)
  rw [q.et,Int.natAbs_mul,Int.natAbs_natCast] at a1 ⊢
  exact reduce_cube gp (by unfold charge;positivity) (by positivity) a1 a2

end
end PairBound.Mesh

-- MeshSize.lean
/-! Repeat the real quartic argument with the smaller effective intercept. -/
namespace PairBound.Mesh
open Mixed Twins
variable {x y : Point} {D E R X W N g Z : ℕ} {a b t k u h : ℤ}

lemma refined_size {B : ℕ} (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v)
    (m : (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u)
    (ex : eqn false x = h) (ey : eqn false y = h)
    (sm : u.natAbs.gcd (charge h (a*b).natAbs) ≤ B)
    (cost : R^14*B^3*X ≤ Z^2*(D*E)) : (a*b).natAbs ≤ Z := by
  have ct := (refined q hn ex ey l).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm 3))
  have d : Mixed.Scale D R x.u y.u := ⟨q.rx.up,q.ry.up,q.rx.du,q.ry.du,q.rx.ud,q.ry.ud⟩
  have e : Mixed.Scale E R x.v y.v := ⟨q.rx.vp,q.ry.vp,q.rx.ev,q.ry.ev,q.rx.ve,q.ry.ve⟩
  have ba := quartic_leg hn q.kn ct q.rx.ds q.ry.ds e (b:=b)
    (f:=bracket (b*x.u) (a*x.v) x.v y.v)
    (by rw [l,divided,← q.bk,← q.l];unfold bracket;ring)
  have ab := quartic_leg (neg_ne_zero.mpr hn) q.kn (t:=-t) (W:=B)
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
  have s {Y : ℕ} (j : Y^4*(D*E) ≤ R^11*(16*R^2*B^3*X*(D*E)^2)) :
      Y^4 ≤ (Z*(D*E))^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
    apply j.trans
    calc
      _ ≤ R^11*(R*R^2*B^3*X*(D*E)^2) := by gcongr
      _ = R^14*B^3*X*(D*E)^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ cost).trans_eq (by ring)
  have i := quartic_trap rp lo hi' d e ba ab
  have j := quartic_trap rp lo' hi e d ab ba
  rw [mul_comm E D] at j
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
  rw [Int.natAbs_mul]
  convert Mixed.product (Z:=Z*(D*E)) (by decide : 0 < 4) (s j) (s i) (by exact le_of_eq (by ring)) using 1
  ring

end PairBound.Mesh

-- MeshPrune.lean
/-! Split according to the part of the residual intercept supported on the direction polynomial. A large gcd costs few possible quotients. -/
namespace PairBound.Mesh
open Finset Twins Matrix
open scoped Classical
noncomputable section

variable {d : ℕ}

open Mixed Binary
variable {D E R X W N V Z B C g m : ℕ} {h t u : ℤ}

def extra (h : ℤ) (N C m : ℕ) : Finset ℤ :=
  ((charge h m).divisors ×ˢ intercept N C m).image (fun z => (z.1:ℤ)*z.2)

lemma extra_card (one : (charge h m).divisors.card ≤ R) (two : N.divisors.card ≤ R) :
    (extra h N C m).card ≤ R*(R*(2*C+1)) := by
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul one (intercept_card two)

lemma extra_mem (np : 0 < N) (gn : g ∣ N) (e : t = g*u) (cp : 0 < charge h m)
    (gt : B < u.natAbs.gcd (charge h m)) (tw : u.natAbs ≤ B*C) :
    t ∈ extra h N C m := by
  let r := u.natAbs.gcd (charge h m)
  have dp : 0 < r := Nat.gcd_pos_of_pos_right _ cp
  have dv : (r:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp
    (by rw [Int.natAbs_natCast];exact Nat.gcd_dvd_left ..)
  obtain ⟨z,hz⟩ := dv
  have l : z.natAbs ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [hz,Int.natAbs_mul,Int.natAbs_natCast] at tw
    exact tw.trans (Nat.mul_le_mul_right _ gt.le)
  refine mem_image.mpr ⟨(r,g*z),mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right ..,cp.ne'⟩,?_⟩,?_⟩
  · exact mem_image.mpr ⟨(g,z),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨gn,np.ne'⟩,
      mem_Icc.mpr (by dsimp;omega)⟩,rfl⟩
  dsimp
  rw [e,hz]
  ring

structure Cut (D E R X W B C V Z : ℕ) : Prop where
  prod : W ≤ B*C
  small : R^14*B^3*X ≤ V^2*(D*E)
  large : R^14*W^3*X ≤ Z^2*(D*E)

def free (p : Point) (D E R V Z N W C : ℕ) (h : ℤ) :=
  ¬ Bad p D E R V (intercept N W) ∧ ¬ Bad p D E R Z (extra h N C)

variable {ι : Type} {p : ι → Point} {S : Finset ι}

theorem prune (r : Mixed.Close p S D E R X W N) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (cost : Cut D E R X W B C V Z)
    (clean : ∀ i ∈ S, free (p i) D E R V Z N W C h) : regular4 p S := by
  intro f g U us m K kn pure T tu lev
  by_contra! many
  obtain ⟨i,hi,j,hj,a,b,t,g,v,w,q,e⟩ := Mixed.pure_link r (tu.trans us) (by decide : 0 < 4) kn pure lev many
  have ex := eq i (us (tu hi))
  have ey := eq j (us (tu hj))
  obtain ⟨l,u⟩ := quartic_pair q.tn kn e (m i (tu hi)) (m j (tu hj))
    ex ey (lev i hi) (lev j hj) q.l q.m
  have cl := clean i (us (tu hi))
  by_cases small : w.natAbs.gcd (charge h (a*b).natAbs) ≤ B
  · apply cl.1
    refine ⟨a,b,t,q.dir,refined_size q hn rp dp ep l u ex ey small cost.small,?_,q.l⟩
    refine mem_image.mpr ⟨(g,w),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨q.gn,r.np.ne'⟩,mem_Icc.mpr ?_⟩,q.et.symm⟩
    have := q.tw
    omega
  apply cl.2
  refine ⟨a,b,t,q.dir,q.quartic_product hn rp dp ep l u cost.large,?_,q.l⟩
  apply extra_mem r.np q.gn q.et _ (lt_of_not_ge small) (q.tw.trans cost.prod)
  have := Int.natAbs_pos.mpr hn
  have := Int.natAbs_pos.mpr (mul_ne_zero q.dir.an q.dir.bn)
  unfold charge
  positivity

end
end PairBound.Mesh

-- MeshBins.lean
/-! Refine the original modular and real cells by lifted branches at an auxiliary prime outside the shift. -/
namespace PairBound.Mesh
open Twins Mixed Lift Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z A W N G U V : ℕ} {h : ℤ}

variable {P n' B C F : ℕ}

theorem binned (prep : Mesh.Ready n' R Y P G) (sing : sufficient n' R X M) (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Split R D E X A N G M W U)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : four R D E X M P ∨
      (six R X M P ∧ Cut D E R X W B C V F ∧ ∀ i ∈ S, free (p i) D E R V F N W C h)) :
    S.card ≤ R^17*P*(M*R+N) := by
  have z (i) (hi : i ∈ S) := local_center l.np (un i hi)
  choose! idx cnt dv using z
  let key (i) := (Mixed.cell D E A (p i),idx i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have bp : 16 ≤ R := le_trans (by decide) b.large
  have n (i) (hi : i ∈ S) := Mixed.narrow (ar i hi) rp (Nat.mul_pos l.dp l.ep)
    l.low l.high (a.eq i hi) hr
  have m (i) (hi : i ∈ S) : key i ∈ range (A*R+1) ×ˢ range N := by
    have e := (n i hi).l
    rw [Int.natAbs_natCast] at e
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (cnt i hi)⟩
  apply (card_le_mul_card_image_of_maps_to m (R^17*P) ?_).trans_eq
  · rw [card_product,card_range,card_range,← l.prod];ring
  rintro ⟨c,f⟩ _
  let T := S.filter (fun i => key i = (c,f))
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have eq (i) (hi : i ∈ T) : Mixed.cell D E A (p i) = c ∧ idx i = f :=
    Prod.mk.inj (mem_filter.mp hi).2
  have nr (i) (hi : i ∈ T) : Mixed.Narrow G R X (D*E) A c (rescale D E A (p i)) := by
    rw [← (eq i hi).1]
    exact n i (sub hi)
  have nt (i) (hi : i ∈ T) : Pad G N f (p i) := by
    rw [← (eq i hi).2]
    exact pad l.div l.sqr (d.eq i hi) div (un i (sub hi)) (dv i (sub hi))
  have sw : 2*R^2*(D*E) ≤ A*(N*W) := by rw [← mul_assoc A,l.prod];exact l.size
  rw [← l.prod] at mode sing
  apply Mesh.bin prep _ b d (Mesh.singular nr nt l.gp l.ap (by omega) sing)
  intro q pr ql av V' sv a' g hq
  have cq := Lift.cop (z:=(G:ℤ)) pr (by simpa using av)
  have sub' := sv.trans sub
  have g' := d.sub sv
  have nv (i) (hi : i ∈ V') := nr i (sv hi)
  have nw (i) (hi : i ∈ V') := nt i (sv hi)
  have close : Mixed.Close p V' D E R X W N :=
    ⟨g'.one,fun i hi => ar i (sub' hi),l.np,fun i hi => un i (sub' hi),
      fun i hi j hj => pad_cross (nw i hi) (nw j hj),
      fun i hi j hj => Mixed.close_cross (nv i hi) (nv j hj) sw l.ap,l.td,l.te⟩
  have reg := Mixed.prune3 close a.hn bp l.dp l.ep g'.eq l.cubic (fun i hi => good i (sub' hi))
  rcases mode with u|⟨u,cost,clean⟩
  · have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 6))
    exact (linear_count b g' reg (Blend.singular4 nv nw l.gp l.ap v cq hq)).trans
      (Nat.pow_le_pow_right rp (by decide))
  have v := lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ql.le 15))
  exact quadratic_count b g' reg (Mesh.prune close a.hn bp l.dp l.ep g'.eq cost
    (fun i hi => clean i (sub' hi))) (Blend.singular6 nv nw l.gp l.ap v cq hq)

end PairBound.Mesh

-- MeshMiddle.lean
/-! Global cost with a lifted auxiliary equation.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Mesh
open Twins Mixed Lift Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A N G : ℕ}
variable {W U V L B C F n' : ℕ}

structure Costs (n' R Z D E X A N G M W U V F B C L P : ℕ) : Prop extends Split R D E X A N G M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*X^2*U ≤ Z
  cap4 : V ≤ Z
  cap5 : F ≤ Z
  cap6 : X^2*F^5 ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  big : sufficient n' R X M
  bins : R^17*P*(M*R+N) ≤ L
  mode : four R D E X M P ∨ (six R X M P ∧
    Cut D E R X W B C V F ∧ price R D E V (R*(2*W+1)) ≤ L^2 ∧
    price R D E F (R*(R*(2*C+1))) ≤ L^2)

theorem middle {Q : ℕ} (prep : Mesh.Ready n' R Y Q G) (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Mesh.Costs n' R Z D E X A N G M W U V F B C L Q) :
    S.card ≤ 4*L := by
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
  suffices w : T.card ≤ 3*L by
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact (Nat.add_le_add bad3 w).trans_eq (by omega)
  rcases c.mode with z|⟨z,u,pr,pr'⟩
  · have e := Mesh.binned (V:=V) (F:=F) (B:=B) (C:=C) prep c.big b d (fun i hi => ar i (sub hi)) c.toSplit div hr (fun i hi => un i (sub hi)) good (.inl z)
    exact (e.trans c.bins).trans (by omega)
  let Q (i) := Bad (p i) D E R V (intercept N W)
  have bad4 : (T.filter Q).card ≤ L := by
    apply bad_cost (tt:=intercept N W) b.toLimits d.one (fun i hi => ar i (sub hi))
      c.cap c.cap4 _ pr
    intro m _
    have nx : N ≤ X := (Nat.le_of_dvd c.gp c.div).trans
      ((Nat.le_mul_of_pos_right _ c.ap).trans c.low)
    exact intercept_card (b.tau _ c.np.ne' (nx.trans b.max_shift))

  let T' := T.filter (fun i => ¬Q i)
  have tsub : T' ⊆ T := filter_subset ..
  let e := d.sub tsub
  let Q' (i) := Bad (p i) D E R F (extra h N C)
  have bad5 : (T'.filter Q').card ≤ L := by
    apply bad_cost (tt:=extra h N C) b.toLimits e.one (fun i hi => ar i (sub (tsub hi)))
      c.cap c.cap5 _ pr'
    intro m hm
    have nx : N ≤ X := (Nat.le_of_dvd c.gp c.div).trans
      ((Nat.le_mul_of_pos_right _ c.ap).trans c.low)
    apply extra_card _ (b.tau _ c.np.ne' (nx.trans b.max_shift))
    have mp : 0 < m := (mem_Icc.mp hm).1
    have hp := Int.natAbs_pos.mpr a.hn
    exact b.tau _ (by unfold charge;positivity) ((Nat.mul_le_mul (Nat.pow_le_pow_left a.hr 2)
      (Nat.pow_le_pow_left (mem_Icc.mp hm).2 5)).trans c.cap6)
  let U' := T'.filter (fun i => ¬Q' i)
  have ss : U' ⊆ T' := filter_subset ..
  have su := ss.trans tsub
  have ok : U'.card ≤ L :=
    (Mesh.binned prep c.big b (e.sub ss) (fun i hi => ar i (sub (su hi))) c.toSplit
      div hr (fun i hi => un i (sub (su hi))) (fun i hi => good i (su hi))
      (.inr ⟨z,u,fun _ h => ⟨(mem_filter.mp (ss h)).2,(mem_filter.mp h).2⟩⟩)).trans c.bins
  have left : T'.card ≤ 2*L := by
    rw [← card_filter_add_card_filter_not (s:=T') Q',two_mul]
    exact Nat.add_le_add bad5 ok
  rw [← card_filter_add_card_filter_not (s:=T) Q]
  exact (Nat.add_le_add bad4 left).trans_eq (by omega)

end PairBound.Mesh

-- MeshScales.lean
/-! Power bookkeeping for the middle rectangles. Here R grows slowly,
X = R^(2730k), M = R^(1470k+40), and D E = R^(i+m). -/
namespace PairBound.Mesh
open Twins Binary Finset Lift
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}

lemma split_sizes (rp : 32 ≤ R) (kp : 1 ≤ k) (a : i ≤ 1365*k) (b : m ≤ 1365*k)
    (lo : 1512*k ≤ i+m) :
    Twins.Partition R (R^i) (R^m) (R^(2730*k)) (R^(1470*k+40)) (R^(i+m-1470*k)) (R^(i+m-1120*k+8)) := by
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

lemma det4_sizes (rp : 5760 ≤ R) (lo : 1764*k ≤ i+m) :
    four R (R^i) (R^m) (R^(2730*k)) (R^(1470*k+40)) (R^(42*k)) := by
  unfold four
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 192 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma det6_sizes (rp : 5760 ≤ R) :
    six R (R^(2730*k)) (R^(1470*k+40)) (R^(42*k)) := by
  unfold six
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using rp : 5760 ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)


lemma exponent (kp : 1 ≤ k) :
    1+4*volume (7*k)+2730*k*weightH (7*k) < (1470*k+40)*weightX (7*k) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=6)
  rw [mul_add,mul_left_comm 6 (2730*k),wh,mul_left_comm 6 (1470*k+40),wx]
  unfold volume count
  ring_nf
  omega

theorem det_sizes (rp : 5760 ≤ R) (kp : 1 ≤ k) (f : (count (7*k)).factorial ≤ R) :
    sufficient (7*k) R (R^(2730*k)) (R^(1470*k+40)) := by
  unfold sufficient
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using f :
    (count (7*k)).factorial ≤ R^1))).trans_lt
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (exponent kp)

end PairBound.Mesh

-- MeshResolution.lean
/-! An arbitrary modulus N = b d for a shift h = b² d. Round the real resolution up so the product remains within a factor of two. -/
namespace PairBound.Mesh
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}


def menuSize (k : ℕ) := 1+2730*k*3*(volume (7*k)+7*k+2)+2730*k

structure Environment (k j R : ℕ) : Prop where
  core : Setup (65*k) j R
  fac : (count (7*k)).factorial ≤ R
  high : sizeFactor (7*k) ≤ R
  deg : 4*(7*k)^2 ≤ R
  large : 2^(menuSize k+1) ≤ R

open Filter

lemma prepare (kp : 1 ≤ k) : ∀ᶠ j : ℕ in atTop, Environment k j (2^j) := by
  filter_upwards [Twins.prepare (show 1 ≤ 65*k by omega),
    eventually_ge_atTop (count (7*k)).factorial, eventually_ge_atTop (sizeFactor (7*k)),
    eventually_ge_atTop (4*(7*k)^2), eventually_ge_atTop (menuSize k+1)] with j c f b n l
  have u := (Nat.lt_two_pow_self (n:=j)).le
  exact ⟨c,f.trans u,b.trans u,n.trans u,Nat.pow_le_pow_right (by decide : 0 < 2) l⟩

structure Plan (R k G N A : ℕ) : Prop where
  gp : 0 < G
  np : 0 < N
  ap : 0 < A
  div : N ∣ G
  sqr : G ∣ N^2
  low : G*A ≤ R^(2730*k)
  high : R^(2730*k) ≤ G*A^2
  left : R^(1470*k+40) ≤ A*N
  right : A*N ≤ 2*R^(1470*k+40)

theorem choose (w : Mesh.Environment k j R) (bp : 0 < b) (dp : 0 < d)
    (bs : b ≤ R^(1260*k-41)) (ds : d ≤ R^(210*k)) :
    ∃ A, Plan R k (b^2*d) (b*d) A := by
  have t := w.core.kp
  have kp : 1 ≤ k := by omega
  have rp := w.core.pos
  let H := R^(1470*k+40)
  let a := H/(b*d)+1
  have left : H ≤ a*(b*d) := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul]
    exact (Nat.lt_div_mul_add (by positivity)).le
  have right : a*(b*d) ≤ 2*H := by
    rw [show a = H/(b*d)+1 from rfl,Nat.succ_mul,two_mul]
    apply Nat.add_le_add (Nat.div_mul_le_self ..)
    apply (Nat.mul_le_mul bs ds).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,left,right⟩
  · positivity
  · positivity
  · exact Nat.succ_pos _
  · exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd_rfl
  · rw [mul_pow]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [show b^2*d*a = b*(a*(b*d)) by ring]
    apply (Nat.mul_le_mul bs right).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H
      (show 2 ≤ R^1 by simp;have := w.core.large;omega))).trans
    unfold H
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_left_iff dp).mp
    rw [show d*(b^2*d*a^2) = (a*(b*d))^2 by ring]
    apply le_trans _ (Nat.pow_le_pow_left left 2)
    apply (Nat.mul_le_mul_right _ ds).trans
    unfold H
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right rp (by omega)



theorem ready (w : Environment k j R) (plan : Plan R k G N A) :
    Ready (7*k) R ((R^(2730*k))^3) (R^(42*k)) G := by
  have pos := w.core.pos
  have kp := w.core.kp
  refine ⟨by omega,w.deg,by positivity,plan.gp,menuSize k,?_,w.large⟩
  have z : sizeFactor (7*k) ≤ R^1 := by rw [pow_one];exact w.high
  unfold height
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ z)
    ((Nat.le_mul_of_pos_right _ plan.ap).trans plan.low)).trans
  apply le_trans _ (Nat.pow_le_pow_left
    (show R ≤ R^(42*k) from Nat.le_self_pow (by omega) _) (menuSize k))
  simp only [← pow_mul,← pow_add]
  exact le_rfl

end
end PairBound.Mesh

-- MeshPrice.lean
/-! The same two determinant costs apply at the product of the integral and real resolutions. -/
namespace PairBound.Mesh
open Twins Mixed Lift Finset Matrix
open scoped Classical
noncomputable section

variable {N G M R X A Y L D E H q : ℕ} {b c a h : ℤ}

variable {k j i m : ℕ}

theorem costs (w : Mesh.Environment k j R) (a : i ≤ 1365*k) (c : m ≤ 1365*k)
    (lo : 1512*k ≤ i+m) (hi : i+m ≤ 1974*k) (plan : Plan R k G N A) :
    Mesh.Costs (7*k) R (R^(273000*k)) (R^i) (R^m) (R^(2730*k)) A N G (A*N)
      (R^(i+m-1470*k)) (R^(i+m-1120*k+8)) (R^((3108*k-(i+m))/2+8))
      (R^((3612*k-(i+m))/2+8)) (R^(126*k)) (R^(168*k)) (R^(1512*k+80)) (R^(42*k)) := by
  have rp := w.core.pos
  have large := w.core.large
  have r : 32 ≤ R := by omega
  have kp := w.core.kp
  have f := Mesh.split_sizes r (by omega : 1 ≤ k) a c lo
  refine ⟨⟨by positivity,by positivity,plan.ap,plan.np,plan.gp,rfl,plan.div,plan.sqr,plan.low,
    plan.high,f.size.trans (Nat.mul_le_mul_right _ plan.left),f.td,f.te,?_⟩,
    ?_,?_,Nat.pow_le_pow_right rp (by omega),Nat.pow_le_pow_right rp (by omega),?_,?_,?_,?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp;omega : 4 ≤ R^1)))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · exact pay r (by rw [sq];exact Nat.mul_le_mul_right _ (by omega) : 2*R ≤ R^2) (by omega)
  · unfold sufficient
    exact lt_of_lt_of_le (det_sizes large (by omega) w.fac) (Nat.pow_le_pow_left plan.left _)
  · have e : A*N*R+N ≤ R^(1470*k+42) := by
      have ne : N ≤ A*N*R := (Nat.le_mul_of_pos_left N plan.ap).trans
        (Nat.le_mul_of_pos_right _ rp)
      calc
        _ ≤ 2*(A*N*R) := by omega
        _ ≤ 2*(2*R^(1470*k+40)*R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ plan.right)
        _ = 4*(R^(1470*k+40)*R) := by ring
        _ ≤ R*(R^(1470*k+40)*R) := Nat.mul_le_mul_right _ (by omega)
        _ = R^(1470*k+42) := by rw [← pow_succ,← pow_succ']
    apply (Nat.mul_le_mul_left _ e).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)

  by_cases big : 1764*k ≤ i+m
  · exact .inl ((Mesh.det4_sizes large big).trans_le (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plan.left 3))))
  refine .inr ⟨(Mesh.det6_sizes large).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left plan.left 7)),⟨?_,?_,?_⟩,?_,?_⟩
  · rw [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  · have e : R*(2*R^(i+m-1470*k)+1) ≤ R^(i+m-1470*k+2) := by
      rw [show i+m-1470*k+2 = i+m-1470*k+1+1 by omega,pow_succ']
      apply Nat.mul_le_mul_left
      rw [pow_succ']
      have d : 0 < R^(i+m-1470*k) := by positivity
      have t := Nat.mul_le_mul_right (R^(i+m-1470*k)) (show 3 ≤ R by omega)
      omega
    exact pay r e (by omega)
  have e : R*(R*(2*R^(168*k)+1)) ≤ R^(168*k+3) := by
    rw [show 168*k+3 = 168*k+1+1+1 by omega,pow_succ']
    apply Nat.mul_le_mul_left
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    rw [pow_succ']
    have d : 0 < R^(168*k) := by positivity
    have t := Nat.mul_le_mul_right (R^(168*k)) (show 3 ≤ R by omega)
    omega
  exact pay r e (by omega)

end
end PairBound.Mesh

-- MeshBox.lean
/-! On the large-divisor side the product squared is already bigger than the interval. Each pair of unit divisors determines at most one solution. -/
namespace PairBound.Mesh
open Twins Mixed Correlation Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

open Binary
variable {ι : Type} {pts : ι → Point} {S : Finset ι} {z : ℤ}

theorem rectangle (w : Mesh.Environment k j R) (plan : Plan R k G N A)
    (a : Data pts S (R^(42*(65*k))) (bits (65*k) j) (R^(4200*(65*k))) ((R^(42*(65*k)))^3) G)
    (un : ∀ i ∈ S, UnitPair G (pts i)) (u : i ≤ 21*(65*k)) (v : m ≤ 21*(65*k))
    (ar : ∀ q ∈ S, Range (R^i) (R^m) R (R^(42*(65*k))) (pts q)) :
    S.card ≤ R^(1512*k+81) := by
  have rp := w.core.pos
  have kp := w.core.kp
  by_cases lo : 1512*k ≤ i+m
  · by_cases hi : i+m ≤ 1974*k
    · have le : (G:ℤ).natAbs ≤ R*G := by
        rw [Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ rp
      have budget := Mixed.budget w.core
      rw [show 4200*(65*k) = 273000*k by omega,show 42*(65*k) = 2730*k by omega] at a budget
      rw [show 42*(65*k) = 2730*k by omega] at ar
      apply (Mesh.middle (ready w plan) budget a dvd_rfl le
        (fun i hi => (un i hi).sub plan.div) ar (Mesh.costs w (by omega) (by omega) lo hi plan)).trans
      rw [show 1512*k+81 = 1512*k+80+1 by omega,pow_succ' R (1512*k+80)]
      exact Nat.mul_le_mul_right _ (by have := w.core.large;omega)
    apply (upper w.core.limit a (Nat.pow_le_pow_right rp (by omega)) (by positivity) (by positivity) ar).trans
    have d (i) (g : i ≤ 21*(65*k)) : R^(42*(65*k))/(R^i)^2 ≤ R^(42*(65*k)-2*i) := by
      apply Nat.div_le_of_le_mul
      simp only [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (d i u) (d m v))).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (lower a.one ar).trans
  rw [← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

theorem count_points (w : Mesh.Environment k j R) (plan : Plan R k G N A)
    (un : ∀ i ∈ S, UnitPair G (pts i))
    (inj : Set.InjOn (xy ∘ pts) ↑S) (eq : ∀ i ∈ S, eqn false (pts i) = (G:ℤ))
    (vol : ∀ i ∈ S, Volume (R^(42*(65*k))) (pts i)) :
    S.card ≤ R^(1512*k+83) := by
  have large := w.core.large
  have rp : 1 < R := by omega
  have size : (G:ℤ).natAbs ≤ R^(42*(65*k)) := by
    rw [Int.natAbs_natCast]
    rw [show 42*(65*k) = 2730*k by omega]
    exact (Nat.le_mul_of_pos_right G plan.ap).trans plan.low
  have ne : (G:ℤ) ≠ 0 := by exact_mod_cast plan.gp.ne'
  have dat := Mixed.make_data w.core ne size eq vol inj
  let f (i) := loc R (pts i)
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (21*(65*k)+1) ×ˢ range (21*(65*k)+1) := logs rp (vol i hi)
  apply (card_le_mul_card_image_of_maps_to maps (R^(1512*k+81)) ?_).trans
  · rw [card_product,card_range]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul w.core.index_bound w.core.index_bound)).trans
    rw [← sq,← pow_add]
  rintro ⟨i,m⟩ ha
  obtain ⟨hi,hm⟩ := mem_product.mp ha
  have sub : S.filter (fun q => f q = (i,m)) ⊆ S := filter_subset ..
  exact rectangle w plan (dat.sub sub) (fun i hi => un i (sub hi))
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (mem_filter.mp hq).2)

end
end PairBound.Mesh

-- MeshTail.lean
/-! Use the slightly higher product cutoff R^(1470k) so that the original absolutely convergent majorant suffices for the new exponent. -/
namespace PairBound.Mesh
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}

def cutoffPower (R k : ℕ) := R^(21*(70*k))

def TailBound (R k X h : ℕ) : Prop :=
  ∀ P, Primes P → Outside h P →
    ∑ z ∈ tail P (cutoffPower R k), (occurrences X h z).card ≤ R^(1512*k+88)

open Real

lemma density_tail (s : Environment k j R) (a : Primes P) (up : X ≤ R^(42*(65*k))) :
    ∑ z ∈ tail P (cutoffPower R k), (X:ℝ)*prob 1 z.1 z.2 ≤
      (R:ℝ)^(1512*k)*Correlation.total^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_bound a (cutoffPower R k)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨u,l⟩ := mem_filter.mp hz
  obtain ⟨b,c⟩ := member u
  have low : R^(21*(70*k)) < rad z.1 * rad z.2 := lt_of_not_ge l
  have rp := s.core.pos
  have pos : 0 < (rad z.1:ℝ)*rad z.2 :=
    by exact_mod_cast (lt_trans (by positivity) low : 0 < rad z.1*rad z.2)
  unfold decay
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (by positivity) (by positivity),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(18*(70*k)))
  rw [← pow_add]
  apply le_trans (b:=(R:ℝ)^(42*(65*k)))
  · have high := mul_le_mul_of_nonneg_left (prob_le (a.sub b) (a.sub c)
      (show 0 < 1 by decide)) (Nat.cast_nonneg (α:=ℝ) X)
    rw [← mul_assoc,Nat.cast_one,mul_one] at high
    apply le_trans _ (high.trans (by exact_mod_cast up))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (prob_pos ..))
    apply (mul_le_mul_of_nonneg_left (cutoff rp low) (by positivity :
      0 ≤ ((rad z.1:ℝ)*rad z.2)^(8/7:ℝ))).trans
    rw [← Real.rpow_add pos,show (8/7:ℝ)+6/7 = (↑(2:ℕ):ℝ) by norm_num,rpow_natCast]
  exact_mod_cast Nat.pow_le_pow_right rp (show 42*(65*k) ≤ 1512*k+18*(70*k) by omega)


theorem large_tail (w : Mesh.Environment k j R) (plan : Mesh.Plan R k G N A)
    (up : X+G ≤ R^(42*(65*k))) : Mesh.TailBound R k X G := by
  intro P s u
  rw [← card_sigma]
  have vol {e : Entry} (t : e ∈ events P X G (Mesh.cutoffPower R k)) := Correlation.volume s t up
  have tag {e : Entry} (t : e ∈ events P X G (Mesh.cutoffPower R k)) :
      band 1 (witness G e) = 0 := by
    apply zero_band (T:=R^(21*(65*k)))
    · rw [← pow_mul,show 21*(65*k)*2 = 42*(65*k) by omega]
      exact vol t
    simp only [witness,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right w.core.pos (show 21*(65*k) ≤ 21*(70*k) by omega)).trans_lt
      (get t).2.1
  change (events P X G (Mesh.cutoffPower R k)).card ≤ _
  refine (Mesh.count_points (pts:=witness G) w plan (fun _ t => unit_witness s u t) ?_
    (fun _ t => witness_eqn t) (fun _ t => vol t)).trans
      (Nat.pow_le_pow_right w.core.pos (by omega))
  intro x tx y ty eq
  apply witness_inj s tx ty
  exact Mixed.tags (d:=1) (by simp) (by exact_mod_cast plan.gp.ne') (unit_witness s u tx)
    (vol tx) (vol ty) (witness_eqn tx) (witness_eqn ty) eq ((tag tx).trans (tag ty).symm)

end
end PairBound.Mesh

-- MeshEstimate.lean
/-! From actual tail occurrences to the absolute error on each progression. The same argument works if the shift exceeds the short-prime cutoff. -/
namespace PairBound.Mesh
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}
theorem reduced (w : Environment k j R) (est : TailBound R k X h)
    (a : Primes P) (u : Outside h P) (up : X ≤ R^(42*(65*k))) :
    ∑ z ∈ pairs P, fee X h (cutoffPower R k) z ≤ C*(R:ℝ)^(1512*k+88) := by
  have base : 1 ≤ (R:ℝ) := by exact_mod_cast w.core.pos
  have cap : tauCap (cutoffPower R k) R :=
    fun n np e => w.core.tau n np (e.trans (Nat.pow_le_pow_right w.core.pos (by omega)))
  have low : ∑ z ∈ head P (cutoffPower R k), fee X h (cutoffPower R k) z ≤ (R:ℝ)^(21*(70*k)+1) := by
    apply le_trans (b:=∑ _ ∈ head P (cutoffPower R k), (1:ℝ))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_left (mem_filter.mp t).2])
    rw [sum_const,nsmul_eq_mul,mul_one,pow_succ]
    exact_mod_cast head_count a cap
  have big : ∑ z ∈ tail P (cutoffPower R k), fee X h (cutoffPower R k) z ≤
      (R:ℝ)^(1512*k+88) + (R:ℝ)^(1512*k)*Correlation.total^2 := by
    apply le_trans (b:=∑ z ∈ tail P (cutoffPower R k),
      (((occurrences X h z).card:ℝ) + (X:ℝ)*prob 1 z.1 z.2))
    · exact sum_le_sum (fun _ t => by rw [fee, ite_eq_right (mem_filter.mp t).2])
    rw [sum_add_distrib,← Nat.cast_sum]
    exact add_le_add (by exact_mod_cast est P a u)
      (density_tail w a up)
  rw [← sum_filter_add_sum_filter_not (pairs P) (fun z => size z ≤ cutoffPower R k)]
  apply (add_le_add low big).trans
  unfold C
  have l := pow_le_pow_right₀ base (show 21*(70*k)+1 ≤ 1512*k+88 by omega)
  have v := pow_le_pow_right₀ base (show 1512*k ≤ 1512*k+88 by omega)
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg Correlation.total)]

theorem finite (w : Environment k j R) (est : TailBound R k X h)
    (s : Primes P) (c : Covers P (X+h)) (hp : 0 < h)
    (up : X+h ≤ R^(42*(65*k))) (wp : 0 < W) (a : ℕ) :
    |(Slice.amount X W a h:ℝ) - X/(W:ℝ)*Slice.model W a h P| ≤ C*(R:ℝ)^(1512*k+90) := by
  rw [Slice.expand s c,Slice.expand_model s,mul_sum,← sum_sub_distrib]
  apply (Slice.fee_total (f:=Slice.residual X W a h) s hp X (cutoffPower R k)
    (fun _ hz => Slice.charge s wp X a h _ hz)).trans
  have le : h.divisors.card ≤ R :=
    w.core.tau h hp.ne' (((Nat.le_add_left ..).trans up).trans
      (Nat.pow_le_pow_right w.core.pos (by omega)))
  have v : (h.divisors.card:ℝ)^2 ≤ (R:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
  apply (mul_le_mul v (Mesh.reduced w est (away_pr s) away_out ((Nat.le_add_right ..).trans up))
    (sum_nonneg (fun _ _ => fee_nonneg ..)) (by positivity)).trans
  rw [show 1512*k+90 = 1512*k+88+2 by omega,pow_add]
  exact le_of_eq (by ring)

theorem estimate (w : Environment k j R) (est : TailBound R k X h) (hp : 0 < h)
    (up : X+h ≤ R^(42*(65*k))) (wp : 0 < W) (a : ℕ) :
    |(Slice.amount X W a h:ℝ) - X/(W:ℝ)*Slice.constant W a h| ≤ C*(R:ℝ)^(1512*k+90) := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=(Slice.amount X W a h:ℝ))).sub
    ((tendsto_const_nhds (x:=(X/(W:ℝ)))).mul (Slice.tendsto W a h))).abs
  filter_upwards [eventually_ge_atTop (X+h)] with T t
  exact finite w est (primes_ok T) (covers t) hp up wp a

end
end PairBound.Mesh

-- MeshRate.lean
/-! Uniform error 36/65 + ε for all admissible shifts and every arithmetic progression. -/
namespace PairBound.Mesh
open Twins Correlation Wide Finset Filter
open scoped Classical
noncomputable section

variable {W a R j k X Y h m b d M N : ℕ} {P : Finset ℕ}

open Real

lemma parameter {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((1512*k+90:ℕ):ℝ) ≤ ((2730*k-130:ℕ):ℝ)*(36/65+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < (k:ℝ)-1)
  refine ⟨k,kp.le,?_⟩
  rw [Nat.cast_sub (by omega : 130 ≤ 2730*k)]
  push_cast
  linarith

theorem grid {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∃ k j R : ℕ, Environment k j R ∧ X ≤ R^(2730*k-130) ∧ (∀ M : ℕ, M^m ≤ X → M ≤ R) ∧
      C*(R:ℝ)^(1512*k+90) ≤ D*(X:ℝ)^(36/65+ε) := by
  obtain ⟨k,kp,rate⟩ := parameter he
  let L := 2730*k-130
  have lp : 0 < L := by unfold L;omega
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Mesh.prepare kp)
  have cp := Cpos
  refine ⟨L,lp,C*2^(1512*k+90),by positivity,?_⟩
  let B := (2:ℕ)^L
  have bp : 1 < B := Nat.one_lt_pow lp.ne' (by decide)
  have t (m : ℕ) : B^m = (2^m)^L := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X xj
  have xp : 0 < X := (pow_pos (by omega : 0 < B) _).trans_le xj
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+1 := by
    by_contra! big
    exact top.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B) (by omega : j+1 ≤ J)).trans xj)
  have scale := top.le.trans_eq (t (j+1))
  have lb : ((2:ℝ)^j)^L ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(1512*k+90) ≤ (X:ℝ)^(36/65+ε) := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb (by positivity : 0 ≤ 36/65+ε))
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  refine ⟨k,j+1,2^(j+1),hJ _ jj,scale,fun _ mr =>
    (Nat.pow_le_pow_iff_left lp.ne').mp (mr.trans scale),?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) j,mul_comm ((2:ℝ)^j),mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)


theorem feasible (w : Mesh.Environment k j R) (scale : X ≤ R^(2730*k-130)) (mr : M ≤ R)
    (bp : 0 < b) (dp : 0 < d) (bs : b^26 ≤ M^26*X^12) (ds : d^13 ≤ M^13*X^1) {Y : ℕ} (cut : Y ≤ X) :
    ∃ A, Plan R k (b^2*d) (b*d) A ∧ Y+b^2*d ≤ R^(2730*k) := by
  have kp := w.core.kp
  have rp := w.core.pos
  have u : b ≤ R^(1260*k-41) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 26 ≠ 0)).mp
    apply (bs.trans (Nat.mul_le_mul (Nat.pow_le_pow_left mr 26) (Nat.pow_le_pow_left scale 12))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have v : d ≤ R^(210*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
    apply (ds.trans (Nat.mul_le_mul (Nat.pow_le_pow_left mr 13) (Nat.pow_le_pow_left scale 1))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  obtain ⟨A,plan⟩ := choose w bp dp u v
  refine ⟨A,plan,?_⟩
  have small : b^2*d ≤ R^(2730*k-1) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left u 2) v).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  have xsmall := scale.trans (Nat.pow_le_pow_right rp (show 2730*k-130 ≤ 2730*k-1 by omega))
  calc
    _ ≤ 2*R^(2730*k-1) := by omega
    _ ≤ R*R^(2730*k-1) := Nat.mul_le_mul_right _ (le_trans (by decide) w.core.large)
    _ = _ := by rw [← pow_succ',show 2730*k-1+1 = 2730*k by omega]


open Filter

theorem uniform (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^26 ≤ M^26*X^12 → d^13 ≤ M^13*X^1 →
      Slice.Accurate X (b^2*d) (D*(X:ℝ)^(36/65+ε)) := by
  obtain ⟨m,_,D,dp,good⟩ := Mesh.grid he
  refine ⟨D,dp,?_⟩
  filter_upwards [good,eventually_ge_atTop (M^m)] with X g l
  intro b d bp dp bs ds Y cut W wp a
  obtain ⟨k,j,R,w,scale,small,cost⟩ := g
  obtain ⟨A,plan,up⟩ := feasible w scale (small M l) bp dp bs ds cut
  rw [show 2730*k = 42*(65*k) by omega] at up
  exact (Mesh.estimate w (Mesh.large_tail w plan up) plan.gp up wp a).trans cost

end
end PairBound.Mesh

-- MeshSmooth.lean
/-! Splitting m times a short factor for m supported on a fixed finite set of primes. -/
namespace PairBound.Mesh
open Twins Mixed Correlation Wide Finset
open scoped Classical
noncomputable section

variable {R k j i m n X h T b d N G A M p q r : ℕ} {P U V : Finset ℕ}

theorem select (mp : 0 < m) (xp : 0 < X) (sm : Wide.smooth M m) :
    ∃ b r : ℕ, 0 < b ∧ 0 < r ∧ m = b^2*r ∧ b^26 ≤ X^12 ∧
      (r ≤ rad (primes M) ∨ X^12 ≤ (b*M)^26) := by
  let S := m.divisors.filter fun a => a^2 ∣ m ∧ a^26 ≤ X^12
  have mem : (1:ℕ) ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,mp.ne'⟩,by
    simp only [one_pow,one_dvd,true_and];exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  let b := S.max' ⟨1,mem⟩
  have bp : 0 < b := S.le_max' _ mem
  obtain ⟨-,⟨r,eq⟩,bs⟩ := mem_filter.mp (show b ∈ S from S.max'_mem _)
  have rp : 0 < r := Nat.pos_of_ne_zero (fun z => by rw [eq,z,mul_zero] at mp;omega)
  have sub : r ∣ m := ⟨b^2,eq.trans (mul_comm ..)⟩
  refine ⟨b,r,bp,rp,eq,bs,?_⟩
  by_cases sqf : Squarefree r
  · left
    have incl : r.primeFactors ⊆ primes M := by
      intro p hp
      obtain ⟨pp,dv,-⟩ := Nat.mem_primeFactors.mp hp
      exact covers le_rfl p pp (sm p pp (dv.trans sub))
    have dv := prod_dvd_prod_of_subset _ _ (fun p => p) incl
    rw [Nat.prod_primeFactors_of_squarefree sqf] at dv
    exact Nat.le_of_dvd (primes_ok M).pos dv
  right
  rw [Nat.squarefree_iff_prime_squarefree] at sqf
  push Not at sqf
  obtain ⟨p,pp,div⟩ := sqf
  have dv : (b*p)^2 ∣ m := by
    rw [eq,mul_pow,sq p]
    exact Nat.mul_dvd_mul dvd_rfl div
  have gt : X^12 < (b*p)^26 := by
    by_contra! le
    have mx : b*p ≤ b := S.le_max' _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv,mp.ne'⟩,dv,le⟩)
    have le := Nat.mul_le_mul_left b pp.two_le
    omega
  exact gt.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left b
    (sm p pp (((dvd_mul_right p p).trans div).trans sub))) _)

theorem decompose (mp : 0 < m) (np : 0 < n) (size : m*n ≤ X) (u : n^13 ≤ X^1)
    (sm : Wide.smooth M m) : ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ m*n = b^2*d ∧
    b^26 ≤ (slack M)^26*X^12 ∧ d^13 ≤ (slack M)^13*X^1 := by
  have xp := (Nat.mul_pos mp np).trans_le size
  obtain ⟨b,r,bp,rp,e,bs,left⟩ := Mesh.select mp xp sm
  have eq : m*n = b^2*(r*n) := by rw [e,mul_assoc]
  have lp := (primes_ok M).pos.trans_le (le_max_right (M^2) _)
  refine ⟨b,r*n,bp,Nat.mul_pos rp np,eq,bs.trans (Nat.le_mul_of_pos_left _
    (pow_pos lp 26)),?_⟩
  rcases left with a|a
  · rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (a.trans (le_max_right _ _)) 13) u
  apply (Nat.mul_le_mul_left_iff (show 0 < (b^2)^13 from by positivity)).mp
  calc
    _ = (m*n)^13 := by rw [eq,← mul_pow]
    _ ≤ X^13 := Nat.pow_le_pow_left size _
    _ = X^12*X^1 := by ring
    _ ≤ (b*M)^26*X^1 := Nat.mul_le_mul_right _ a
    _ = (b^2)^13*((M^2)^13*X^1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (le_max_left _ _) _))

open Filter

theorem smooth_shift (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m n : ℕ, 0 < m → 0 < n → m*n ≤ X → n^13 ≤ X^1 → Wide.smooth M m →
      Slice.Accurate X (m*n) (D*(X:ℝ)^(36/65+ε)) := by
  obtain ⟨D,dp,good⟩ := Mesh.uniform (slack M) he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro m n mp np size u sm
  obtain ⟨b,d,bp,dp,eq,bs,ds⟩ := Mesh.decompose mp np size u sm
  rw [eq]
  exact g b d bp dp bs ds

theorem geom {g : ℕ} (gp : 1 < g) (ij : i < j) (lim : g^j ≤ X)
    (ratio : (g^(j-i)-1)^13 ≤ X^1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ g^j-g^i = m*n ∧ m*n ≤ X ∧ n^13 ≤ X^1 ∧ Wide.smooth g m := by
  have pos : 0 < g := by omega
  have e : g^j - g^i = g^i*(g^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  refine ⟨g^i, g^(j-i)-1,pow_pos pos _,Nat.sub_pos_of_lt
    (Nat.one_lt_pow (by omega) gp),e,?_,ratio,?_⟩
  · omega
  intro p pp d
  exact Nat.le_of_dvd pos (pp.dvd_of_dvd_pow d)

theorem nearby {g : ℕ} (gp : 1 < g) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, i < j → g^j ≤ X → (g^(j-i)-1)^13 ≤ X^1 →
        Slice.Accurate X (g^j-g^i) (D*(X:ℝ)^(36/65+ε)) := by
  obtain ⟨D,dp,good⟩ := Mesh.smooth_shift g he
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X ok
  intro i j ij lim ratio
  obtain ⟨m,n,mp,np,e,size,u,s⟩ := Mesh.geom gp ij lim ratio
  rw [e]
  exact ok m n mp np size u s

open Slice

theorem joint_estimate {ε : ℝ} (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^13 ≤ X^1 →
        |(joint X i j:ℝ) - ((X-2^j:ℕ):ℝ)/2*lag (j-i)| ≤ D*(X:ℝ)^(36/65+ε) := by
  obtain ⟨D,dp,good⟩ := Mesh.nearby (show 1 < 2 by decide) ep
  refine ⟨D,dp,?_⟩
  filter_upwards [good] with X g
  intro i j ip ij lim ratio
  have r := g i j ij lim ratio (X-2^j) (Nat.sub_le ..) 2 (by decide) 1
  have eq : 2^j - 2^i = 2^i*(2^(j-i)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ij.le]
  rw [joint_eq ij,eq,← lag_eq ip]
  rw [eq,Nat.cast_ofNat] at r
  exact r

end
end PairBound.Mesh

-- MeshStatement.lean
/-! Complete statements of the progression and two-exponent results in mathlib notation. -/
namespace SquarefreePairs
open Finset Filter PairBound
open scoped Classical Topology
noncomputable section

theorem degree_progressions :
    ∃ c : ℕ → ℕ → ℕ → ℝ,
    (∀ W a h : ℕ, Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      let g := W.gcd (p^2)
      1 - ((if g ∣ a then 1 else 0) + (if g ∣ h+a then 1 else 0) -
        (if g ∣ a ∧ g ∣ h+a ∧ p^2 ∣ h then 1 else 0)) * (g/(p:ℝ)^2))
      atTop (𝓝 (c W a h))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ b d : ℕ, 0 < b → 0 < d → b^26 ≤ M^26*X^12 → d^13 ≤ M^13*X →
    ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
      |(((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧
        Squarefree n ∧ Squarefree (n+b^2*d)).card:ℝ)
        - Y/(W:ℝ)*c W a (b^2*d)| ≤ D*(X:ℝ)^(36/65+ε) := by
  refine ⟨Slice.constant,fun W a h => Slice.tendsto W a h,?_⟩
  intro ε ep M
  simp_rw [← Slice.interval]
  simpa only [Slice.Accurate,pow_one] using Mesh.uniform M ep

theorem degree_smooth :
    ∃ c : ℕ → ℕ → ℕ → ℝ,
    (∀ W a h : ℕ, Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      let g := W.gcd (p^2)
      1 - ((if g ∣ a then 1 else 0) + (if g ∣ h+a then 1 else 0) -
        (if g ∣ a ∧ g ∣ h+a ∧ p^2 ∣ h then 1 else 0)) * (g/(p:ℝ)^2))
      atTop (𝓝 (c W a h))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m d : ℕ, 0 < m → 0 < d → m*d ≤ X → d^13 ≤ X →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ M) →
    ∀ Y : ℕ, Y ≤ X → ∀ W : ℕ, 0 < W → ∀ a : ℕ,
      |(((Icc 1 Y).filter fun n => n ≡ a [MOD W] ∧
        Squarefree n ∧ Squarefree (n+m*d)).card:ℝ)
        - Y/(W:ℝ)*c W a (m*d)| ≤ D*(X:ℝ)^(36/65+ε) := by
  refine ⟨Slice.constant,fun W a h => Slice.tendsto W a h,?_⟩
  intro ε ep M
  simp_rw [← Slice.interval]
  simpa only [Slice.Accurate,Wide.smooth,pow_one] using Mesh.smooth_shift M ep

theorem degree_exponents :
    ∃ c : ℕ → ℝ, (∀ k : ℕ, 1/8 ≤ c k ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 3 T).filter Nat.Prime,
        (1 - (if p^2 ∣ 2^k-1 then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ i j : ℕ, 0 < i → i < j → 2^j ≤ X → (2^(j-i)-1)^13 ≤ X →
      |(((Ioc (2^j) X).filter fun n => Odd n ∧
        Squarefree (n-2^i) ∧ Squarefree (n-2^j)).card:ℝ)
        - ((X-2^j:ℕ):ℝ)/2*c (j-i)| ≤ D*(X:ℝ)^(36/65+ε) := by
  exact ⟨Slice.lag,fun k => ⟨Slice.lag_lower k,Slice.lag_tendsto k⟩,
    fun _ ep => by simpa only [pow_one,Slice.joint] using Mesh.joint_estimate ep⟩

theorem degree_uniform :
    ∃ c : ℕ → ℝ, (∀ h : ℕ, 1/8 ≤ c h ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 (c h))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ h : ℕ, 0 < h → h^13 ≤ X → ∀ Y : ℕ, Y ≤ X →
      |(((Icc 1 Y).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ)
        - Y*c h| ≤ D*(X:ℝ)^(36/65+ε) := by
  refine ⟨Correlation.density,fun h => ⟨Correlation.density_lower h,Correlation.converges h⟩,?_⟩
  intro ε ep
  obtain ⟨D,dp,g⟩ := Mesh.uniform 1 ep
  refine ⟨D,dp,?_⟩
  filter_upwards [g,eventually_ge_atTop 1] with X r xp
  intro h hp hs Y y
  have v := r 1 h (by decide) hp
    (by simp;exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by simpa using hs) Y y 1 (by decide) 0
  rw [Slice.interval,Lift.ordinary_constant] at v
  simpa [Nat.modEq_one] using v

theorem degree_fixed (h : ℕ) (hp : 0 < h) :
    ∃ c : ℝ, 1/8 ≤ c ∧
      Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
        (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 c) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      |(((Icc 1 X).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ)
        - X*c| ≤ D*(X:ℝ)^(36/65+ε) := by
  obtain ⟨c,a,b⟩ := degree_uniform
  refine ⟨c h,(a h).1,(a h).2,?_⟩
  intro ε ep
  obtain ⟨D,dp,g⟩ := b ε ep
  refine ⟨D,dp,?_⟩
  filter_upwards [g,eventually_ge_atTop (h^13)] with X v w
  exact v h hp w X le_rfl

end
end SquarefreePairs

#print axioms Binary.divide
#print axioms Binary.primitive_divide
#print axioms Binary.arithmetic
#print axioms Binary.arch
#print axioms Binary.roots
#print axioms Binary.identity
#print axioms Binary.differences
#print axioms Binary.thue
#print axioms Binary.Hom.eval_mul
#print axioms Binary.common
#print axioms Binary.thue_all
#print axioms ShortKernel.column_bound
#print axioms ShortKernel.short
#print axioms PairBound.Twins.centered_bound6
#print axioms PairBound.Twins.centered_bound4
#print axioms PairBound.Twins.integral6
#print axioms PairBound.Twins.integral4
#print axioms PairBound.Twins.singular6
#print axioms PairBound.Twins.singular4
#print axioms PairBound.Twins.fixed_divisor
#print axioms PairBound.Twins.singular_relation
#print axioms PairBound.Twins.reduce_graph
#print axioms PairBound.Twins.pick_linear
#print axioms PairBound.Twins.pick_quadratic
#print axioms PairBound.Twins.divisor_levels
#print axioms PairBound.Twins.fixed_cofactors
#print axioms PairBound.Twins.directions
#print axioms PairBound.Twins.linear_count
#print axioms PairBound.Twins.quadratic_count
#print axioms PairBound.Twins.normalize_line
#print axioms PairBound.Twins.cubic_intercept
#print axioms PairBound.Twins.quartic_pair
#print axioms PairBound.Twins.Link.cubic_product
#print axioms PairBound.Twins.Link.quartic_product
#print axioms PairBound.Twins.divisor_weight
#print axioms PairBound.Twins.line_cost
#print axioms PairBound.Twins.bad_sum
#print axioms PairBound.Twins.prune3
#print axioms PairBound.Twins.prune4
#print axioms PairBound.Twins.close_cross
#print axioms PairBound.Twins.binned
#print axioms PairBound.Twins.middle
#print axioms PairBound.Twins.costs
#print axioms PairBound.Twins.critical
#print axioms PairBound.Twins.prepare
#print axioms PairBound.Twins.repeat_dvd
#print axioms PairBound.Twins.rectangle
#print axioms PairBound.Twins.full
#print axioms PairBound.Correlation.discrepancy
#print axioms PairBound.Correlation.expand_count
#print axioms PairBound.Correlation.expand_product
#print axioms PairBound.Correlation.head_error
#print axioms PairBound.Correlation.tail_count
#print axioms PairBound.Correlation.prob_le
#print axioms PairBound.Correlation.tail_main
#print axioms PairBound.Correlation.finite_error
#print axioms PairBound.Correlation.converges
#print axioms PairBound.Correlation.density_lower
#print axioms PairBound.Correlation.power_error
#print axioms PairBound.Correlation.uniform
#print axioms PairBound.Correlation.squarefree_pairs
#print axioms SquarefreePairs.main
#print axioms PairBound.Mixed.singular4
#print axioms PairBound.Mixed.singular6
#print axioms PairBound.Mixed.linked
#print axioms PairBound.Mixed.Link.cubic
#print axioms PairBound.Mixed.Link.quartic
#print axioms PairBound.Mixed.combine
#print axioms PairBound.Mixed.Link.cubic_product
#print axioms PairBound.Mixed.Link.quartic_product
#print axioms PairBound.Mixed.binned
#print axioms PairBound.Mixed.middle
#print axioms PairBound.Mixed.rectangle
#print axioms PairBound.Mixed.full
#print axioms PairBound.Wide.choose
#print axioms PairBound.Wide.price
#print axioms PairBound.Wide.count_points
#print axioms PairBound.Wide.total_hits
#print axioms PairBound.Wide.mark_inj
#print axioms PairBound.Wide.projected_prob
#print axioms PairBound.Wide.charge
#print axioms PairBound.Wide.bill
#print axioms PairBound.Wide.reduced
#print axioms PairBound.Wide.finite
#print axioms PairBound.Wide.limit
#print axioms PairBound.Wide.range_bound
#print axioms PairBound.Wide.scaled
#print axioms PairBound.Wide.uniform
#print axioms PairBound.Wide.select
#print axioms PairBound.Wide.factor
#print axioms PairBound.Wide.smooth_shift
#print axioms PairBound.Wide.geom
#print axioms PairBound.Wide.nearby
#print axioms SquarefreePairs.wide
#print axioms PairBound.Wide.feasible
#print axioms PairBound.Wide.grid
#print axioms PairBound.Slice.modGcd
#print axioms PairBound.Slice.both
#print axioms PairBound.Slice.mul_loc
#print axioms PairBound.Slice.admitted
#print axioms PairBound.Slice.one_class
#print axioms PairBound.Slice.ratio
#print axioms PairBound.Slice.discrepancy
#print axioms PairBound.Slice.chance_le
#print axioms PairBound.Slice.four
#print axioms PairBound.Slice.expand_model
#print axioms PairBound.Slice.expand
#print axioms PairBound.Slice.freq_full
#print axioms PairBound.Slice.bounds
#print axioms PairBound.Slice.tendsto
#print axioms PairBound.Slice.charge
#print axioms PairBound.Slice.fee_total
#print axioms PairBound.Slice.finite
#print axioms PairBound.Slice.limit
#print axioms PairBound.Slice.uniform
#print axioms PairBound.Slice.smooth_shift
#print axioms PairBound.Slice.nearby
#print axioms PairBound.Slice.interval
#print axioms PairBound.Slice.entry_two
#print axioms PairBound.Slice.entry_odd
#print axioms PairBound.Slice.lag_eq
#print axioms PairBound.Slice.lag_tendsto
#print axioms PairBound.Slice.lag_lower
#print axioms PairBound.Slice.joint_eq
#print axioms PairBound.Slice.joint_estimate
#print axioms SquarefreePairs.progressions
#print axioms SquarefreePairs.two_exponents
#print axioms PairBound.Lift.vandermonde
#print axioms PairBound.Lift.branch
#print axioms PairBound.Lift.transfer
#print axioms PairBound.Lift.lift6
#print axioms PairBound.Lift.lift4
#print axioms PairBound.Lift.singular4
#print axioms PairBound.Lift.singular6
#print axioms PairBound.Lift.columns15
#print axioms PairBound.Lift.integral15
#print axioms PairBound.Lift.centered_bound15
#print axioms PairBound.Lift.vanish15
#print axioms PairBound.Lift.singular15
#print axioms PairBound.Lift.extract
#print axioms PairBound.Lift.exception
#print axioms PairBound.Lift.menu
#print axioms PairBound.Lift.choose_derivative
#print axioms PairBound.Lift.on_chart
#print axioms PairBound.Lift.smooth
#print axioms PairBound.Lift.two_images
#print axioms PairBound.Lift.fibres
#print axioms PairBound.Lift.fixed_prime
#print axioms PairBound.Lift.height_bound
#print axioms PairBound.Lift.regular_count
#print axioms PairBound.Lift.bin
#print axioms PairBound.Lift.binned
#print axioms PairBound.Lift.middle
#print axioms PairBound.Lift.critical
#print axioms PairBound.Lift.Environment.ready
#print axioms PairBound.Lift.full
#print axioms PairBound.Lift.hit_bound
#print axioms PairBound.Lift.density_tail
#print axioms PairBound.Lift.reduced
#print axioms PairBound.Lift.finite
#print axioms PairBound.Lift.estimate
#print axioms PairBound.Lift.grid
#print axioms PairBound.Lift.short
#print axioms PairBound.Lift.ordinary_constant
#print axioms PairBound.Lift.uniform
#print axioms SquarefreePairs.lifted
#print axioms SquarefreePairs.fixed
#print axioms PairBound.Blend.local15
#print axioms PairBound.Blend.centered15
#print axioms PairBound.Blend.singular15
#print axioms PairBound.Blend.together
#print axioms PairBound.Blend.singular6
#print axioms PairBound.Blend.singular4
#print axioms PairBound.Blend.binned
#print axioms PairBound.Blend.middle
#print axioms PairBound.Blend.choose
#print axioms PairBound.Blend.ready
#print axioms PairBound.Blend.costs
#print axioms PairBound.Blend.rectangle
#print axioms PairBound.Blend.count_points
#print axioms PairBound.Blend.tail
#print axioms PairBound.Blend.feasible
#print axioms PairBound.Blend.uniform
#print axioms PairBound.Blend.select
#print axioms PairBound.Blend.factor
#print axioms PairBound.Blend.smooth_shift
#print axioms PairBound.Blend.geom
#print axioms PairBound.Blend.nearby
#print axioms PairBound.Blend.joint_estimate
#print axioms SquarefreePairs.lifted_progressions
#print axioms SquarefreePairs.lifted_smooth
#print axioms SquarefreePairs.lifted_exponents
#print axioms PairBound.Mesh.letters
#print axioms PairBound.Mesh.word_ok
#print axioms PairBound.Mesh.unit_shift
#print axioms PairBound.Mesh.columns
#print axioms PairBound.Mesh.wx
#print axioms PairBound.Mesh.wg
#print axioms PairBound.Mesh.wh
#print axioms PairBound.Mesh.local_det
#print axioms PairBound.Mesh.integral
#print axioms PairBound.Mesh.real_centered
#print axioms PairBound.Mesh.total
#print axioms PairBound.Mesh.vanish
#print axioms PairBound.Mesh.singular
#print axioms PairBound.Mesh.expand
#print axioms PairBound.Mesh.advance
#print axioms PairBound.Mesh.branch
#print axioms PairBound.Mesh.image_bound
#print axioms PairBound.Mesh.fibres
#print axioms PairBound.Mesh.separate
#print axioms PairBound.Mesh.nonzero_coeff
#print axioms PairBound.Mesh.exception
#print axioms PairBound.Mesh.transfer
#print axioms PairBound.Mesh.point
#print axioms PairBound.Mesh.fixed_prime
#print axioms PairBound.Mesh.height_bound
#print axioms PairBound.Mesh.extract
#print axioms PairBound.Mesh.regular_count
#print axioms PairBound.Mesh.bin
#print axioms PairBound.Mesh.global_cube
#print axioms PairBound.Mesh.local_cube
#print axioms PairBound.Mesh.reduce_cube
#print axioms PairBound.Mesh.refined
#print axioms PairBound.Mesh.refined_size
#print axioms PairBound.Mesh.extra_mem
#print axioms PairBound.Mesh.prune
#print axioms PairBound.Mesh.binned
#print axioms PairBound.Mesh.middle
#print axioms PairBound.Mesh.exponent
#print axioms PairBound.Mesh.det_sizes
#print axioms PairBound.Mesh.prepare
#print axioms PairBound.Mesh.choose
#print axioms PairBound.Mesh.ready
#print axioms PairBound.Mesh.costs
#print axioms PairBound.Mesh.rectangle
#print axioms PairBound.Mesh.count_points
#print axioms PairBound.Mesh.density_tail
#print axioms PairBound.Mesh.large_tail
#print axioms PairBound.Mesh.reduced
#print axioms PairBound.Mesh.finite
#print axioms PairBound.Mesh.estimate
#print axioms PairBound.Mesh.parameter
#print axioms PairBound.Mesh.grid
#print axioms PairBound.Mesh.feasible
#print axioms PairBound.Mesh.uniform
#print axioms PairBound.Mesh.select
#print axioms PairBound.Mesh.decompose
#print axioms PairBound.Mesh.smooth_shift
#print axioms PairBound.Mesh.geom
#print axioms PairBound.Mesh.nearby
#print axioms PairBound.Mesh.joint_estimate
#print axioms SquarefreePairs.degree_fixed
#print axioms SquarefreePairs.degree_uniform
#print axioms SquarefreePairs.degree_progressions
#print axioms SquarefreePairs.degree_smooth
#print axioms SquarefreePairs.degree_exponents
