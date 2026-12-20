import TriplePoly
import Mathlib.Algebra.Field.ZMod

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
