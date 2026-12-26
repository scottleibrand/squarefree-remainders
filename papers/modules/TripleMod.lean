import TripleCount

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
