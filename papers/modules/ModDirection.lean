import ModIdentity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD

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
