import TwinRegular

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
