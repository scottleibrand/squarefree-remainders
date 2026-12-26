import RosterCompress

/-! Charge an arbitrarily small power of M for shortening the list.
In particular the main term still improves for slowly growing budgets. -/
namespace Roster
open Finset Filter Real TowellStatement RosterStatement
open scoped Classical
noncomputable section
variable {P S U T V : Finset ℕ} {X W : ℕ} {η M A C D α ε e x : ℝ}

lemma price (ap : 0 < A) (cp : 0 < C) (mp : 1 ≤ M) (mx : M ≤ x)
    (ep : 0 < e) (small : e+e ≤ ε) :
    A*M^e * (x/M^(1-e) + C*x^(28/43+e)) ≤
      (A+A*C)*(x/M^(1-ε) + x^(28/43+ε)) := by
  have xp := mp.trans mx
  have m : 0 < M := zero_lt_one.trans_le mp
  have p : 0 < x := zero_lt_one.trans_le xp
  rw [mul_add,mul_add (A+A*C)]
  apply add_le_add
  · have t : M^(1-ε) ≤ M^((1-e)-e) := rpow_le_rpow_of_exponent_le mp (by linarith)
    calc
      _ = A * (x/M^((1-e)-e)) := by
        rw [show M^((1-e)-e) = M^(1-e)/M^e from rpow_sub m _ _,div_div_eq_mul_div]
        ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (div_le_div_of_nonneg_left p.le (by positivity) t) (by positivity) (by positivity)
  calc
    _ = A*C * (M^e * x^(28/43+e)) := by ring
    _ ≤ A*C * (x^e * x^(28/43+e)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (rpow_le_rpow m.le mx ep.le) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add p]
      exact mul_le_mul (le_add_of_nonneg_left ap.le)
        (rpow_le_rpow_of_exponent_le xp (by linarith)) (by positivity) (by positivity)

theorem all_lists : RosterStatement.conclusion := by
  intro η pos ε sp
  let e := min (ε/2) (1/2)
  have ep : 0 < e := lt_min (half_pos sp) (by norm_num)
  have el : e < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have cap : e+e ≤ ε := by linarith only [show e ≤ ε/2 from min_le_left ..]
  let u := min η 1
  have up : 0 < u := lt_min pos zero_lt_one
  obtain ⟨D,dp,r⟩ := moment (sub_pos.mpr el) (sub_lt_self _ ep)
  obtain ⟨A,ap,w⟩ := width dp up ep
  obtain ⟨C,cp,c⟩ := sample_cost ep
  refine ⟨A+A*C,by positivity,?_⟩
  filter_upwards [w,c] with X ok cost
  intro P pr S M mp mx
  obtain ⟨W,fit,high,cut⟩ := ok M mp mx
  have pay (T) := r P pr T M (zero_lt_one.trans_le mp)
  exact (shrink pr up (min_le_right ..) (min_le_left ..) cp dp (zero_lt_one.trans_le mp)
    high fit cut pay (cost P pr)).trans (price ap cp mp mx ep cap)

#print axioms price
#print axioms all_lists
end
end Roster

namespace RosterStatement

theorem result : conclusion := Roster.all_lists

#print axioms result
end RosterStatement
