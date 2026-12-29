import MarkError
import TauTotal

/-! Normalize additive prime marks in the actual finite tilted law. -/
open Finset Filter Topology
noncomputable section
namespace DeltaLimit
open DivisorMean PrimeLogs

def primeMoment (n x j : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (Real.log p / Real.log x)^j

lemma primeMoment_eq (n x j : ℕ) : primeMoment n x j = P n j / Real.log x ^ j := by
  simp only [primeMoment, div_pow,← sum_div,P]

lemma primeMoment_prod (n x : ℕ) (J : List ℕ) :
    (J.map (primeMoment n x)).prod = mark (P n) J / Real.log x ^ J.sum := by
  induction J with
  | nil => simp
  | cons j J ih =>
    rw [List.map_cons,List.prod_cons,primeMoment_eq,ih,div_mul_div_comm,
      mark_cons,List.sum_cons,pow_add]

lemma primeMoment_normal (x : ℕ) (J : List ℕ) :
    (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * (J.map (primeMoment n x)).prod) =
    summ (F J) x / Real.log x ^ J.sum := by
  rw [summ, Nat.floor_natCast,Finset.sum_div]
  apply sum_congr rfl
  intro n _
  rw [primeMoment_prod,weight,one_mul,F_apply,T_apply,mul_div_assoc,tau]

theorem primeMoment_from_mean (J : List ℕ) {a : ℝ} (h : Mean (F J) (3+J.sum) a) :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * (J.map (primeMoment n x)).prod) / total (fun _ => 1) x)
      atTop (𝓝 (a / (1/Real.pi^2))) := by
  unfold Mean at h
  have t := (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).div total_limit (by positivity)
  apply t.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have ht := zero_lt_one.trans_le (total_ge_one hx.le)
  rw [primeMoment_normal,Pi.div_apply,Function.comp_apply,pow_add]
  field_simp

/-- Asymptotically no mass is lost by using distinct primes alone. -/
theorem primeMoment_one :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * ([1].map (primeMoment n x)).prod) / total (fun _ => 1) x)
      atTop (𝓝 1) := by
  have t := primeMoment_from_mean [1] first_mean
  rwa [div_self (by positivity : (1:ℝ)/Real.pi^2 ≠ 0)] at t

theorem primeMoment_first :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * primeMoment n x 1) / total (fun _ => 1) x)
      atTop (𝓝 1) := by
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using primeMoment_one

#print axioms primeMoment_from_mean
#print axioms primeMoment_one
#print axioms primeMoment_first

end DeltaLimit
