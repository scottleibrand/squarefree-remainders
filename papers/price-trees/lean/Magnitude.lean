import Sweep

/-! Signs and absolute sizes of all internal coefficients. The bound
also allows a root bonus ranging up to the free endpoint. -/
namespace Ties
open Real Set Finset
noncomputable section

theorem birth_bounds {t x : ℝ} (ht : 0 < t) (hu : x ≤ 2/5*t*log 2) :
    -t ≤ soft t x - 2*log 2*t ∧ soft t x - 2*log 2*t ≤ -t/10 := by
  have p : (2:ℝ)/5 * log 2 < log (4/3) := by
    have h := log_lt_log (show (0:ℝ)<2^2 by norm_num)
      (show (2:ℝ)^2 < (4/3)^5 by norm_num)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith
  have h : exp (x/t) ≤ 4/3 :=
    (exp_le_exp.mpr (((div_le_iff₀ ht).mpr (by linarith : x ≤ 2/5*log 2*t)).trans p.le)).trans_eq
      (exp_log (by norm_num))
  have a := log_le_log (by positivity : 0 < 2+exp (x/t))
    (show 2+exp (x/t) ≤ 5/6*(2:ℝ)^2 by linarith)
  rw [log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at a
  have b : log (2+exp (x/t)) ≤ 2*log 2 - 1/10 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/6)]
  have c : log 2 ≤ log (2+exp (x/t)) := log_le_log (by norm_num) (by linarith [exp_pos (x/t)])
  unfold soft
  constructor
  · nlinarith [log_two_lt_d9]
  · linarith [mul_le_mul_of_nonneg_left b ht.le]

theorem gate_contract {t x c : ℝ} (ht : 0 < t) (hc : c ≤ 0)
    (h₁ : (x+c)/t ∈ band) (h₂ : x/t ∈ band) :
    c ≤ soft t (x+c) - soft t x ∧ soft t (x+c) - soft t x ≤ c/5 := by
  rcases hc.eq_or_lt with rfl|ne
  · simp
  have e : x+c < x := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (soft t) (fun z => gate (z/t))
    e (fun z _ => (soft_hasDerivAt ht z).continuousAt.continuousWithinAt)
    (fun z _ => soft_hasDerivAt ht z)
  obtain ⟨a,b⟩ := gate_limits (x:=u/t) ⟨h₁.1.trans ((div_le_div_iff_of_pos_right ht).mpr hu.1.le),
    ((div_le_div_iff_of_pos_right ht).mpr hu.2.le).trans h₂.2⟩
  change gate (u/t) = _ at he
  have h := (eq_div_iff (by linarith : x-(x+c) ≠ 0)).mp he
  constructor <;> nlinarith

structure Safe (p : Word → ℝ) (C : State) : Prop where
  low : ∀ a, -p a ≤ (C a).1
  high : ∀ a, (C a).1 ≤ 0
  vel : ∀ a, |(C a).2| ≤ 3*p a

variable {p f : Word → ℝ} {C : State}
theorem Safe.zero (H : Growth p) : Safe p 0 := by
  refine ⟨fun a => neg_nonpos.mpr (H.pos a).le,fun _ => le_rfl,?_⟩
  intro a
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact (mul_pos (by norm_num) (H.pos _)).le

theorem Safe.fst_lo (h : Safe p C) (w : Word) (k n : ℕ) :
    -part p w k n ≤ (part C w k n).1 := by
  rw [part,part,Prod.fst_sum,←sum_neg_distrib]
  exact sum_le_sum fun _ _ => h.low _

theorem Safe.fst_hi (h : Safe p C) (w : Word) (k n : ℕ) : (part C w k n).1 ≤ 0 := by
  rw [part,Prod.fst_sum]; exact sum_nonpos fun _ _ => h.high _

theorem Safe.snd_abs (h : Safe p C) (w : Word) (k n : ℕ) :
    |(part C w k n).2| ≤ 3*part p w k n := by
  rw [part,part,Prod.snd_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => h.vel _)

theorem Safe.inputs (H : Growth p) (h : Safe p C) (f : Word → ℝ) (j : Word) (k : ℕ) :
    (pathInput p f C j k).1 / p j ∈ band := by
  obtain ⟨a,b⟩ := H.bonus_limits j
  change (bonus p j + (part C j k j.length).1) / p j ∈ band
  constructor
  · apply (le_div_iff₀ (H.pos _)).mpr
    nlinarith [H.segment_sum j k,h.fst_lo j k j.length,log_two_gt_d9,H.pos j]
  · apply (div_le_iff₀ (H.pos _)).mpr
    nlinarith [h.fst_hi j k j.length,log_two_gt_d9,H.pos j]

theorem Safe.vel_path (H : Growth p) (h : Safe p C) (hf : ∀ u, |f u| ≤ p u)
    (j : Word) (k : ℕ) : |(pathInput p f C j k).2| ≤ 3*p j := by
  change |bonus f j + (part C j k j.length).2| ≤ _
  apply (abs_add_le _ _).trans
  linarith [H.bonus_tangent hf j,h.snd_abs j k j.length,H.segment_sum j k]

#print axioms gate_contract
#print axioms birth_bounds
#print axioms Safe.inputs
end
end Ties
