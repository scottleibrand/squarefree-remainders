import BendLaplace

/-! Spend a positive terminal exponential on a suffix. Only the sum of
the nonnegative charges matters, so either join may have zero charge. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace AiryODE.Bend
variable {s q : ℕ → ℝ} {t b C : ℝ} {i n : ℕ} {f : ℝ → ℝ}

def tip (t y : ℝ) := exp (t*y)
def total (q : ℕ → ℝ) (i n : ℕ) := ∑ j ∈ range n, q (i+j)
def debt (q : ℕ → ℝ) (i n : ℕ) (t : ℝ) := max 0 (t - total q i n)

theorem total_step (q : ℕ → ℝ) (i n : ℕ) :
    total q i (n+1) = q i + total q (i+1) n := by
  rw [total,total,sum_range_succ',Nat.add_zero,add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show i+(j+1)=i+1+j by omega]

theorem charge_left (hq : ∀ k, i ≤ k → k < i+n → 0 ≤ q k)
    (ht : 0 ≤ t) : 0 ≤ debt q i n t ∧ debt q i n t ≤ t := by
  have a : 0 ≤ total q i n :=
    sum_nonneg fun j hj => hq (i+j) (by omega) (Nat.add_lt_add_left (mem_range.mp hj) i)
  exact ⟨le_max_left _ _,max_le ht (sub_le_self _ a)⟩

theorem spend (h : 0 ≤ q i) (t : ℝ) (n : ℕ) :
    debt q (i+1) n t - q i ≤ debt q i (n+1) t := by
  rw [debt,debt,total_step]
  rcases max_choice 0 (t-total q (i+1) n) with e|e
  · rw [e]
    exact (sub_nonpos.mpr h).trans (le_max_left _ _)
  · rw [e]
    exact le_trans (le_of_eq (by ring : t-total q (i+1) n-q i=t-(q i+total q (i+1) n)))
      (le_max_right _ _)

theorem run_nn (nf : ∀ x, 0 ≤ f x) (s q : ℕ → ℝ) (i n : ℕ) (x : ℝ) :
    0 ≤ run s q f i n x := by
  induction n generalizing i x with
  | zero => exact nf _
  | succ n ih =>
    rw [run,step,kernel]
    exact Smoothing.cut_nn (fun _ => integral_nonneg
      (fun _ => Smoothing.arrival_nn _ (ih _) _)) x

theorem run_meas (mf : Measurable f) (hs : ∀ k, i ≤ k → k < i+n → 0 < s k)
    (q : ℕ → ℝ) : Measurable (run s q f i n) := by
  induction n generalizing i with
  | zero => exact mf
  | succ n ih =>
    let := noise_prob (hs i le_rfl (by omega))
    exact kernel_meas measurable_id _ (ih (i := i+1) (fun k l r => hs k (by omega) (by omega)))

theorem restart (hs : ∀ k, i ≤ k → k < i+n → 0 < s k ∧ s k ≤ b ∧ 0 ≤ q k)
    (ht : 0 ≤ t) (hb : t*b ≤ 1/2) (hc : 0 < C)
    (nf : ∀ y, 0 ≤ f y) (ub : ∀ y, 0 ≤ y → f y ≤ C * tip t y) (x : ℝ) (hx : 0 ≤ x) :
    run s q f i n x ≤ C * exp (n*(2*b^2*t^2)) * tip (debt q i n t) x := by
  induction n generalizing i x with
  | zero => simpa [debt,total,run,ht] using ub x hx
  | succ n ih =>
    obtain ⟨a,u,z⟩ := hs i le_rfl (by omega)
    have e := ih (i := i+1) (fun k l r => hs k (by omega) (by omega))
    obtain ⟨p,r⟩ := charge_left (q := q) (i := i) (n := n+1)
      (fun k l r => (hs k l r).2.2) ht
    have b' := (mul_le_mul r u a.le ht).trans hb
    rw [run]
    refine (step_exponential a u b' (spend z t n) (by positivity)
      (run_nn nf s q (i+1) n) e x).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p r 2)
        (by positivity))) (by positivity)) (exp_pos _).le

theorem terminal (hs : ∀ k, i ≤ k → k < i+n → 0 < s k ∧ s k ≤ b ∧ 0 ≤ q k)
    (ht : 0 ≤ t) (hb : t*b ≤ 1/2) (enough : t ≤ total q i n)
    (x : ℝ) (hx : 0 ≤ x) :
    run s q (tip t) i n x ≤ exp (n*(2*b^2*t^2)) := by
  have e : debt q i n t = 0 := max_eq_left (sub_nonpos.mpr enough)
  simpa only [e,one_mul,tip,zero_mul,exp_zero,mul_one] using
    restart hs ht hb zero_lt_one (f := tip t) (fun _ => (exp_pos _).le)
      (fun _ _ => by rw [one_mul]) x hx

#print axioms run_meas
#print axioms restart
#print axioms terminal
end AiryODE.Bend
