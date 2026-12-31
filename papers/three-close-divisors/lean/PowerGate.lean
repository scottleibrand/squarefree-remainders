import AiryStop

namespace PowerGate
open AiryClock Real MeasureTheory Set Finset
noncomputable section

structure Gate (w : ℝ) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ w
  score : ℝ → ℝ
  law : Likelihood score

def soft (δ a t : ℝ) := exp (δ*(t-a-|t-a|))

theorem soft_law {δ : ℝ} (hd : 0 ≤ δ) (a : ℝ) : Likelihood (soft δ a) := by
  constructor
  · intro x y h
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hd
    have r := abs_add_le (x-a) (y-x)
    rw [abs_of_nonneg (sub_nonneg.mpr h),show x-a+(y-x)=y-a by ring] at r
    linarith
  · exact fun _ => (exp_pos _).le
  · exact fun t => exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr (le_abs_self _)))

theorem both {f g : ℝ → ℝ} (hf : Likelihood f) (hg : Likelihood g) :
    Likelihood (fun t => f t * g t) := by
  exact ⟨fun x y h => mul_le_mul (hf.mono h) (hg.mono h) (hg.pos _) (hf.pos _),
    fun x => mul_nonneg (hf.pos x) (hg.pos x),
    fun x => (mul_le_of_le_one_right (hf.pos x) (hg.bound x)).trans (hf.bound x)⟩

/-- The accumulated rate surcharge W is the sum of all pending soft penalties. -/
theorem factor {v : ℝ} (hv : 0 < v) (W z a : ℕ → ℝ) (u : ℕ → ℝ) (n : ℕ)
    (hz : ∀ i, u (i+1) = u i + z i)
    (hw : ∀ i, 0 ≤ W i) :
    (∏ i ∈ range n, gap v (z i)*exp (-(W i-W (i+1))*|u (i+1)-a i|)) =
      ((∏ i ∈ range n, v/(v+W i)) *
        exp (W n*u n-W 0*u 0+∑ i ∈ range n, (W i-W (i+1))*a i)) *
      ∏ i ∈ range n, gap (v+W i) (z i)*soft (W i-W (i+1)) (a i) (u (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ,prod_range_succ,sum_range_succ,ih]
    have single : gap v (z n)*exp (-(W n-W (n+1))*|u (n+1)-a n|) =
        v/(v+W n)*exp (W (n+1)*u (n+1)-W n*u n+(W n-W (n+1))*a n) *
        (gap (v+W n) (z n)*soft (W n-W (n+1)) (a n) (u (n+1))) := by
      unfold gap soft
      have he : -v*z n + -(W n-W (n+1))*|u (n+1)-a n| =
          (W (n+1)*u (n+1)-W n*u n+(W n-W (n+1))*a n) +
          (-(v+W n)*z n+(W n-W (n+1))*(u (n+1)-a n-|u (n+1)-a n|)) := by rw [hz];ring
      rw [mul_assoc v,← exp_add,he,exp_add,exp_add (-(v+W n)*z n)]
      have h : 0 < v+W n := by linarith [hw n]
      field_simp
    rw [single, show W (n+1)*u (n+1)-W 0*u 0+
        ((∑ i ∈ range n, (W i-W (i+1))*a i)+(W n-W (n+1))*a n) =
        (W n*u n-W 0*u 0+∑ i ∈ range n, (W i-W (i+1))*a i) +
        (W (n+1)*u (n+1)-W n*u n+(W n-W (n+1))*a n) by ring]
    conv_rhs => rw [exp_add]
    ring

variable {w : ℝ}
def acceptG (G : ℕ → Gate w) : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 1
  | n+1,i,t => ∫ s in Set.Ioi 0, gap (G i).rate s *
      ((G i).score (t+s)*acceptG G n (i+1) (t+s))

theorem acceptG_law (G : ℕ → Gate w) (n i : ℕ) : Likelihood (acceptG G n i) := by
  induction n generalizing i with
  | zero => exact ⟨fun _ _ _ => le_rfl,fun _ => zero_le_one,fun _ => le_rfl⟩
  | succ n ih => exact pass (G i).pos (both (G i).law (ih _))

theorem far {logP common M tail h : ℝ} (hm : 0 ≤ M) (hh : h ≤ 114/1000)
    (surv : logP ≤ common + (h-1/8)*M)
    (localized : logP ≤ common + h*M-tail) :
    logP ≤ common - 19/4000*M - tail/20 := by
  linarith [mul_le_mul_of_nonneg_right hh hm]
end
end PowerGate
#print axioms PowerGate.soft_law
#print axioms PowerGate.factor
#print axioms PowerGate.acceptG_law
#print axioms PowerGate.far
