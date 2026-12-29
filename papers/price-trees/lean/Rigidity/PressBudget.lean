import Rigidity.PressCosts

/-! Scalar bookkeeping for one induction step. The residual credit is
measured in units of the parent price after paying any reference KL cost. -/
namespace Rigidity
open Real
open scoped Classical
noncomputable section

def pressCredit (missing : Prop) (X x R : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
  (if missing then X ≤ 1/2 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 28/100 →
        (7/5)*((28/1000)*X+s*(X-x)) ≤ R
   else x = X ∧ 0 ≤ R)

variable {a b : Prop} {X x Y y R S E L M : ℝ}

private theorem pressCredit_use (ha : pressCredit a X x R)
    (hY : 0 ≤ Y) (hY' : Y ≤ 1) (hL : 0 ≤ L) (hl : L ≤ (7/5)*(28/100)) :
    (if a then (7/5)*(28/1000)*X else 0) + L*X*Y ≤ R + L*x*Y := by
  have h := ha.2.2.2.2
  by_cases e : a
  · rw [ite_eq_left e] at h ⊢
    have hy : L * Y ≤ L := mul_le_of_le_one_right hL hY'
    have h' := h.2 (L*Y/(7/5)) (by positivity) (by linarith)
    linarith
  rw [ite_eq_right e] at h ⊢
  rw [h.1,zero_add]
  exact le_add_of_nonneg_left h.2

theorem pressCredit_nonneg (ha : pressCredit a X x R) : 0 ≤ R := by
  have h := ha.2.2.2.2
  split at h
  · linarith [ha.1,h.2 0 le_rfl (by norm_num)]
  exact h.2

private theorem pressCredit_pair (ha : pressCredit a X x R) (hb : pressCredit b Y y S)
    (h : a ∨ b) (hL : 0 ≤ L) (hl : L ≤ (7/5)*(28/100))
    (h₁ : ¬(X ≤ 1/2 ∧ Y ≤ 1/2) → M ≤ (7/5)*(28/1000)+L)
    (h₂ : X ≤ 1/2 → Y ≤ 1/2 → M ≤ 2*(7/5)*(28/1000)+L) :
    M*X*Y ≤ R+S+L*x*y := by
  have l := pressCredit_use ha hb.1 hb.2.1 hL hl
  have r := pressCredit_use hb ha.2.2.1 ha.2.2.2.1 hL hl
  have hx := ha.1
  have hy := hb.1
  have goal : (M-L)*X*Y ≤ (if a then (7/5)*(28/1000)*X else 0) +
      (if b then (7/5)*(28/1000)*Y else 0) := by
    by_cases e : a
    · have xh := ha.2.2.2.2
      rw [ite_eq_left e] at xh ⊢
      have lh : M-L ≤ (7/5)*(28/1000) ∨ (Y ≤ 1/2 ∧ M-L ≤ 2*(7/5)*(28/1000)) := by
        rcases le_or_gt Y (1/2) with h'|h'
        · exact Or.inr ⟨h',by linarith [h₂ xh.1 h']⟩
        exact Or.inl (by linarith [h₁ (fun e => h'.not_ge e.2)])
      have t : (M-L)*Y ≤ (7/5)*(28/1000) := by
        rcases lh with t|⟨g,t⟩
        · nlinarith [mul_le_mul_of_nonneg_right t hy,hb.2.1]
        nlinarith [mul_le_mul_of_nonneg_right t hy]
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right t hx).trans
        (le_add_of_nonneg_right (by split; positivity; exact le_rfl))
    · have e' := h.resolve_left e
      have yh := hb.2.2.2.2
      rw [ite_eq_left e'] at yh ⊢
      rw [ite_eq_right e,zero_add]
      have t : (M-L)*X ≤ (7/5)*(28/1000) := by
        rcases le_or_gt X (1/2) with h'|h'
        · nlinarith [mul_le_mul_of_nonneg_right
            (show M-L ≤ 2*(7/5)*(28/1000) by linarith [h₂ h' yh.1]) hx]
        nlinarith [mul_le_mul_of_nonneg_right (show M-L ≤ (7/5)*(28/1000) by linarith [h₁ (fun e => h'.not_ge e.1)])
          hx,ha.2.1]
      exact mul_le_mul_of_nonneg_right t hy
  linarith

def pressFactor (a b : Prop) (X Y E L : ℝ) :=
  if a ∨ b then (if X ≤ 1/2 ∧ Y ≤ 1/2 then L else E) else (3/2)*L

theorem pressBudget (ha : pressCredit a X x R) (hb : pressCredit b Y y S)
    {z s : ℝ} (hz : 0 ≤ z) (hu : z ≤ log 2 / (7/5))
    (hs : 0 ≤ s) (ht : s ≤ 28/100) :
    let E := pressD (z-s)
    let L := pressG E
    (pressD z+(s+28/1000)*pressR z)*X*Y ≤ R+S+pressFactor a b X Y E L*x*y := by
  obtain ⟨le,he,lo,gl,m₁,m₂,m₃⟩ := pressCosts hz hu hs ht
  dsimp [pressFactor]
  split
  next h =>
    split
    next g =>
      exact pressCredit_pair ha hb h lo (gl.trans he) (fun t => (t g).elim) (fun _ _ => m₃)
    next g =>
      exact pressCredit_pair ha hb h le he (fun _ => m₂) (fun a b => (g ⟨a,b⟩).elim)
  next h =>
    obtain ⟨ea,eb⟩ := not_or.mp h
    have xa := ha.2.2.2.2
    have yb := hb.2.2.2.2
    rw [ite_eq_right ea] at xa
    rw [ite_eq_right eb] at yb
    rw [xa.1,yb.1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m₁ ha.1) hb.1).trans
      (le_add_of_nonneg_left (add_nonneg xa.2 yb.2))

end
end Rigidity
