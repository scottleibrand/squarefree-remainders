import Rigidity.PressProof

/-! For the limiting bottom price comparison, full branches only pay a
unit KL charge. A genuinely missing child still pays twice its parent's
price. The rational slack is uniform. -/
namespace Rigidity
open Real Finset
open scoped Classical
noncomputable section
variable {z s x : ℝ}

def tiedG (x : ℝ) := pressG (7/5*x)/(7/5)

theorem tiedG_lower (hx : 0 ≤ x) : x - x^2/2 ≤ tiedG x := by
  unfold tiedG
  have h := pressG_lower (by positivity : 0 ≤ 7/5*x)
  ring_nf at h ⊢
  linarith

theorem tiedG_upper (x : ℝ) : tiedG x ≤ x := by
  unfold tiedG
  linarith [pressG_upper (7/5*x)]

theorem tiedReserve {E L D r s : ℝ}
    (lo : 8/100 ≤ E) (hi : E ≤ 39/100)
    (hr : r ≤ 1/2) (hs : 0 ≤ s) (ht : s ≤ 28/100)
    (hE : D+s*r-s^2/8 ≤ E) (hL : E-E^2/2 ≤ L) :
    E ≤ (2)*(28/100) ∧
    D+(s+28/1000)*r ≤ (3/2)*L ∧
    D+(s+28/1000)*r ≤ (2)*(28/1000)+E ∧
    D+(s+28/1000)*r ≤ 2*(2)*(28/1000)+L := by
  have hsq : s^2 ≤ (28/100:ℝ)^2 := by nlinarith
  have hgap : D+(s+28/1000)*r ≤ E+(28/100:ℝ)^2/8+28/1000/2 := by linarith
  have hquad : 3/100 ≤ 1/2*E-3/4*E^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have hmax : E^2 ≤ (39/100:ℝ)^2 := by nlinarith
  norm_num at hL hquad
  refine ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

theorem tiedCosts (hz : 0 ≤ z) (hu : z ≤ log 2 / (7/5))
    (hs : 0 ≤ s) (ht : s ≤ 28/100) :
    let E := pressD (z-s)
    let L := tiedG E
    let M := pressD z+(s+28/1000)*pressR z
    0 ≤ E ∧ E ≤ (2)*(28/100) ∧ 0 ≤ L ∧ L ≤ E ∧
      M ≤ (3/2)*L ∧ M ≤ (2)*(28/1000)+E ∧ M ≤ 2*(2)*(28/1000)+L := by
  have hz' : z ≤ 1/2 := by linarith [log_two_lt_d9]
  have lo := pressD_lower (show z-s ≤ 1/2 by linarith)
  have hi := pressD_upper (show -(28/100) ≤ z-s by linarith)
  have hr : pressR z ≤ 1/2 := by
    unfold pressR
    rw [div_le_iff₀ (by positivity)]
    linarith [(exp_le_exp.mpr hz').trans
      (exp_le_two_add_div_two_sub (by norm_num) (by norm_num))]
  have h := tiedReserve lo hi hr hs ht (pressD_taylor z hs) (tiedG_lower (by linarith))
  refine ⟨by linarith,h.1,?_,tiedG_upper _,h.2⟩
  linarith [tiedG_lower (x:=pressD (z-s)) (by linarith),
    mul_nonneg (show 0 ≤ pressD (z-s) by linarith)
      (sub_nonneg.mpr (show pressD (z-s) ≤ 1 by linarith))]


def tiedCredit (missing : Prop) (X x R : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
  (if missing then X ≤ 1/2 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 28/100 →
        (2)*((28/1000)*X+s*(X-x)) ≤ R
   else x = X ∧ 0 ≤ R)

variable {a b : Prop} {X x Y y R S E L M : ℝ}

private theorem tiedCredit_use (ha : tiedCredit a X x R)
    (hY : 0 ≤ Y) (hY' : Y ≤ 1) (hL : 0 ≤ L) (hl : L ≤ (2)*(28/100)) :
    (if a then (2)*(28/1000)*X else 0) + L*X*Y ≤ R + L*x*Y := by
  have h := ha.2.2.2.2
  by_cases e : a
  · rw [ite_eq_left e] at h ⊢
    have hy : L * Y ≤ L := mul_le_of_le_one_right hL hY'
    have h' := h.2 (L*Y/(2)) (by positivity) (by linarith)
    linarith
  rw [ite_eq_right e] at h ⊢
  rw [h.1,zero_add]
  exact le_add_of_nonneg_left h.2

theorem tiedCredit_nonneg (ha : tiedCredit a X x R) : 0 ≤ R := by
  have h := ha.2.2.2.2
  split at h
  · linarith [ha.1,h.2 0 le_rfl (by norm_num)]
  exact h.2

private theorem tiedCredit_pair (ha : tiedCredit a X x R) (hb : tiedCredit b Y y S)
    (h : a ∨ b) (hL : 0 ≤ L) (hl : L ≤ (2)*(28/100))
    (h₁ : ¬(X ≤ 1/2 ∧ Y ≤ 1/2) → M ≤ (2)*(28/1000)+L)
    (h₂ : X ≤ 1/2 → Y ≤ 1/2 → M ≤ 2*(2)*(28/1000)+L) :
    M*X*Y ≤ R+S+L*x*y := by
  have l := tiedCredit_use ha hb.1 hb.2.1 hL hl
  have r := tiedCredit_use hb ha.2.2.1 ha.2.2.2.1 hL hl
  have hx := ha.1
  have hy := hb.1
  have goal : (M-L)*X*Y ≤ (if a then (2)*(28/1000)*X else 0) +
      (if b then (2)*(28/1000)*Y else 0) := by
    by_cases e : a
    · have xh := ha.2.2.2.2
      rw [ite_eq_left e] at xh ⊢
      have lh : M-L ≤ (2)*(28/1000) ∨ (Y ≤ 1/2 ∧ M-L ≤ 2*(2)*(28/1000)) := by
        rcases le_or_gt Y (1/2) with h'|h'
        · exact Or.inr ⟨h',by linarith [h₂ xh.1 h']⟩
        exact Or.inl (by linarith [h₁ (fun e => h'.not_ge e.2)])
      have t : (M-L)*Y ≤ (2)*(28/1000) := by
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
      have t : (M-L)*X ≤ (2)*(28/1000) := by
        rcases le_or_gt X (1/2) with h'|h'
        · nlinarith [mul_le_mul_of_nonneg_right
            (show M-L ≤ 2*(2)*(28/1000) by linarith [h₂ h' yh.1]) hx]
        nlinarith [mul_le_mul_of_nonneg_right (show M-L ≤ (2)*(28/1000) by linarith [h₁ (fun e => h'.not_ge e.1)])
          hx,ha.2.1]
      exact mul_le_mul_of_nonneg_right t hy
  linarith

theorem tiedBudget (ha : tiedCredit a X x R) (hb : tiedCredit b Y y S)
    {z s : ℝ} (hz : 0 ≤ z) (hu : z ≤ log 2 / (7/5))
    (hs : 0 ≤ s) (ht : s ≤ 28/100) :
    let E := pressD (z-s)
    let L := tiedG E
    (pressD z+(s+28/1000)*pressR z)*X*Y ≤ R+S+pressFactor a b X Y E L*x*y := by
  obtain ⟨le,he,lo,gl,m₁,m₂,m₃⟩ := tiedCosts hz hu hs ht
  dsimp [pressFactor]
  split
  next h =>
    split
    next g =>
      exact tiedCredit_pair ha hb h lo (gl.trans he) (fun t => (t g).elim) (fun _ _ => m₃)
    next g =>
      exact tiedCredit_pair ha hb h le he (fun _ => m₂) (fun a b => (g ⟨a,b⟩).elim)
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
