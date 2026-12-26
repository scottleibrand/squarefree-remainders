import SlopeStatement
import SlopeSharp

/-! An eventual arithmetic progression rules out every power saving. -/
namespace Slope
open Filter Finset Real ExceptionQuestion SlopeStatement PowerStatement
open scoped Classical
noncomputable section

lemma unsaved {D b : ℕ} (dp : 0 < D) {P : ℕ → Prop}
    (all : ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] → P n) :
    ¬saving (Probe.total P) := by
  rintro ⟨β,lt,C,cp,h⟩
  obtain ⟨N,l⟩ := eventually_atTop.mp all
  let B := b + D*(N+1)
  have gt : N < B := by
    have w := Nat.le_mul_of_pos_left (N+1) dp
    unfold B; omega
  let A := B+D
  have ap : 0 < A := by unfold A;omega
  have lim := (tendsto_rpow_atTop (sub_pos.mpr lt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨t,tp,ex⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (eventually_gt_atTop (C*(A:ℝ)^β)))).exists
  let g := fun i => B+D*i
  have inj : Function.Injective g := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel eq)
  have sub : (range t).image g ⊆ (Icc 1 (A*t)).filter P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ B+D*i; omega,?_⟩,
      l _ (by change N ≤ B+D*i; omega) ?_⟩
    · rw [show A=B+D from rfl,Nat.add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ tp)
        (Nat.mul_le_mul_left _ (mem_range.mp hi).le)
    apply Nat.ModEq.symm
    rw [show g i = b + D*(N+1+i) by simp [g,B,mul_add,add_assoc],
      Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact dvd_mul_right ..
  have bound : (t:ℝ) ≤ C*((↑(A*t):ℝ)^β) := by
    have i := card_le_card sub
    rw [card_image_of_injOn inj.injOn,card_range] at i
    exact (Nat.cast_le.mpr i).trans (h (A*t) (by change 0 < A*t; positivity))
  change C*(A:ℝ)^β < (t:ℝ)^(1-β) at ex
  rw [rpow_sub (by positivity),rpow_one] at ex
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),← mul_assoc] at bound
  exact ((lt_div_iff₀ (by positivity)).mp ex).not_ge bound

theorem exceeds {a : ℝ} (hi : ShiftGap.Envelope.θ < a) :
    (∃ D b : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] → single a n) ∧
    ¬saving (Probe.total (single a)) ∧ ¬saving (Probe.total (deficit a)) := by
  obtain ⟨D,b,dp,ok⟩ := above hi
  refine ⟨⟨D,b,dp,ok⟩,unsaved dp (b:=b) (P:=single a) ok,unsaved dp (b:=b) ?_⟩
  filter_upwards [ok] with n s eq
  obtain ⟨odd,fit,f⟩ := s eq
  exact ⟨odd,1,le_rfl,fit,f⟩

#print axioms unsaved
#print axioms exceeds
end
end Slope
