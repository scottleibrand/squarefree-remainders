import PairEndRows
import FullConclusion

/-! A cutoff for all odd-input hit records at the improved exponent
is equivalent to convergence of the reciprocal-order sum. -/
namespace PairEnd
open Finset Filter Real ShiftGap ShiftGap.Rankin PowerStatement JointStatement
open Slope FullStatement ScreenStatement ExceptionQuestion BinaryLayer Spread FullScreen
open scoped Classical
noncomputable section

def accurate (z : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ B ≥ 2, atMost (Probe.total (FullStatement.bad B η)) z

theorem uniform_cutoff {z : ℝ} (floor : 423/709 ≤ z) (law : PairInput.Labelled z)
    (mass : finiteMass) : accurate z := by
  intro η ep
  obtain ⟨K,_,mid⟩ := ScreenStatement.result.2.2
  obtain ⟨A,bp,u⟩ := mid η ep
  obtain ⟨a,lo,al⟩ := exists_between (show max 0 (1-η) < 1 from
    max_lt (by norm_num) (sub_lt_self _ ep))
  obtain ⟨ap,low⟩ := max_lt_iff.mp lo
  obtain ⟨B,ab,t⟩ := tails mass (half_pos (sub_pos.mpr al)) A
  let δ := (a-(1-η))/(8*((K:ℝ)+1))
  have dp : 0 < δ := div_pos (sub_pos.mpr low) (by positivity)
  have e : 1-η ≤ a - 8*δ*(K+1) := by
    have mul := div_mul_cancel₀ (a-(1-η)) (show (8:ℝ)*(K+1) ≠ 0 by positivity)
    unfold δ;linarith only [mul]
  have small := line_tail_for (fun P => ∀ p ∈ P, B < p) dp (decay al t _)
  have low := small.mono fun L w W sz =>
    w W sz _ (FullScreen.primes B (2^(L+1))) (FullScreen.above B _)
  refine ⟨B,bp.trans ab,unite (R:=FullStatement.free B) (b:=a) (δ:=δ) (K:=K) floor u
    (fun _ w => join_rows K w (fun _ ep =>
      row_cost (by linarith only [floor]) law (FullScreen.rows B)
        (FullScreen.primes B) (FullScreen.visible (bp.trans ab)) low ep)) ?_⟩
  obtain ⟨L,lt⟩ := exists_nat_gt ((K:ℝ)/δ)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (4*K)] with h hl big
  intro n m z ok
  have dk : (K:ℝ) ≤ δ*h := (div_le_iff₀' dp).mp (lt.le.trans (Nat.cast_le.mpr hl))
  obtain ⟨odd,k,p,fit,err⟩ := z
  have ht := Probe.actual_height m odd
  by_cases side : k ≤ K ∨ h-k ≤ K
  · obtain ⟨den,good⟩ := edge odd ht p (by omega) big dk ap al.le dp ok side e
    rcases err with eq|⟨Y,y,no⟩
    · omega
    exact False.elim (no (Screen.applies y good))
  push Not at side
  refine ⟨k,by omega,by omega,err.imp_right ?_⟩
  rintro ⟨Y,y,no⟩
  exact ⟨Y,ab.trans y,no⟩

theorem cutoff : finiteMass ↔ accurate (5/8) := by
  refine ⟨uniform_cutoff (by norm_num) PairInput.five_eighths,fun ok => ?_⟩
  apply FullScreen.necessary
  apply FullScreen.once
  intro η ep
  obtain ⟨B,bp,u⟩ := ok η ep
  exact ⟨B,bp,fun γ gp => u γ (by linarith only [gp])⟩

#print axioms uniform_cutoff
#print axioms cutoff
end
end PairEnd
