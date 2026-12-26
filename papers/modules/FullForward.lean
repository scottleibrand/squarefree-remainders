import FullEdge
import FullTail

/-! A single cutoff works simultaneously for all positive weights leaving
at least two powers unused, and for all prime-square record events. -/
namespace FullScreen
open Finset Filter Real ShiftGap ShiftGap.Rankin PowerStatement JointStatement
open Slope FullStatement ScreenStatement ExceptionQuestion BinaryLayer Spread
open scoped Classical
noncomputable section
variable {a δ η : ℝ} {n h k K B : ℕ}

theorem reliable (mass : finiteMass) : full := by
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
  refine ⟨B,bp.trans ab,combine (R:=FullStatement.free B) (b:=a) (δ:=δ) (K:=K) u
    (fun _ w => combine_lines K w (fun _ z => FullScreen.lines (bp.trans ab) dp al t z)) ?_⟩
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

#print axioms reliable
end
end FullScreen
