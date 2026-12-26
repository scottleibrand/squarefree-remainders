import PairDyadBuckets
import PairDyadCost

/-! Uniform positive dyadic box estimates imply the input to the
labelled comparison. The arithmetic reduction needs only β ≥ 1/2. -/
namespace PairDyad
open Finset Filter Real PairInput
open scoped Classical
noncomputable section

theorem transfer_half {β : ℝ} (lo : 1/2 ≤ β) (box : PairBox.bound β) :
    Positive β := by
  intro ε ep
  obtain ⟨C,cp,all⟩ := box (ε/2) (by positivity)
  have hcost := cost_pos (show 0 < ε/4 by positivity)
  refine ⟨(C+2)*(cost (ε/4))^2,by positivity,?_⟩
  filter_upwards [all,eventually_ge_atTop 1] with X h xp
  intro a b ab S hit
  rcases S.eq_empty_or_nonempty with e|⟨n,hn⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  let t : ℤ := (a:ℤ)-b
  have tn : t ≠ 0 := by unfold t; omega
  have tx : t.natAbs ≤ X := by
    obtain ⟨nx,an,bn,_⟩ := hit n hn
    unfold t
    omega
  obtain ⟨A,sz,ad⟩ := assign xp lo hit
  have good := clean_count (β:=β) (δ:=ε/2) (X:=X) (S:=A.filter (clean t)) cp h tn tx
    (fun p hp => ad p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have bad := bad_count (β:=β) (S:=A.filter (fun p => ¬ clean t p)) tn tx
    (fun p hp => ad p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  rw [← sz,← card_filter_add_card_filter_not (clean t),Nat.cast_add]
  exact (add_le_add good bad).trans (combine xp cp lo ep)

theorem transfer {β : ℝ} (lo : 5/8 ≤ β) (_hi : β ≤ 16/25) (box : PairBox.bound β) :
    Positive β :=
  transfer_half (by linarith) box

#print axioms transfer_half
#print axioms transfer
end
end PairDyad
