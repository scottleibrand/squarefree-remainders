import PrimeLawBasic
import ScreenConclusion

/-! Transport every event to the exact count on the odd input.
The reduction keeps the odd prime square divisors unchanged. -/
namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement PowerStatement JointStatement
open BinaryLayer DigitDPStatement
open scoped Classical
noncomputable section
variable {B k n : ℕ}

def wanted (B : ℕ) (E : Event) (y : ℕ) := ¬4 ∣ y ∧ clip B E y

lemma doubled (r : ℕ) (o : Odd r) : hits (2*r) = hits r := by
  funext p
  apply propext
  constructor
  · rintro ⟨pr,dv⟩
    have gt : 2 < p := by
      have l := pr.two_le
      by_contra! bad
      have e : p=2 := by omega
      rw [e] at dv
      rw [Nat.odd_iff] at o
      norm_num at dv
      omega
    exact ⟨pr,((DigitLocal.coprime_two ⟨pr,gt⟩).symm.pow_left 2).dvd_of_dvd_mul_left dv⟩
  rintro ⟨pr,dv⟩
  exact ⟨pr,dvd_mul_of_dvd_right dv 2⟩

lemma keep (B : ℕ) (E : Event) : compatible (wanted B E) := by
  refine ⟨fun _ h => h.1,fun r o => ?_⟩
  simp only [wanted,clip,doubled r o,possible.2 r o]

lemma coincides (o : Odd n) (B : ℕ) (E : Event) :
    wanted B E n ↔ test B E n := by
  have t : ¬4 ∣ n := by rw [Nat.odd_iff] at o;omega
  have e : (fun p => p ≤ B ∧ hits n p) = probe B (n:ZMod (period B)) := by
    funext p
    apply propext
    rw [cast_probe (fun _ => divides),member,hits]
    constructor
    · rintro ⟨le,pr,dv⟩
      have low := pr.two_le
      refine ⟨⟨?_,le,pr⟩,dv⟩
      by_contra! bad
      rw [show p = 2 by omega] at dv
      exact t dv
    exact fun ⟨⟨_,le,pr⟩,dv⟩ => ⟨le,pr,dv⟩
  rw [wanted,clip,e,and_iff_right t]
  rfl

lemma query_eq (o : Odd n) (B k : ℕ) (E : Event) :
    (passes (wanted B E) k n).card = query (test B E) (H n) k n := by
  rw [(DigitDP.exact _ _ _ _).2,LayerStatement.trials_eq]
  congr 1
  ext s
  rw [passes_test,mem_filter]
  apply and_congr_right
  intro v
  obtain ⟨m,lt⟩ := mem_filter.mp v
  exact coincides (Nat.Odd.sub_even lt.le o (even_value _ (layer_mem.mp m).1)) B E

theorem exact : compute := by
  intro B E k n kp np
  have eq : (eligibleSets k n).filter (fun s => clip B E (n-value s)) =
      passes (wanted B E) k n := by
    ext s
    rw [eligibleSets,LayerStatement.trials_eq,mem_filter,mem_filter,passes_test]
    exact and_assoc
  have e : (passes (wanted B E) k n).card =
      (passes (wanted B E) (d k n) (base n)).card := (reduce (keep B E) np kp).2.2.2
  rw [Screen.integral,Spread.flag_sum,eq,Spread.size,e,query_eq (n:=base n) (PowerCounts.cases_core np).1]

theorem local_law : fixed := by
  intro B η ep
  obtain ⟨a,ap,g⟩ := DigitDP.uniform _ (odd B) _ ep
  refine ⟨a+2,by omega,?_⟩
  intro k n np hk le
  have kp : 0 < k := by omega
  have h : H n ≤ H (base n)+2 := (PowerCounts.lengths np).2.2
  have b : d k n ≤ k ∧ k ≤ d k n + 1 := by unfold d;split <;> omega
  have o : Odd (base n) := (PowerCounts.cases_core np).1
  obtain ⟨p,u⟩ := g (H (base n)) (d k n) (base n) (Nat.pow_log_le_self _ o.pos.ne')
    (by omega) (by omega)
  have den : D k n = (LayerStatement.trials (H (base n)) (d k n) (base n)).card := by
    rw [(Terminal.forms np kp).1,Buffer.possible o,LayerStatement.trials_eq]
  refine ⟨by rwa [den],fun E => ?_⟩
  rw [exact B E k n kp np,den]
  exact u (test B E)

#print axioms exact
#print axioms local_law
end
end PrimeLaw
