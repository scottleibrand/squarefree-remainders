import ScreenHigh

namespace Screen
open Finset Real BinaryLayer Spread ScreenStatement Representation
open PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {B k n : ℕ} {η : ℝ}

def testAbove (B y : ℕ) := ¬4 ∣ y ∧ hitAbove B y

lemma commute (b : 2 ≤ B) : compatible (testAbove B) := by
  refine ⟨fun _ h => h.1,fun r odd => ?_⟩
  constructor
  · rintro ⟨a,p,gt,pr,dv⟩
    have cop := (DigitLocal.coprime_two ⟨pr,b.trans_lt gt⟩).symm.pow_left 2
    exact ⟨(possible.2 _ odd).mp a,p,gt,pr,cop.dvd_of_dvd_mul_left dv⟩
  rintro ⟨a,p,gt,pr,dv⟩
  exact ⟨(possible.2 _ odd).mpr a,p,gt,pr,dvd_mul_of_dvd_right dv 2⟩

lemma above_eq (k n B : ℕ) :
    sampleRate (hitAbove B) k n = size (passes (testAbove B) k n) / D k n := by
  have e : (eligibleSets k n).filter (fun s => hitAbove B (n-value s)) =
      passes (testAbove B) k n := by
    ext s
    rw [eligibleSets,LayerStatement.trials_eq,mem_filter,mem_filter,passes_test]
    exact and_assoc
  rw [integral,flag_sum,e]

lemma above_odd (odd : Odd n) (B k : ℕ) :
    passes (testAbove B) k n = large B (H n) k n := by
  ext s
  rw [passes_test,large,mem_filter]
  refine ⟨fun ⟨m,a⟩ => ⟨m,a.2⟩,fun ⟨m,z⟩ => ⟨m,?_,z⟩⟩
  have x : s ∈ passes (fun r => ¬4 ∣ r) k n := by rw [possible_count odd];exact m
  exact (passes_test ..).mp x |>.2

lemma pull (b : 2 ≤ B) (np : 0 < n) (kp : 0 < k) :
    sampleRate (hitAbove B) k n =
    size (large B (H (base n)) (d k n) (base n)) / D (d k n) (base n) := by
  have odd : Odd (base n) := (PowerCounts.cases_core np).1
  rw [above_eq,(Terminal.forms np kp).1,size,size]
  have e : (passes (testAbove B) k n).card =
      (passes (testAbove B) (d k n) (base n)).card := (reduce (commute b) np kp).2.2.2
  rw [e,above_odd odd]

lemma positive (odd : Odd n) (lt : k < H n) : 0 < D k n := by
  rw [Buffer.possible odd]
  have l := floor_count (k:=k) (show 0 < H n by omega)
    (show 2^(H n) ≤ n from Nat.pow_log_le_self 2 odd.pos.ne')
  exact Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.choose_pos lt.le) (by omega)).trans_le l)

theorem all : ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ B₀ ≥ 2, few (error B₀ K η) := by
  obtain ⟨K,kp,law⟩ := two_sides
  refine ⟨K+2,by omega,?_⟩
  intro η ep
  obtain ⟨A,b,bad⟩ := law η ep
  refine ⟨A,b,PowerCounts.pullback (N:=0) bad bad ?_⟩
  rintro n np _ ⟨k,hk,le,err⟩
  have odd : Odd (base n) := (PowerCounts.cases_core np).1
  have eq : H n ≤ H (base n)+2 := (PowerCounts.lengths np).2.2
  have a : d k n ≤ k ∧ k ≤ d k n + 1 := by unfold d;split <;> omega
  suffices oddError A K η (base n) by
    by_cases div : 4 ∣ n
    · exact Or.inr ⟨div,this⟩
    exact Or.inl ⟨div,this⟩
  have fit : d k n + K ≤ H (base n) := by omega
  refine ⟨odd,d k n,by omega,fit,?_⟩
  have kpos : 0 < k := by omega
  have dp := positive odd (show d k n < H (base n) by omega)
  rcases err with z|⟨B,ge,no⟩
  · exact False.elim (dp.ne' ((Terminal.forms np kpos).1.symm.trans z))
  by_contra! small
  apply no
  apply applies ge
  rw [pull b np kpos,div_le_iff₀ (by positivity),Buffer.possible odd]
  exact small

#print axioms all
end
end Screen
