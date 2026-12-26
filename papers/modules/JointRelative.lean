import JointCost

/-! One exceptional set works for all sufficiently large k bounded
away from the top of the binary expansion by any fixed proportion. -/
namespace JointCounts
open Finset Spread Representation Real Filter
open scoped Classical
noncomputable section
variable {η : ℝ}

def accurate (η : ℝ) (H k n : ℕ) :=
  0 < (BinaryLayer.viable H k n).card ∧
  |((BinaryLayer.good H k n).card:ℝ)/(BinaryLayer.viable H k n).card - 8/π^2| ≤ η

theorem all_odd (c : ℕ) (cp : 0 < c) (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∃ E : ℕ → Prop, negligible E ∧ ∀ n : ℕ, Odd n → ¬ E n →
      ∀ k ≥ K, let H := Nat.log 2 n
        k ≤ H → H ≤ c*(H-k) → accurate η H k n := by
  let δ := η/c/3
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨L,h⟩ := transfer c cp dp
  obtain ⟨B,hB,e⟩ := ((eventually_ge_atTop L).and
    (Metric.tendsto_nhds.mp DigitLocal.expected_limit δ dp)).exists
  rw [Real.dist_eq] at e
  obtain ⟨J,jp,E,few,tail⟩ := h B hB
  obtain ⟨D,_,small⟩ := BinaryLayer.finite_sieve B dp
  refine ⟨J+c*D+D,by omega,E,few,?_⟩
  intro n odd ok k lo H kh room
  have hi : k+D ≤ H := by
    have le : c*D ≤ c*(H-k) := (show c*D ≤ H by omega).trans room
    have := Nat.le_of_mul_le_mul_left le cp
    omega
  have up := BinaryLayer.plenty (k:=k) (H:=H) (by omega) (Nat.pow_log_le_self 2 odd.pos.ne') room
  refine BinaryLayer.to_relative ep cp kh up ?_
  have est := BinaryLayer.assembly B H k n e.le dp (small H k n (by omega) hi)
    (tail n odd ok k (by omega) kh room)
  rwa [show 3*δ=η/c by unfold δ;ring] at est

def admissible (k n : ℕ) := LayerStatement.eligible (Nat.log 2 n) k n
def success (k n : ℕ) := LayerStatement.wins (Nat.log 2 n) k n
def proportion (k n : ℕ) := (success k n:ℝ)/admissible k n

lemma reduced_counts {k n : ℕ} (np : 0 < n) (kp : 0 < k) :
    let m := PowerCounts.core n
    let d := AllMultipleQuestion.dimension k n
    success k n = (BinaryLayer.good (Nat.log 2 m) d m).card ∧
    admissible k n = (BinaryLayer.viable (Nat.log 2 m) d m).card := by
  obtain ⟨odd,_,_,w⟩ := BinaryLayer.reduce BinaryLayer.square np kp
  have pl := (BinaryLayer.reduce BinaryLayer.possible np kp).2.2.2
  rw [LayerStatement.pass_good,LayerStatement.pass_good] at w
  rw [BinaryLayer.possible_count odd] at pl
  unfold success admissible
  rw [LayerStatement.elig_eq]
  exact ⟨w,pl⟩

def bad (c K : ℕ) (η : ℝ) (n : ℕ) := ∃ k ≥ K, let H := Nat.log 2 n
    k ≤ H ∧ H ≤ c*(H-k) ∧ (admissible k n = 0 ∨ η < |proportion k n - 8/π^2|)

theorem all_inputs (c : ℕ) (cp : 0 < c) (ep : 0 < η) :
    ∃ K : ℕ, 1 < K ∧ negligible (bad c K η) := by
  obtain ⟨J,_,E,few,ok⟩ := all_odd (2*c) (by omega) ep
  refine ⟨J+4*c+2,by omega,PowerCounts.pullback (N:=0) few few ?_⟩
  rintro n np _ ⟨k,lo,kh,space,err⟩
  let H := Nat.log 2 n
  let m := PowerCounts.core n
  let h := Nat.log 2 m
  let d := AllMultipleQuestion.dimension k n
  have hd : d ≤ k ∧ k ≤ d+1 := by unfold d AllMultipleQuestion.dimension;split <;> omega
  obtain ⟨_,le,big⟩ := PowerCounts.lengths np
  change h ≤ H at le
  change H ≤ h+2 at big
  change k ≤ H at kh
  change H ≤ c*(H-k) at space
  have room : h ≤ 2*c*(h-d) := by
    have t := Nat.mul_le_mul_left c (show H-k ≤ (h-d)+2 by omega)
    rw [mul_add,mul_comm c 2] at t
    rw [mul_assoc]
    omega
  have dd : d ≤ h := by
    by_contra! u
    rw [Nat.sub_eq_zero_of_le u.le,mul_zero] at room
    omega
  suffices E m by
    by_cases div : 4 ∣ n
    · exact Or.inr ⟨div,this⟩
    exact Or.inl ⟨div,this⟩
  by_contra good
  have a := ok m (PowerCounts.cases_core np).1 good d (by omega) dd room
  obtain ⟨w,v⟩ := reduced_counts (k:=k) np (by omega)
  unfold proportion at err
  rw [w,v] at err
  exact err.elim a.1.ne' a.2.not_gt

#print axioms all_inputs
end
end JointCounts
