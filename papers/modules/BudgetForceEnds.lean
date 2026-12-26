import BudgetStatement
import BufferMirror

/-! The low edge discards at most an r/h fraction of the whole layer.
At the high edge omitting r+1 powers in a short initial interval
forces the largest omission. The reflected r-layer then has no loss. -/
namespace Budget.Force
open Finset BinaryLayer PowerStatement JointStatement BudgetStatement ShiftGap
open ShiftGap.Envelope (Good)
open scoped Classical
noncomputable section
variable {P : Finset ℕ} {x n h r u : ℕ} {a b : ℝ}

lemma start_count (goodP : Good P) (ht : H n = h) (congr : n ≡ x [MOD modulus P]) (r : ℕ) :
    U r n ≤ ((layer h r).filter (safe P x)).card := by
  rw [JointStatement.same,LayerStatement.wins_eq,ht]
  apply card_le_card
  intro s hs
  obtain ⟨v,sf⟩ := mem_filter.mp hs
  obtain ⟨m,lt⟩ := mem_filter.mp v
  refine mem_filter.mpr ⟨m,?_⟩
  intro p hp hit
  have co := congr.of_dvd (dvd_prod_of_mem (fun q => q^2) hp)
  have div := (Nat.modEq_iff_dvd' lt.le).mp (hit.trans co.symm)
  rw [sq] at div
  exact Nat.squarefree_iff_prime_squarefree.mp sf p (goodP _ hp).1 div

lemma start (goodP : Good P) (odd : Odd n) (ht : H n = h)
    (congr : n ≡ x [MOD modulus P]) (lt : r < h) (bp : 0 ≤ b)
    (slack : a * h ≤ b * ((h:ℝ)-r)) (many : b ≤ fraction r n) :
    a ≤ score P x h r := by
  have cp := Nat.choose_pos lt.le
  have hp : 0 < h := (Nat.zero_le _).trans_lt lt
  have floor := floor_count (k:=r) hp (show 2^h ≤ n by
    rw [← ht];exact Nat.pow_log_le_self 2 odd.pos.ne')
  have den := Buffer.possible odd r
  rw [ht] at den
  rw [← den] at floor
  have pos := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos cp (Nat.sub_pos_of_lt lt)).trans_le floor)
  have room := (Nat.cast_le (α:=ℝ)).mpr floor
  rw [Nat.cast_mul,Nat.cast_sub lt.le,Nat.cast_mul] at room
  have count := ((le_div_iff₀ (Nat.cast_pos.mpr pos : 0 < (D r n:ℝ))).mp many).trans
    (Nat.cast_le.mpr (start_count goodP ht congr r))
  apply (le_div_iff₀ (Nat.cast_pos.mpr cp : 0 < (h.choose r:ℝ))).mpr
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp : 0 < (h:ℝ))
  linarith only [mul_le_mul_of_nonneg_left room bp,
    mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (h.choose r)),
    mul_le_mul_of_nonneg_right count (Nat.cast_nonneg h)]

lemma finish (goodP : Good P) (odd : Odd n) (ht : H n = h+1)
    (lt : r+1 < h) (small : u ≤ 2^(h-r-1)) (form : n = 2^(h+1)+u)
    (div : modulus P ∣ u+2+x) :
    fraction (h-r) n ≤ score P x h r := by
  obtain ⟨d,w⟩ := Buffer.opposite lt small form odd ht
  rw [fraction,d,w,score]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨m,sf⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨m,?_⟩
  intro p hp hit
  have dvd := (dvd_prod_of_mem (fun q => q^2) hp).trans div
  apply Nat.squarefree_iff_prime_squarefree.mp sf p (goodP _ hp).1
  rw [← sq]
  exact Nat.modEq_zero_iff_dvd.mp ((hit.add_left (u+2)).trans dvd.modEq_zero_nat)

#print axioms start
#print axioms finish

end
end Budget.Force
