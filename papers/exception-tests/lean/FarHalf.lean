import FarCoin

/-! On the modulo-four coordinate a specified odd residue has half the mass of oddness. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


lemma join_zero (f : Masks) (t p : ℕ) (F : Test) (D : Record) :
    after F D (draw f p t ∅) = F (draw f p t D) := by
  exact (congrFun (joined f t p F D) ∅).trans (by simp [after])

lemma write_two (u : clear D) (hj : j ∈ H) (small : j < 4) (l : t < 4) :
    (2,j) ∈ draw (mask 1 H) 2 t D ↔ t = j := by
  have w := mark (p:=2) (q:=2) (W:=D) hj l
  rw [show (2:ℕ)^2=4 by decide,Nat.mod_eq_of_lt small,or_iff_right (u _),
    and_iff_right rfl,Nat.ModEq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt l] at w
  exact w.trans eq_comm

lemma still (ps : ∀ i < L, 2^(b+i) ∈ H) (l : t < 4) (D : Record) :
    (∀ i < L, shown (draw (mask 1 H) 2 t D) (2^(b+i))) ↔ ∀ i < L, shown D (2^(b+i)) := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [drawn (ps i hi) l]
  simp

lemma one_base (u : clear D) (ps : ∀ i < L, 2^(b+i) ∈ H)
    (hj : j ∈ H) (small : j < 4) :
    ideal 2 (mask 1 H) {2} (after (oneClass j b L) D) =
      (if ∀ i < L, shown D (2^(b+i)) then 1 else 0)/4 := by
  have valid := mask_valid 1 H (show Primes {2} by simp [Primes,Nat.prime_two])
  rw [show ({2} : Finset ℕ) = insert 2 ∅ from rfl,full (P:=∅) Nat.prime_two (valid.2 _ (mem_singleton_self ..)) (by simp),show (2:ℕ)^2=4 by decide]
  have eq (t : ℕ) (l : t ∈ range 4) :
      ideal 2 (mask 1 H) ∅ (fun s => after (oneClass j b L) D (draw (mask 1 H) 2 t s)) =
        if t=j then (if ∀ i < L, shown D (2^(b+i)) then (1:ℝ) else 0) else 0 := by
    rw [ideal_zero,join_zero,oneClass]
    simp only [write_two u hj small (mem_range.mp l),
      still ps (mem_range.mp l)]
    split_ifs <;> simp_all
  rw [sum_congr rfl eq,sum_ite_eq' (range 4) j,ite_eq_left (mem_range.mpr small)]
  norm_num

lemma odd_base (u : clear E) (L : ℕ) :
    ideal 2 (mask 1 (cuts L)) {2} (after (score L) E) =
      (if ∀ i < L, shown E (2^(1+i)) then 1 else 0)/2 := by
  have valid := mask_valid 1 (cuts L) (show Primes {2} by simp [Primes,Nat.prime_two])
  rw [show ({2} : Finset ℕ) = insert 2 ∅ from rfl,full (P:=∅) Nat.prime_two (valid.2 _ (mem_singleton_self ..)) (by simp),show (2:ℕ)^2=4 by decide]
  have eq (t : ℕ) (l : t ∈ range 4) :
      ideal 2 (mask 1 (cuts L)) ∅ (fun s => after (score L) E (draw (mask 1 (cuts L)) 2 t s)) =
        if t≠0 ∧ t≠2 then (if ∀ i < L, shown E (2^(1+i)) then (1:ℝ) else 0) else 0 := by
    rw [ideal_zero,join_zero,score,rejected,
      write_two u (show 0 ∈ cuts L by simp [cuts]) (by decide) (mem_range.mp l),
      write_two u (show 2 ∈ cuts L by simp [cuts]) (by decide) (mem_range.mp l)]
    have k := still (H:=cuts L) (b:=1) (L:=L) (fun _ hi => pow_cut hi) (mem_range.mp l) E
    unfold shown at k ⊢
    rw [k]
    split_ifs <;> simp_all
  rw [sum_congr rfl eq]
  norm_num [sum_range_succ]
  ring

end
end PairBound.Law.Far
