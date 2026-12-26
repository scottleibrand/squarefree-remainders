import LawRuns

/-! Relate the exact integer count to the sum over the observed square residues. Bound the shift size and number. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Filter
open scoped Topology
namespace Runs
variable {L M : ℕ} {ε γ : ℝ}

lemma legal (lp : 1 ≤ L) (ha : a ∈ cuts L) : a ≤ 2^L := by
  simp only [cuts,mem_insert,mem_image,mem_range] at ha
  rcases ha with rfl|rfl|⟨i,hi,rfl⟩
  · exact Nat.zero_le _
  · exact (show (2:ℕ) = 2^1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) lp)
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma number (L : ℕ) : (cuts L).card ≤ L+2 := by
  unfold cuts
  have h : ((range L).image (fun i : ℕ => (2:ℕ)^(1+i))).card ≤ L :=
    card_image_le.trans_eq (card_range L)
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ h)))

lemma must (lp : 1 ≤ L) (h : actual L n) : 2^L < n := by
  have u := (h.2 (L-1) (by omega)).1
  rwa [show 1+(L-1) = L by omega] at u

lemma actual_sum (lp : 1 ≤ L) (lx : 2^L ≤ X) (xt : X ≤ T) :
    (Branch.count X (actual L):ℝ) =
      total 2 (mask 1 (cuts L)) (primes T) (2^L+1) (range (X-2^L)) (score L) := by
  have tp : 2 ≤ T := (legal lp (by simp [cuts] : 2 ∈ cuts L)).trans (lx.trans xt)
  let F : ℕ → ℝ := fun i => if actual L (1+i) then 1 else 0
  have hz : ∑ i ∈ range (2^L), F i = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (fun h => by have := must lp (n:=1+i) h;omega)
  have eq : (Branch.count X (actual L):ℝ) = ∑ i ∈ range X, F i := by
    unfold F
    rw [Branch.count_eq,sum_boole]
  rw [eq,← Nat.add_sub_of_le lx,sum_range_add,hz,zero_add,Nat.add_sub_cancel_left,total]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold F score
  rw [correct tp (by omega) (by omega),show 1+(2^L+i) = 2^L+1+i by omega]

lemma size (gp : 1 ≤ γ) (lp : 1 ≤ L) (lx : 2^L ≤ X) :
    ((cuts L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ)^γ := by
  have h := Nat.le_log_of_pow_le (by decide) lx
  have m : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast lp.trans h
  have a : (cuts L).card ≤ 3*Nat.log 2 X := by have := number L;omega
  exact le_trans (by exact_mod_cast a : ((cuts L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ))
    (mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le m gp)) (by norm_num))

end Runs

end
end PairBound.Law
