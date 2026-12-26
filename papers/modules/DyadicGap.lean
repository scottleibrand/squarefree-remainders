import DyadicEnergy

/-! The t=2 term of weight one quarter alone forces a loss of variance. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

def sq (x : ℝ) := x^2

lemma sq_good : good sq 2 := by
  refine ⟨by norm_num,fun x z o => ⟨sq_nonneg _,pow_le_one₀ z o⟩,
    fun x y x0 x1 y0 y1 => ?_⟩
  rw [sq,sq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg x0 y0)]
  exact mul_le_mul_of_nonneg_right (by linarith only [x1,y1]) (abs_nonneg _)

lemma sq_convex : ConvexOn ℝ (Set.Icc 0 1) sq :=
  (convexOn_pow 2).subset (fun _ h => h.1) (convex_Icc ..)

lemma square_difference (B T r : ℕ) :
    lowerModel B T r sq - atLength B T r 2 sq =
      avg (product B) (fun x => (changeAt B T r x)^2) / 4 := by
  have d (x : ℕ) :
      avg 2 (fun j => sq (term B T r x j)) - sq (avg 2 (term B T r x)) =
        (changeAt B T r x)^2/4 := by
    simp only [avg,sq,sum_range_succ,sum_range_zero,zero_add,changeAt]
    norm_num
    ring
  rw [← mix_avg B T r sq (show 0 < 2 by decide),atLength]
  unfold avg at d ⊢
  rw [← sub_div,← sum_sub_distrib]
  simp_rw [d]
  rw [← sum_div,div_right_comm]

lemma variance (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) (le : 2 ≤ m) :
    3 * (expected B)^2 / (512 * 4^r) ≤
      lowerModel B T r sq - upperModel B T r m sq := by
  refine le_trans ?_ (strict_term cy sq_good sq_convex r le)
  rw [square_difference]
  have a := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (energy ge cy rp) (show (0:ℝ) ≤ 4 by norm_num))
      (show (0:ℝ) ≤ 4 by norm_num)
  exact le_trans (le_of_eq (by ring)) a

lemma id_good : good id 1 :=
  ⟨zero_lt_one,fun _ a b => ⟨a,b⟩,fun _ _ _ _ _ _ => (one_mul _).symm.le⟩

lemma means (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) (m : ℕ) :
    lowerModel B T r id - upperModel B T r m id = expected B / 2^m := by
  have z (i : ℕ) : loss B T r id i = 0 := by
    rw [loss,same _ _ _ (by omega),sub_self,zero_div]
  rw [difference]
  simp only [z,sum_const_zero,add_zero,finite_mean ge cy rp]

#print axioms variance
#print axioms means

end
end DyadicEdge
