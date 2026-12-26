import CutoffStatement
import PrefixConclusion

/-! Basic rules for zero-density exceptions among odd inputs. -/
namespace Cutoff
open Finset Real Filter Spread PowerStatement PrefixStatement CutoffStatement
open ZeroStatement (obstructs)
open scoped Classical Topology
noncomputable section
variable {L D K r m n : ℕ} {P Q : ℕ → Prop} {a b c d : ℝ}

def avg (P : ℕ → Prop) := firstN (fun n => flag (P n))

lemma nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ avg P N :=
  div_nonneg (sum_nonneg fun _ _ => nn _) (Nat.cast_nonneg _)

lemma mono (hQ : negligible Q) (sub : ∀ n, P n → Q n) : negligible P := by
  change Tendsto (avg P) atTop (𝓝 0)
  refine squeeze_zero (nonneg P) (g:=avg Q) (fun N => ?_) hQ
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ N)
  apply sum_le_sum
  intro i _
  dsimp only
  by_cases j : P (2*i+1)
  · rw [yes (sub _ j)]
    exact flag_le_one _
  rw [no j]
  exact nn _

lemma either (hP : negligible P) (hQ : negligible Q) :
    negligible (fun n => P n ∨ Q n) := by
  change Tendsto (avg P) atTop (𝓝 0) at hP
  change Tendsto (avg Q) atTop (𝓝 0) at hQ
  have ht := hP.add hQ
  rw [zero_add] at ht
  refine squeeze_zero (nonneg _) (fun N => ?_) ht
  simp only [avg,firstN,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  by_cases j : P (2*i+1)
  · rw [yes j]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (nn _))
  simp [flag,j,ZeroStatement.yes]

lemma many (F : ℕ → ℕ → Prop) (S : Finset ℕ) (h : ∀ r ∈ S, negligible (F r)) :
    negligible (fun n => ∃ r ∈ S, F r n) := by
  induction S using Finset.induction_on with
  | empty =>
    have t : avg (fun _ => False) = fun _ => 0 := by funext i;simp [avg,firstN,flag]
    simp only [notMem_empty, false_and, exists_false]
    change Tendsto (avg (fun _ => False)) atTop (𝓝 0)
    rw [t]
    exact tendsto_const_nhds
  | @insert x S _ ih =>
    refine mono (either (h x (mem_insert_self ..)) (ih (fun j m =>
      h j (mem_insert_of_mem m)))) ?_
    rintro n ⟨i,m,e⟩
    rcases mem_insert.mp m with rfl|q
    · exact Or.inl e
    exact Or.inr ⟨i,q,e⟩

lemma counted (P : ℕ → Prop) (N : ℕ) :
    avg P N ≤ (((Ioc 0 (2*N)).filter P).card:ℝ) / N := by
  rw [avg,firstN,flag_sum,size]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s := (range N).filter fun i => P (2*i+1)
  have u : s.image (fun i => 2*i+1) ⊆ (Ioc 0 (2*N)).filter P := by
    intro n m
    obtain ⟨i,v,rfl⟩ := mem_image.mp m
    obtain ⟨l,r⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by rw [mem_range] at l;omega),r⟩
  have q := card_le_card u
  rw [card_image_of_injective _ (by intro i j e;dsimp only at e;omega)] at q
  exact Nat.cast_le.mpr q

lemma rare_of_few (h : few P) : negligible P := by
  obtain ⟨C,cp,step⟩ := h (2/3-423/709) (by norm_num)
  have tend := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1-2/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (C*(2:ℝ)^((2:ℝ)/3))
  rw [mul_zero] at tend
  refine squeeze_zero' (Eventually.of_forall (nonneg P)) ?_ tend
  filter_upwards [eventually_gt_atTop 0] with N np
  have bound := step (2*N) (by omega)
  rw [show (423:ℝ)/709+(2/3-423/709) = 2/3 by ring,Nat.cast_mul,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) (by positivity)] at bound
  change avg P N ≤ C * _ * ((N:ℝ)^(-(1-2/3)))
  rw [neg_sub,rpow_sub_one (by positivity : (N:ℝ) ≠ 0),← mul_div_assoc,mul_assoc]
  exact (counted P N).trans (div_le_div_of_nonneg_right bound (by positivity))

lemma initial (K : ℕ) (sub : ∀ n, P n → H n < K) : negligible P := by
  refine rare_of_few (fun ε ep => ⟨2^K,by positivity,fun X xp => ?_⟩)
  have l : (Ioc 0 X).filter P ⊆ range (2^K) := by
    intro n m
    obtain ⟨a,e⟩ := mem_filter.mp m
    by_contra neg
    exact (sub n e).not_ge (Nat.le_log_of_pow_le (by decide) (le_of_not_gt (mt mem_range.mpr neg)))
  have le := card_le_card l
  rw [card_range] at le
  refine le_trans (b:=(2:ℝ)^K) ?_ ?_
  · have g := Nat.cast_le (α:=ℝ) |>.mpr le
    rw [Nat.cast_pow,Nat.cast_ofNat] at g
    exact g
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast xp) (by positivity))

lemma small (K : ℕ) : negligible (fun n => H n < K) := initial K (fun _ h => h)

#print axioms rare_of_few
#print axioms many

end
end Cutoff
