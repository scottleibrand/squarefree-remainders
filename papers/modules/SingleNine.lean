import SingleLaw

/-! For an empty sum the profile at 3 is a single missing class modulo 9. Keeping that information improves the variance lower bound. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open TerminalStatement (opposite product)
def coeff (B a : ℕ) := (if a%9 = 0 then 0 else 9/8 : ℝ) * expected B

lemma residue0 (ge : 3 ≤ B) (T a u : ℕ) :
    (∑ x : ZMod (rest B), model B T 0 (lift B a x+u)) / (rest B:ℝ) =
      coeff B (a+u) := by
  have p := rest_pos B
  rw [fiber_sum ge,mul_div_cancel_left₀ _ (by positivity),flag0,← flag0 3 6,small_base,
    coeff,split_expected ge,mean_three]
  split <;> ring

lemma first (ge : 3 ≤ B) (T : ℕ) : lowerModel B T 0 id = expected B := by
  change avg (product B) (model B T 0) = _
  rw [avg_lift ge _ (fun _ _ l => periodic l T 0)]
  have e (a : ℕ) : (∑ x : ZMod (rest B), model B T 0 (lift B a x)) / (rest B:ℝ) =
      coeff B a := by simpa using residue0 ge T a 0
  simp only [e]
  norm_num [avg,sum_range_succ,coeff]
  ring

lemma shifted0 (ge : 3 ≤ B) (T a i : ℕ) :
    (∑ x : ZMod (rest B), term B T 0 (lift B a x) i) / (rest B:ℝ) =
      coeff B (a+opposite 3 (2^(1+i))) := by
  unfold term
  rw [residue0 ge]
  have e : a+opposite 3 (2^(1+i)) ≡ a+opposite B (2^(1+i)) [MOD modulus 3] :=
    (Nat.ModEq.add_left_cancel' _ ((Terminal.zero ..).trans
      (Nat.ModEq.of_dvd (modulus_dvd ge) (Terminal.zero ..)).symm)).add_left _
  rw [mod_nine] at e
  rw [coeff,coeff,show (a+opposite 3 (2^(1+i)))%9 = _ from e]

def difference0 (B a : ℕ) :=
  coeff B (a+opposite 3 (2^(1+0))) - coeff B (a+opposite 3 (2^(1+1)))

lemma energy0 (ge : 3 ≤ B) (T : ℕ) :
    9 * (expected B)^2 / 32 ≤ avg (product B) (fun x => (changeAt B T 0 x)^2) := by
  have per (i j : ℕ) (m : i ≡ j [MOD modulus B]) :
      (changeAt B T 0 i)^2 = (changeAt B T 0 j)^2 := by
    unfold changeAt term
    rw [periodic (m.add_right _) T 0,periodic (m.add_right _) T 0]
  have eq : avg 9 (fun a => (difference0 B a)^2) = 9 * (expected B)^2 / 32 := by
    norm_num [avg,sum_range_succ,difference0,coeff,opposite,Terminal.product_eq,mod_nine]
    ring
  have d (a : ℕ) : (∑ x : ZMod (rest B), changeAt B T 0 (lift B a x)) / (rest B:ℝ) =
      difference0 B a := by
    simp only [changeAt,sum_sub_distrib,sub_div,shifted0 ge,difference0]
  rw [← eq,avg_lift ge _ per,avg,avg]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ =>
    square_mean B _ _ (d a))) (by positivity)

lemma strict_variance (ge : 3 ≤ B) (cy : cycle B T) (le : 2 ≤ m) :
    9*(expected B)^2/512 ≤ lowerModel B T 0 sq - upperModel B T 0 m sq := by
  refine le_trans ?_ (strict_term cy sq_good sq_convex 0 le)
  rw [square_difference]
  have e := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (energy0 ge T) (show (0:ℝ) ≤ 4 by norm_num))
      (show (0:ℝ) ≤ 4 by norm_num)
  exact le_trans (le_of_eq (by ring)) e

#print axioms first
#print axioms strict_variance

end
end SingleOmission
