import DyadicFiber

/-! Project consecutive translated profiles onto residues modulo nine. This gives a uniform lower bound on their mean square difference. -/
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

def changeAt (B T r x : ℕ) := term B T r x 0 - term B T r x 1
def coarse (B r a : ℕ) :=
  relative r (a+opposite 3 (2^(1+0))) * expected B -
  relative r (a+opposite 3 (2^(1+1))) * expected B

lemma coarse_mean (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) (a : ℕ) :
    (∑ x : ZMod (rest B), changeAt B T r (lift B a x)) / (rest B:ℝ) = coarse B r a := by
  simp only [changeAt,sum_sub_distrib,sub_div,shifted ge cy rp,coarse]

lemma square_mean (B : ℕ) (g : ZMod (rest B) → ℝ) (z : ℝ)
    (avg : (∑ x, g x) / (rest B:ℝ) = z) :
    z^2 ≤ (∑ x, (g x)^2) / (rest B:ℝ) := by
  have p : (0:ℝ) < rest B := by exact_mod_cast rest_pos _
  have d := (div_eq_iff p.ne').mp avg
  have a : 0 ≤ ∑ x, (g x)^2 - 2*z*(∑ x, g x) + (rest B:ℝ)*z^2 := by
    have e : 0 ≤ ∑ x, (g x-z)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [show ∀ x, (g x-z)^2 = (g x)^2 - 2*z*g x + z^2 from fun _ => by ring] at e
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_scale,size,card_univ,ZMod.card] at e
    exact e
  rw [d] at a
  rw [le_div_iff₀ p]
  linarith only [a]

lemma exact_coarse (B r : ℕ) :
    avg 9 (fun a => (coarse B r a)^2) = 3 * (expected B)^2 / (32*4^r) := by
  have pow : (((-1:ℝ)/2)^r)^2 = 1/4^r := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,show ((-1:ℝ)/2)^2=1/4 by norm_num,div_pow,one_pow]
  have e : avg 9 (fun a => (coarse B r a)^2) =
      3 * (expected B)^2 * (((-1:ℝ)/2)^r)^2 / 32 := by
    norm_num [avg,sum_range_succ,coarse,relative,opposite,Terminal.product_eq,mod_nine]
    ring
  rw [e,pow]
  ring

lemma energy (ge : 3 ≤ B) (cy : cycle B T) (rp : 0 < r) :
    3 * (expected B)^2 / (32*4^r) ≤ avg (product B) (fun x => (changeAt B T r x)^2) := by
  have per (i j : ℕ) (m : i ≡ j [MOD modulus B]) :
      (changeAt B T r i)^2 = (changeAt B T r j)^2 := by
    unfold changeAt term
    rw [periodic (m.add_right _) T r,periodic (m.add_right _) T r]
  rw [← exact_coarse,avg_lift ge _ per,avg,avg]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ =>
    square_mean B _ _ (coarse_mean ge cy rp a))) (by positivity)

#print axioms energy

end
end DyadicEdge
