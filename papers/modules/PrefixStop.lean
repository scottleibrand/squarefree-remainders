import PrefixStatement
import ZeroConclusion

/-! Express prefixes as complete binary blocks and one partial block. A block is indexed in descending order. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

def cut (h N : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range N, g (input h (2^h-N+i))
def front (d h : ℕ) (g : ℕ → ℝ) := cut h (2^(h-d)) g / (2:ℝ)^(h-d)

lemma cut_forward (g : ℕ → ℝ) (le : N ≤ 2^h) :
    cut h N g = ∑ i ∈ range N, g (2*(2^h+i)+1) := by
  rw [cut]
  refine sum_nbij' (fun i => N-1-i) (fun i => N-1-i) ?_ ?_ ?_ ?_ ?_
  · intro i m;rw [mem_range] at m ⊢;omega
  · intro i m;rw [mem_range] at m ⊢;omega
  · intro i m;rw [mem_range] at m;omega
  · intro i m;rw [mem_range] at m;omega
  intro i m
  rw [mem_range] at m
  apply congrArg g
  rw [input,pow_succ,pow_succ]
  omega

lemma append (g : ℕ → ℝ) (le : N ≤ 2^h) :
    firstN g (2^h+N) = ((2:ℝ)^h*firstN g (2^h) + cut h N g) / (2^h+(N:ℝ)) := by
  rw [firstN,firstN,sum_range_add,cut_forward g le,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity : (2:ℝ)^h ≠ 0)]

lemma next (g : ℕ → ℝ) (h : ℕ) :
    firstN g (2^(h+1)) = (firstN g (2^h) + block h g)/2 := by
  have c : cut h (2^h) g = ∑ i ∈ range (2^h), g (input h i) := by simp [cut]
  rw [pow_succ,Nat.mul_two,append g le_rfl,c,block,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

lemma midway (g : ℕ → ℝ) (le : d ≤ h) :
    firstN g (mid d h) = ((2:ℝ)^d * firstN g (2^h) + front d h g) / (2^d+1) := by
  have e : (2:ℝ)^d * 2^(h-d) = 2^h := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [mid,append g (Nat.pow_le_pow_right (by decide) (Nat.sub_le h d)),front,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity),← e]
  field_simp

#print axioms next
#print axioms midway

end
end Stopping
