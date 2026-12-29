import LoopMass

/-! The return equation gives a strictly positive eigenvector,
including at the terminal states. -/
namespace Ties
open Finset Real
noncomputable section
namespace LoopTree
variable {n : ℕ} {p : Word → ℝ} {s : ℝ}

def vector (p : Word → ℝ) (s : ℝ) (i : Addr n) :=
  weight p n i.val s / (p (door++i.val))^(-s)

theorem vector_pos (A : Ready p n) (s) (i : Addr n) : 0 < vector p s i :=
  div_pos (weight_pos A (nodes_mem.mp i.property) _) (rpow_pos_of_pos (A.G.pos _) _)

lemma inside_edge (A : Ready p n) (s) (i : Addr n) (h : i.val.length < n) (b) :
    (rate p i b)^(-s) * vector p s (step i b) =
      weight p n (i.val++[b]) s / (p (door++i.val))^(-s) := by
  rw [rate,ite_eq_left h,step,dite_eq_left h,vector,
    div_rpow (A.G.pos _).le (A.G.pos _).le]
  dsimp only
  rw [div_mul_div_comm,mul_comm,div_eq_div_iff (by
    have e := rpow_pos_of_pos (A.G.pos (door++(i.val++[b]))) (-s)
    have f := rpow_pos_of_pos (A.G.pos (door++i.val)) (-s)
    positivity) (rpow_pos_of_pos (A.G.pos _) _).ne']
  ring

lemma outside_edge (A : Ready p n) (h : weight p n [] s = 1)
    (i : Addr n) (e : i.val.length = n) (b) :
    (rate p i b)^(-s) * vector p s (step i b) = 5^(-s) := by
  have v : vector p s (start n) = 1 := by
    change weight p n [] s / (p (door++[]))^(-s) = 1
    rw [h,List.append_nil,A.one,one_rpow,div_one]
  rw [rate,ite_eq_right e.not_lt,step,dite_eq_right e.not_lt,v,mul_one]

theorem eigen (A : Ready p n) (h : weight p n [] s = 1) :
    (graph p n).Eigen s (vector p s) := by
  intro i
  change (rate p i false)^(-s)*vector p s (step i false) +
    (rate p i true)^(-s)*vector p s (step i true) = vector p s i
  rcases (nodes_mem.mp i.property).lt_or_eq with e|e
  · rw [inside_edge A s i e,inside_edge A s i e,←add_div,weight_node e]; rfl
  rw [outside_edge A h i e,outside_edge A h i e,vector,weight_leaf e,
    mul_rpow (by norm_num : (0:ℝ) ≤ 5) (A.G.pos _).le,←mul_assoc,
    mul_div_cancel_right₀ _ (rpow_pos_of_pos (A.G.pos _) _).ne']
  ring

#print axioms LoopTree.eigen
end LoopTree
end
end Ties
