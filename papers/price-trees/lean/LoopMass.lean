import InfiniteRepeat

/-! At the first return to the root state, each last-level vertex
supplies two choices with the same entry price. -/
namespace Ties
open Finset Real
noncomputable section
namespace LoopTree
variable {n : ℕ} {p : Word → ℝ} {s d : ℝ} {i : Word}

def weight (p : Word → ℝ) (n : ℕ) (i : Word) (s : ℝ) :=
  ∑ j ∈ cut i (level n), 2*(5*p (door++j))^(-s)

lemma weight_pos (A : Ready p n) (e : i.length ≤ n) (s) : 0 < weight p n i s := by
  have m : i++List.replicate (n-i.length) false ∈ cut i (level n) :=
    mem_cut.mpr ⟨level_mem.mpr (by simp; omega),List.prefix_append _ _⟩
  exact sum_pos (fun j _ => mul_pos (by norm_num)
    (rpow_pos_of_pos (mul_pos (by norm_num) (A.G.pos _)) _)) ⟨_,m⟩

lemma weight_leaf (e : i.length = n) (p s) :
    weight p n i s = 2*(5*p (door++i))^(-s) := by
  have z : cut i (level n) = {i} := by
    ext j
    simp only [mem_cut,level_mem,mem_singleton]
    exact ⟨fun g => (g.2.eq_of_length (e.trans g.1.symm)).symm,
      by rintro rfl; exact ⟨e,List.prefix_refl _⟩⟩
  rw [weight,z,sum_singleton]

lemma weight_node (e : i.length < n) (p s) :
    weight p n (i++[false]) s + weight p n (i++[true]) s = weight p n i s := by
  obtain ⟨x,y⟩ := partition_level e
  rw [weight,weight,weight,x,sum_union y]

theorem weight_root (A : Ready p n) (s) :
    weight p n [] s = 2*5^(-s)*resetMass p n s := by
  have e : cut [] (level n) = level n := by ext; simp
  rw [weight,e,resetMass,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 5) (A.G.pos _).le,mul_assoc]

lemma weight_large (A : Ready p n) (h : (5:ℝ)^d / 2 < resetMass p n d) :
    1 < weight p n [] d := by
  rw [weight_root A,rpow_neg (by norm_num : (0:ℝ) ≤ 5),mul_assoc,←div_eq_inv_mul,
    ←mul_div_assoc,one_lt_div (by positivity)]
  linarith

lemma weight_small (A : Ready p n) (h : 1 ≤ s) : weight p n [] s < 1 := by
  let q := restrictPrice p door
  have H := A.G.restrictPrice door
  have b := level_inv H (r:=[]) (Nat.zero_le n)
  rw [show restrictPrice p door [] = 1 from by simp [restrictPrice,A.one],inv_one] at b
  have bound : weight p n [] s ≤ (2/5) * ∑ i ∈ cut [] (level n), (q i)⁻¹ := by
    rw [weight,mul_sum]
    apply sum_le_sum
    intro i _
    have v : 1 ≤ p (door++i) := A.one.ge.trans (A.G.mono (List.prefix_append _ _))
    have u := rpow_le_rpow_of_exponent_le (x:=5*p (door++i)) (by linarith) (neg_le_neg h)
    rw [rpow_neg_one] at u
    apply (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    rw [mul_inv]
    unfold q restrictPrice
    ring
  change ∑ i ∈ cut [] (level n), (q i)⁻¹ ≤ 1 at b
  linarith

theorem bigger_root (A : Ready p n) (h : 1 < weight p n [] d) :
    ∃ s > d, s < 1 ∧ weight p n [] s = 1 := by
  have z := weight_small (s:=1) A le_rfl
  have u : d ≤ 1 := le_of_not_gt fun e => h.not_ge (weight_small A e.le).le
  have c : Continuous (weight p n []) := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      ((continuous_const_rpow (mul_pos (by norm_num) (A.G.pos _)).ne').comp continuous_neg)
  obtain ⟨x,m,v⟩ := intermediate_value_Icc' u c.continuousOn
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨z.le,h.le⟩)
  exact ⟨x,lt_of_le_of_ne m.1 (fun e => h.ne (e ▸ v.symm)),
    lt_of_le_of_ne m.2 (fun e => z.ne (e ▸ v)),v⟩

#print axioms LoopTree.bigger_root
end LoopTree
end
end Ties
