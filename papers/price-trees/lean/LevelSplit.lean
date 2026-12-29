import BinMass
import Window

/-! Separate exceptional groups with enough comparable buffers from
the remaining individual marks, whose total weight is small. -/
namespace Ties
open Finset Real
open scoped Classical
noncomputable section
variable {p μ : Word → ℝ} {D B m n j : ℕ} {d lo hi : ℝ}

structure Distribution (μ : Word → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ μ w
  unit : ∀ k, ∑ i ∈ level k, μ i = 1
  total : ∀ w k, w.length ≤ k → ∑ i ∈ cut w (level k), μ i = μ w

lemma level_partition (j n : ℕ) :
    level (j+n) = (level j).biUnion (fun i => cut i (level (j+n))) := by
  ext i
  constructor
  · intro a
    have k : j ≤ i.length := (level_mem.mp a).symm ▸ Nat.le_add_right _ _
    exact mem_biUnion.mpr ⟨i.take j,level_mem.mpr (List.length_take_of_le k),
      mem_cut.mpr ⟨a,List.take_prefix _ _⟩⟩
  intro b
  obtain ⟨_,_,k⟩ := mem_biUnion.mp b
  exact (mem_cut.mp k).1

lemma split_share (μ : Word → ℝ) (P : Word → Prop) (j n : ℕ) :
    share μ P (j+n) =
    ∑ i ∈ level j, ∑ k ∈ (cut i (level (j+n))).filter P, μ k := by
  have d : (level j : Set Word).PairwiseDisjoint (fun i => cut i (level (j+n))) := by
    intro i a k b ne
    apply disjoint_left.mpr
    intro w m g
    exact ne ((depth_order (mem_cut.mp m).2 (mem_cut.mp g).2
      ((level_mem.mp a).trans (level_mem.mp b).symm).le).eq_of_length
      ((level_mem.mp a).trans (level_mem.mp b).symm))
  unfold share
  simp only [sum_filter]
  conv_lhs => rw [level_partition j n,sum_biUnion d]

lemma Distribution.inherit (h : Distribution μ) :
    share μ (Tied p D) (j+B) ≤ share μ (Marked p B D) j := by
  rw [split_share,share,sum_filter]
  apply sum_le_sum
  intro i u
  by_cases b : Marked p B D i
  · rw [ite_eq_left b]
    apply le_trans _ (h.total i (j+B) (by rw [level_mem.mp u];omega)).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => h.nonneg k)
  have a : ((cut i (level (j+B))).filter (Tied p D)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w m
    obtain ⟨v,r⟩ := mem_filter.mp m
    obtain ⟨g,x,rfl⟩ := mem_cut.mp v
    have l := level_mem.mp g
    rw [List.length_append,level_mem.mp u] at l
    exact b ⟨x,Nat.add_left_cancel l,r⟩
  rw [a,sum_empty,ite_eq_right b]

theorem marked_share (h : Distribution μ) (H : Growth p) (hd : 0 < d)
    (a : 0 < lo) (b : 0 < hi) (low : ∀ i, lo*(p i)^(-d) ≤ μ i)
    (high : ∀ i, μ i ≤ hi*(p i)^(-d)) (j n B D m : ℕ) :
    share μ (Tied p D) (j+n+B) ≤ share μ (Crowded p n B D m) j + binCost m d lo hi n := by
  apply h.inherit.trans
  rw [split_share,share,sum_filter]
  have u : binCost m d lo hi n = ∑ w ∈ level j, binCost m d lo hi n * μ w := by
    rw [←mul_sum,h.unit,mul_one]
  rw [u,←sum_add_distrib]
  apply sum_le_sum
  intro w e
  by_cases z : Crowded p n B D m w
  · rw [ite_eq_left z]
    have h₀ : 0 ≤ binCost m d lo hi n := by unfold binCost; positivity
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg h₀ (h.nonneg _)))
    apply le_trans _ (h.total w (j+n) (by rw [level_mem.mp e];omega)).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => h.nonneg i)
  rw [ite_eq_right z,zero_add]
  apply bin_bound H hd a b (low w) high z
  intro i s
  obtain ⟨v,t⟩ := mem_filter.mp s
  obtain ⟨g,r⟩ := mem_cut.mp v
  exact ⟨r,by rw [level_mem.mp g,level_mem.mp e],t⟩

#print axioms split_share
#print axioms Distribution.inherit
#print axioms marked_share
end
end Ties
