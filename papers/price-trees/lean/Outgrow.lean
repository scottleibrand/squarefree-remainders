import CutPack

/-! A theorem independent of any previously computed exponent.
For each fixed finite system with exponent d and any specified budget
there is a root-tested finite block that exceeds that budget. Its
advantage survives a strictly larger exponent and any fixed entrance
cost, including the factor eight used to concatenate copies. -/
namespace Ties
open Real Finset Filter Topology
noncomputable section
variable {p μ : Word → ℝ} {d K lo hi : ℝ}

structure Block (r : Word) (n : ℕ) (p : Word → ℝ) : Prop where
  depth : r ∈ nodes n
  grows : Growth p
  root : p r = 1
  tests : RootTests p r (cut r (nodes n))

def volume (c : ℝ) (r : Word) (n : ℕ) (p : Word → ℝ) (s : ℝ) :=
  ∑ i ∈ cut r (level n), (c * p i)^(-s)

theorem packing_obstruction (H : Growth p) (X : LocalTests p)
    (G : Current p μ d lo hi) (finite : finiteRates p) (hK : 0 < K) :
    ∃ r n q, Block r n q ∧ K < ∑ i ∈ cut r (level n), (q i)^(-d) := by
  by_contra nope
  apply critical_rates_infinite H X G hK _ finite
  apply LevelPacking.chains
  intro n r m q g one good
  exact le_of_not_gt fun h => nope ⟨r,n,q,⟨m,g,one,good⟩,h⟩

theorem volume_continuous {c : ℝ} (hc : 0 < c) (H : Growth p) (r n) :
    Continuous (volume c r n p) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const_rpow (mul_pos hc (H.pos i)).ne').comp continuous_neg

theorem larger_block (H : Growth p) (X : LocalTests p)
    (G : Current p μ d lo hi) (finite : finiteRates p)
    {c : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ r n q, Block r n q ∧ ∃ s > d, K < volume c r n q s := by
  obtain ⟨r,n,q,a,e⟩ := packing_obstruction H X G finite
    (div_pos hK (rpow_pos_of_pos hc (-d)))
  have z : K < volume c r n q d := by
    unfold volume
    refine lt_of_lt_of_eq ((div_lt_iff₀' (rpow_pos_of_pos hc _)).mp e) ?_
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => (mul_rpow hc.le (a.grows.pos i).le).symm)
  have t : ∀ᶠ x in 𝓝[>] d, K < volume c r n q x :=
    (continuousAt_const.eventually_lt (volume_continuous hc a.grows r n).continuousAt z).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x,u,v⟩ := (t.and self_mem_nhdsWithin).exists
  exact ⟨r,n,q,a,x,v,u⟩

/-- Every finite-type critical candidate can be beaten by a block.
No packing, stationarity, numerical, or derivative hypotheses. -/
theorem outgrow {α : Type} [Fintype α] (L : Presentation α p) (H : Growth p)
    (X : LocalTests p) (hd : 0 < d) (h : α → ℝ) (positive : ∀ a, 0 < h a)
    (E : L.Eigen d h) (c K : ℝ) (hc : 0 < c) (hK : 0 < K) :
    ∃ r n q, Block r n q ∧ ∃ s > d, K < volume c r n q s := by
  obtain ⟨_,_,_,G⟩ := L.current H hd h positive E
  exact larger_block H X G L.finite hc hK

theorem pack_no_eigen {α : Type} [Fintype α] (L : Presentation α p) (H : Growth p)
    (X : LocalTests p) (hd : 0 < d) (pos : 0 < K) (B : LevelPacking d K)
    (h : α → ℝ) (positive : ∀ i, 0 < h i) : ¬L.Eigen d h :=
  finite_type_impossible L H X hd pos B.chains h positive

#print axioms packing_obstruction
#print axioms larger_block
#print axioms outgrow
#print axioms pack_no_eigen
end
end Ties
