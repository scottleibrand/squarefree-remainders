import FlatClock

/-! For any nonnegative linear cost on the finite tree, a single
reusable block has cost at most three times the original one. -/
namespace Ties
open Finset Real
noncomputable section
variable {p c : Word → ℝ} {n : ℕ}

theorem cheap_reset (H : Growth p) (X : TopTests p n) (C : Charge (nodes n) c) :
    ∃ q, Ready q n ∧ (∑ i ∈ nodes n, q (door++i)*c i) ≤ 3*∑ i ∈ nodes n, p i*c i := by
  let Q := Priority.basic p
  obtain ⟨A,u,v⟩ := peel (nodes_tree n) (price_signs H Q) C
  have h : Paid (nodes n) Q A c := v
  let F := fun t => hang door (active (nodes n) A t)
  have ok : ∀ S ∈ Set.range F, S ⊆ hang door (nodes n) ∧ Rooted door S := by
    rintro _ ⟨t,rfl⟩
    exact ⟨hang_subset.mpr (active_sub _ _ _),hang_tree.mpr (u.tree _)⟩
  have nx : Nested (Set.range F) := by
    rintro _ ⟨t,rfl⟩ _ ⟨s,rfl⟩
    have z := nested_active (nodes n) A [] t s
    rw [nil_cut,nil_cut] at z
    exact z.imp hang_subset.mpr hang_subset.mpr
  have ne : (hang door (nodes n)).Nonempty :=
    hang_nonempty.mpr ⟨[],nodes_mem.mpr (Nat.zero_le _)⟩
  obtain ⟨q,B⟩ := all_prices (hang_tree.mpr (nodes_tree _)) ne ok nx
  refine ⟨q,B.ready,?_⟩
  have r := h.ceiling u (translate q []) (by
    intro t m
    apply (supports H Q _ (u.tree t) [] m _ (translate_branch B.grows [])).trans
    rw [Q.restrict_order,nil_cut]
    exact reset_cap B (u.tree t) ⟨_,m⟩ ⟨t,rfl⟩ ((Q.sorted _).parents H) (Q.as_set _))
  have e (i : Word) : translate q [] i = q (door++i) := by simpa using translate_on q [] i
  simp_rw [e] at r
  linarith [h.floor H X u]

theorem compare_average (H : Growth p) (X : TopTests p n) (s : ℝ) :
    ∃ q, Ready q n ∧ (∑ i ∈ level n, (p i)^(-s) * (q (door++i) / p i)) ≤
      3*∑ i ∈ level n, (p i)^(-s) := by
  let μ := fun i => (p i)^(-s)
  have c : Charge (nodes n) (terminal p μ n) := by
    constructor
    · intro x
      unfold terminal μ
      split
      · exact (div_pos (rpow_pos_of_pos (H.pos _) _) (H.pos _)).le
      exact le_rfl
    intro x hx
    exact ite_eq_right (fun g : x.length = n => hx (nodes_mem.mpr g.le))
  obtain ⟨q,B,k⟩ := cheap_reset H X c
  refine ⟨q,B,?_⟩
  rw [terminal_sum,terminal_sum] at k
  simp_rw [mul_div_cancel₀ _ (H.pos _).ne'] at k
  apply le_trans _ k
  exact le_of_eq (sum_congr rfl fun i _ => by unfold μ; ring)

#print axioms cheap_reset
#print axioms compare_average
end
end Ties
