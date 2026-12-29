import PayLevel

/-! A self-contained packing bound for arbitrary finite antichains.
The constant is deliberately coarse. Only uniformity is needed. -/
namespace Ties
open Finset Real
noncomputable section
variable {p q : Word → ℝ} {a b : Word} {A : Finset Word} {n : ℕ}

def Frontier (A : Finset Word) :=
  ∀ a ∈ A, ∀ b ∈ A, a <+: b → a = b

lemma Frontier.separate (h : Frontier A) (u : a ∈ A) (v : b ∈ A)
    (ne : a ≠ b) (i : Word) (e : a <+: i) : ¬b <+: i := by
  intro f
  exact (List.prefix_or_prefix_of_prefix e f).elim (fun g => ne (h a u b v g))
    (fun g => ne (h b v a u g).symm)

theorem Frontier.credit (Y : RichLevels) (H : Growth p) (X : TopTests p n)
    (h : Frontier A) (e : ∀ a ∈ A, a.length < n) :
    ∃ q, Growth q ∧ TopTests q n ∧
      (∀ i, (∀ b ∈ A, ¬b <+: i) → q i = p i) ∧
      ∀ i ∈ A, (p i)^(-blockExponent) ≤ (15:ℝ)^blockExponent * branchSum q n i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨p,H,X,by simp,by simp⟩
  | @insert a A m ih =>
    have v := mem_insert_self a A
    have incl := fun b (f : b ∈ A) => (show b ∈ insert a A from mem_insert_of_mem f)
    obtain ⟨q,G,F,fix,paid⟩ := ih (fun b u i w => h b (incl b u) i (incl i w))
      (fun i f => e _ (incl _ f))
    obtain ⟨r,D,C,keep,t⟩ := pay_level Y G F (e _ v)
    have edge := List.prefix_append a [false]
    refine ⟨r,D,C,fun i u => ?_,fun i u => ?_⟩
    · exact (keep _ (fun x => u a v (edge.trans x))).trans (fix _ (fun b f => u b (incl b f)))
    rcases mem_insert.mp u with rfl|z
    · rw [fix _ (fun b x g => m (h _ (incl b x) _ v g ▸ x))] at t
      exact t
    have eq : branchSum r n i = branchSum q n i := by
      apply sum_congr rfl
      intro j w
      rw [keep j (fun g => h.separate (incl i z) v (fun u => m (u ▸ z))
        j (mem_cut.mp w).2 (edge.trans g))]
    rw [eq]
    exact paid _ z

def frontierCap := (15:ℝ)^blockExponent * (15^blockExponent/2)

theorem Frontier.bound (Y : RichLevels) (H : Growth p) (o : p [] = 1)
    (X : LocalTests p) (h : Frontier A) :
    ∑ i ∈ A, (p i)^(-blockExponent) ≤ frontierCap := by
  let n := A.sup List.length + 1
  obtain ⟨q,G,F,_,t⟩ := h.credit Y H (admissible_top H o X n)
    (fun _ f => Nat.lt_succ_of_le (le_sup (f:=List.length) f))
  apply (sum_le_sum t).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (common_cap G F)
  have dis : (A : Set Word).PairwiseDisjoint (fun a => cut a (level n)) := by
    intro i u j v ne
    apply disjoint_left.mpr
    exact fun w m k => h.separate u v ne w (mem_cut.mp m).2 (mem_cut.mp k).2
  unfold branchSum
  rw [←sum_biUnion dis]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w m
    obtain ⟨_,_,u⟩ := mem_biUnion.mp m
    exact (mem_cut.mp u).1
  exact fun i _ _ => (rpow_pos_of_pos (G.pos i) _).le

#print axioms Frontier.credit
#print axioms Frontier.bound
end
end Ties
