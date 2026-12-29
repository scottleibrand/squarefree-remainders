import Allowance

/-! Deduce a lower bound on actual branch income from the local
price tests. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {r j : Word} {S : Finset Word} {l : List Word}

lemma ParentsFirst.before (_g : ParentsFirst (l++[j]))
    (s : Ancestral (l++[j]).toFinset) (e : earlier r j) : r ∈ l := by
  have h := (s j (by simp)).2 r List.nil_prefix e.1
  simpa [(earlier_iff.mp e).2] using h

lemma ParentsFirst.tree (g : ParentsFirst (l++[j]))
    (s : Ancestral (l++[j]).toFinset) : Ancestral l.toFinset := by
  intro a ha
  refine ⟨List.nil_prefix,?_⟩
  intro i _ z
  have e := (s a (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ha)))).2
    i List.nil_prefix z
  have ne : i ≠ j := by
    rintro rfl
    have h := branch_mem.mpr ⟨List.mem_toFinset.mp ha,z⟩
    rw [g.empty] at h
    simp at h
  simpa [ne] using e

theorem branch_accuracy (H : Growth p) (r : Word)
    (s : Ancestral S) (g : ParentsFirst l) (u : Ancestral l.toFinset) (e : l.toFinset ⊆ S) :
    Accuracy S (sweep p (mask r p) 0 l) (sweep (mask r p) 0 0 l) (spending p r l) := by
  induction l using List.reverseRecOn with
  | nil =>
    simpa [spending,branch,reserve] using Accuracy.zero S
  | append_singleton l j ih =>
    have m := ih g.init (g.tree u) (fun i hi => e
      (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hi))))
    rw [sweep_append,sweep_append,sweep_cons,sweep_cons,sweep_nil,sweep_nil,
      show spending p r (l++[j]) =
        spending p r l + (spending p r (l++[j])-spending p r l) by ring]
    apply m.step s (e (by simp)) (partial_band H _ l _)
        (absent_zero _ _ rfl g.fresh) (absent_zero _ _ rfl g.fresh)
    intro k _
    by_cases z : r <+: j
    · refine ⟨loss_nonneg ((masked H r).1 _ z),?_⟩
      rcases eq_or_ne r j with rfl|ne
      · exact spends_first H g k
      have a := earlier_iff.mpr ⟨z,ne⟩
      exact spends_next H g.init a (g.before u a) k
    rw [(masked H r).no_penalty _ _ l z,spending,spending,branch_out _ z,sub_self]
    exact ⟨le_rfl,le_rfl⟩

/-- Every isolated rooted test has a surplus of at least log(3)-1
in units of its root's price. -/
def LocalTests (p : Word → ℝ) :=
  ∀ r S, Rooted r S → S.Nonempty → ∀ l : List Word, Sorted p l → l.toFinset = S →
    (log 3 - 1)*p r ≤ (surplus (mask r p) 0 l).1

lemma LocalTests.pass (H : Growth p) (X : LocalTests p) : Pass p := by
  intro V a
  rcases V.eq_empty_or_nonempty with h|b
  · rw [h,cost,surplus,Priority.as_set,sum_empty,Prod.fst_zero]
  have u := X [] V a b _ ((Priority.basic p).sorted V) ((Priority.basic p).as_set V)
  have e : mask [] p = p := funext fun _ => mask_on _ List.nil_prefix
  rw [e] at u
  exact (mul_nonneg (by linarith [log_three_gt_d9] : 0 ≤ log 3 - 1) (H.pos _).le).trans u

theorem branch_bound_from_tests (H : Growth p) (X : LocalTests p) (Q : Priority p)
    (s : Ancestral S) (m : r ∈ S) :
    (1/100) * p r ≤ income Q r S p := by
  have ep : income Q r S p = income Q r S (mask r p) :=
    sum_congr rfl fun _ e => by rw [mask_on _ (mem_cut.mp e).2]
  rw [ep,(masked H r).income_eq H Q s]
  have b := branch_accuracy H r s ((Q.sorted S).parents H) (by rw [Q.as_set]; exact s)
    (by rw [Q.as_set])
  have v := (b S (TailOf.all _)).2
  have z := (masked H r).residual p (Q.order S)
  rw [Q.as_set] at z
  rw [←z,Q.restrict_order] at v
  have lo := X r _ (rooted_cut s r) ⟨r,mem_cut.mpr ⟨m,List.prefix_refl _⟩⟩ _
    (Q.sorted _) (Q.as_set _)
  unfold spending at v
  have pos := H.pos r
  have inc := mul_nonneg pos.le (reserve_pos (branch r (Q.order S)).length).le
  nlinarith [log_three_gt_d9]

#print axioms branch_accuracy
#print axioms LocalTests.pass
#print axioms branch_bound_from_tests
end
end Ties
