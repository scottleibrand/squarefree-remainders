import SplitMap
import Rigidity.PressCosts

/-! The positive losses used in the numbered presentation are the
negatives of the word coefficients. The linear part is summed on the
active slots only. -/
namespace Ties.Link
open Finset Real Rigidity
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {W : Rigidity.Slot k → Word}
  {p : Word → ℝ} {i j v : Rigidity.Slot k} {U : Finset (Rigidity.Slot k)}
  {l : List Word}

def fee (W : Rigidity.Slot k → Word) (C : State) : Rigidity.Prices k :=
  fun i => -(C (W i)).1

lemma transfer_soft (t x y : ℝ) :
    t * pressD ((x - -y)/t) = 2*log 2*t - soft t (x+y) := by
  rw [sub_neg_eq_add,pressD,soft]
  ring

lemma end_total (h : Labeling L W) (H : Growth p) (x : Sorted p l)
    (el : l.toFinset = U.image W) :
    ((∑ i ∈ U, (2*p (W i)*log 2 - Ties.bonus p (W i))) -
      ∑ i, fee W (sweep p 0 0 l) i) - ∑ i ∈ U, p (W i) =
        cost p (U.image W) := by
  have reduce : (∑ i ∈ U, fee W (sweep p 0 0 l) i) =
      ∑ i, fee W (sweep p 0 0 l) i := by
    apply sum_subset (subset_univ _)
    intro i _ e
    have a : W i ∉ l := by
      intro v
      have w := List.mem_toFinset.mpr v
      rw [el] at w
      obtain ⟨j,y,jw⟩ := mem_image.mp w
      exact e (h.inj jw ▸ y)
    rw [fee,absent_zero p 0 (C:=0) rfl a,Prod.fst_zero,neg_zero]
  rw [←reduce,sorted_value H x el,surplus,el,sum_image h.inj.injOn,Prod.fst_sum,
    ←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Prod.fst_add,Prod.fst_sub,freeTerm,leaf,children,fee]
  ring

lemma extend_sorted (h : Labeling L W) (g : Sorted p l) (m : v ∉ U)
    (e : l.toFinset = U.image W) (z : ∀ j ∈ U, p (W j) ≤ p (W v)) :
    Sorted p (l++[W v]) := by
  refine ⟨List.nodup_append.mpr ⟨g.1,by simp,?_⟩,List.pairwise_append.mpr ⟨g.2,by simp,?_⟩⟩
  · intro j a t b c
    have u := List.mem_toFinset.mpr a
    rw [e,c,List.mem_singleton.mp b] at u
    obtain ⟨i,y,iW⟩ := mem_image.mp u
    exact m (h.inj iW ▸ y)
  intro j a t b
  have u := List.mem_toFinset.mpr a
  rw [e] at u
  obtain ⟨i,y,rfl⟩ := mem_image.mp u
  rw [List.mem_singleton.mp b]
  exact z i y

#print axioms Ties.Link.end_total
#print axioms Ties.Link.extend_sorted
end
end Ties.Link
