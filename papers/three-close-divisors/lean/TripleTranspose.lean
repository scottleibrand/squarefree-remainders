import TripleKeep
namespace TripleCount
open Finset
open scoped Classical
noncomputable section

abbrev History := Σ _ : Tiles, Sheet
def cellsOf (h : History) := h.1.image h.2
def histories (F : Finset Tiles) (M : ℕ → Tiles) (l w : ℝ) :=
  F.sigma (fun S => kept S M l w)
def sourceOf (h : History) (j : ℕ) :=
  if a : ∃ i ∈ h.1, h.2 i = j then a.choose else 0

variable {F : Finset Tiles} {M : ℕ → Tiles} {l w : ℝ}
lemma histSpec {h : History} (hh : h ∈ histories F M l w) :
    h.1 ∈ F ∧ (∀ i ∈ h.1, h.2 i ∈ M i) ∧ (∀ i ∉ h.1, h.2 i = 0) ∧
      Set.InjOn h.2 h.1 ∧ ∀ i ∈ h.1, sourceOf h (h.2 i) = i := by
  obtain ⟨a,b,c⟩ := keptSpec (mem_sigma.mp hh).2
  refine ⟨(mem_sigma.mp hh).1,(rowSpec.mp a).1,(rowSpec.mp a).2,b,?_⟩
  intro i hi
  have e : ∃ j ∈ h.1, h.2 j = h.2 i := ⟨i,hi,rfl⟩
  rw [sourceOf,dite_eq_left e]
  exact b e.choose_spec.1 hi e.choose_spec.2

lemma reflSource {h : History} (hh : h ∈ histories F M l w) {j : ℕ} (hj : j ∈ cellsOf h) :
    sourceOf h j ∈ h.1 ∧ h.2 (sourceOf h j) = j := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [(histSpec hh).2.2.2.2 i hi]
  exact ⟨hi,rfl⟩

lemma recover {h : History} (hh : h ∈ histories F M l w) :
    (cellsOf h).image (sourceOf h) = h.1 := by
  exact Subset.antisymm (fun j hj => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (reflSource hh hi).1) (fun j hj =>
    mem_image.mpr ⟨h.2 j,mem_image_of_mem h.2 hj,(histSpec hh).2.2.2.2 j hj⟩)

def clocks (P : Tiles) (M : ℕ → Tiles) (j : ℕ) := P.filter (fun i => j ∈ M i)

/-- For one unordered spatial set, forgetting the constraint that a slot
can be used at most once only increases its mass. -/
theorem oneFiber {P : Tiles} (sub : ∀ S ∈ F, S ⊆ P) (I : Tiles)
    (a : ℕ → ℝ) (ha : ∀ i ∈ P, 0 ≤ a i) :
    (∑ h ∈ histories F M l w with cellsOf h = I, ∏ i ∈ h.1, a i) ≤
      ∏ j ∈ I, ∑ i ∈ clocks P M j, a i := by
  let H := (histories F M l w).filter (fun h => cellsOf h = I)
  let f (h : History) : Draw I := fun j _ => sourceOf h j
  have go (h) (hh : h ∈ H) : f h ∈ I.pi (clocks P M) := by
    obtain ⟨u,e⟩ := mem_filter.mp hh
    apply mem_pi.mpr
    intro j hj
    obtain ⟨b,c⟩ := reflSource u (show j ∈ cellsOf h by rwa [e])
    have t := histSpec u
    exact mem_filter.mpr ⟨sub h.1 t.1 b,(congrArg (fun k => k ∈ M (sourceOf h j)) c).mp (t.2.1 _ b)⟩
  have inj : Set.InjOn f ↑H := by
    intro h hh g hg fg
    obtain ⟨u,e⟩ := mem_filter.mp hh
    obtain ⟨v,d⟩ := mem_filter.mp hg
    have eq (j) (hj : j ∈ I) : sourceOf h j = sourceOf g j :=
      congrArg (fun t : Draw I => t j hj) fg
    have sets : h.1 = g.1 := by
      rw [← recover u,← recover v,e,d]
      exact image_congr eq
    have vals : h.2 = g.2 := by
      funext i
      by_cases hi : i ∈ h.1
      · have a' : h.2 i ∈ I := e ▸ (show h.2 i ∈ cellsOf h from mem_image_of_mem h.2 hi)
        have x := eq (h.2 i) a'
        rw [(histSpec u).2.2.2.2 i hi] at x
        have y := (reflSource v (show h.2 i ∈ cellsOf g by rwa [d])).2
        rw [← x] at y
        exact y.symm
      rw [(histSpec u).2.2.1 i hi,(histSpec v).2.2.1 i (by rwa [← sets])]
    exact Sigma.ext sets (heq_of_eq vals)
  rw [prod_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show H.image f ⊆ I.pi (clocks P M) from
    image_subset_iff.mpr go) (fun x hx _ => prod_nonneg fun j _ =>
      ha _ (mem_filter.mp (mem_pi.mp hx j.val j.property)).1))
  rw [sum_image inj]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨u,e⟩ := mem_filter.mp hh
  have one : Set.InjOn (sourceOf h) ↑I := by
    intro i hi j hj q
    rw [← e] at hi hj
    exact (reflSource u hi).2.symm.trans ((congrArg h.2 q).trans (reflSource u hj).2)
  have r := recover u
  rw [e] at r
  rw [←r,prod_image one]
  exact (prod_attach I (fun j => a (sourceOf h j))).symm.le

end
end TripleCount
#print axioms TripleCount.oneFiber

namespace TripleCount
open Finset Real
open scoped Classical
noncomputable section

def collection (F : Finset Tiles) (M : ℕ → Tiles) (l w : ℝ) :=
  (histories F M l w).image cellsOf

theorem transposeSum {F : Finset Tiles} {M : ℕ → Tiles} {l w : ℝ}
    {P : Tiles} (sub : ∀ S ∈ F, S ⊆ P)
    (a : ℕ → ℝ) (ha : ∀ i ∈ P, 0 ≤ a i) :
    (∑ S ∈ F, ((kept S M l w).card:ℝ) * ∏ i ∈ S, a i) ≤
      ∑ I ∈ collection F M l w, ∏ j ∈ I, ∑ i ∈ clocks P M j, a i := by
  have cover (h : History) (hh : h ∈ histories F M l w) :
      cellsOf h ∈ collection F M l w := mem_image_of_mem _ hh
  refine le_trans ?_ (sum_le_sum fun I _ => oneFiber (M:=M) (l:=l) (w:=w) sub I a ha)
  rw [sum_fiberwise_of_maps_to cover, histories,sum_sigma]
  simp

theorem collectionGood {F : Finset Tiles} {M : ℕ → Tiles} {N : ℕ} {A : ℝ}
    (size : ∀ S ∈ F, (S.card:ℝ) ≤ exp (L N)^2)
    (small : ∀ S ∈ F, ∀ x ∈ rows S M, ∑ i ∈ S, val (L N) x i ≤ log N / 4)
    (I : Tiles) (h : I ∈ collection F M (L N) (log A + 1)) :
    good (edge (L N)) (fun i => edge (L N) (i+1)) A N (L N) I := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h
  have u := histSpec hg
  have z := keptSpec (mem_sigma.mp hg).2
  have inj : Set.InjOn (sourceOf g) ↑(cellsOf g) := fun i hi j hj q =>
    (reflSource hg hi).2.symm.trans ((congrArg g.2 q).trans (reflSource hg hj).2)
  refine ⟨?_,?_,fun j => edge (L N) (j+1),fun i _ =>
    ⟨edge_mono _ (Nat.le_succ i),le_rfl⟩,?_⟩
  · rw [cellsOf,card_image_of_injOn u.2.2.2.1]
    exact size _ u.1
  · rw [cellsOf,sum_image u.2.2.2.1]
    exact small _ u.1 _ z.1
  · have eq : Free (log A+1) (cellsOf g) (val (L N) g.2 ∘ sourceOf g) :=
      liftFree inj (recover hg).subset z.2.2
    intro U hu V hv W hw
    have r (R : Tiles) (hr : R ⊆ cellsOf g) :
        (∑ j ∈ R, edge (L N) (j+1)) = ∑ j ∈ R, (val (L N) g.2 ∘ sourceOf g) j :=
      sum_congr rfl fun j hj => by rw [Function.comp_apply,val,(reflSource hg (hr hj)).2]
    rw [r U hu,r V hv,r W hw]
    exact eq U hu V hv W hw
end
end TripleCount
#print axioms TripleCount.transposeSum
#print axioms TripleCount.collectionGood
