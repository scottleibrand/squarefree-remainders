import Rigidity.GradeBudget

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {r : ℕ} (G : GradeData k r)

theorem one_price_minimum (a : ℝ) (S : SplitSet k)
    (W : Fin (r+1) → SplitSpace k) (hm : Monotone W)
    (hl : axesPath (beforePrice G a) ≤ W) (hu : W ≤ axesPath (untilPrice G a))
    (hs : ∀ v, v ∉ S → ∀ i, axisStable v (W i)) (he : ∀ v ∈ S, G.p v = a)
    (hne : W ≠ axesPath (untilPrice G a)) :
    pathBudget G (axesPath (untilPrice G a)) < pathBudget G W := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    let B := fun i => coveredAxes (W i)
    have e : W = axesPath B := funext fun i => stable_axes fun v => hs v (notMem_empty _) i
    rw [e]
    refine coordinate_minimum G a B (fun _ _ hij => covered_mono (hm hij))
      (fun i => ?_) (fun i => ?_) (fun h => hne (e.trans (congrArg axesPath h)))
    · simpa only [B,axesPath,covered_axes] using covered_mono (hl i)
    simpa only [B,axesPath,covered_axes] using covered_mono (hu i)
  | @insert v S _ ih =>
    have hv := he v (mem_insert_self ..)
    let Z := fun i => reflectSpace v (W i)
    have hz : Monotone Z := fun i j h => Submodule.comap_mono (hm h)
    have hzl : axesPath (beforePrice G a) ≤ Z :=
      fun i => (reflected_bounds v (hl i) (hu i)).1
    have hzu : Z ≤ axesPath (untilPrice G a) :=
      fun i => (reflected_bounds v (hl i) (hu i)).2
    have eq : pathBudget G Z = pathBudget G W := by
      have eqi (i) : stageBudget G i (Z i) = stageBudget G i (W i) := by
        unfold stageBudget Z
        rw [reflect_rank,reflected_entropy (G.hq i) G.price]
        · rw [hv]; exact hl i
        rw [hv]; exact hu i
      simp only [pathBudget,eqi]
      unfold Z
      rw [reflect_rank]
    have hh (u) (h : u ∉ S) (i) :=
      stable_pair u v (W i) (or_iff_not_imp_left.mpr fun hn =>
        hs u (fun h' => (mem_insert.mp h').elim hn h) i)
    have he' (u) (h : u ∈ S) := he u (mem_insert_of_mem h)
    have h₁ := ih (W ⊓ Z) (hm.inf hz) (le_inf hl hzl) (inf_le_left.trans hu)
      (fun u h i => (hh u h i).1) he'
      (fun h => hne (hu.antisymm (h ▸ inf_le_left)))
    have h₂ : pathBudget G (axesPath (untilPrice G a)) ≤ pathBudget G (W ⊔ Z) := by
      by_cases h : W ⊔ Z = axesPath (untilPrice G a)
      · rw [h]
      exact (ih _ (hm.sup hz) (hl.trans le_sup_left) (sup_le hu hzu)
        (fun u h i => (hh u h i).2) he' h).le
    linarith [path_submodular G W Z]

theorem price_block (a : ℝ) (W : Fin (r+1) → SplitSpace k) (hm : Monotone W)
    (hl : axesPath (beforePrice G a) ≤ W) (hu : W ≤ axesPath (untilPrice G a))
    (hne : W ≠ axesPath (untilPrice G a)) :
    pathBudget G (axesPath (untilPrice G a)) < pathBudget G W := by
  refine one_price_minimum G a (univ.filter fun v => G.p v = a) W hm hl hu
    (fun v h i x hx => ?_) (fun _ hv => (mem_filter.mp hv).2) hne
  rcases lt_or_ge (G.p v) a with hv|hv
  · apply ((W i).sub_mem_iff_left hx).mp
    apply hl i
    intro j hj
    by_cases e : j = v
    · subst j
      have he : v ∉ untilPrice G a i := fun ht => hj
        (mem_filter.mpr ⟨(mem_filter.mp ht).1,hv⟩)
      simp [flipAxis,hu i hx v he]
    simp [flipAxis,e]
  have he : v ∉ untilPrice G a i := fun ht => h (mem_filter.mpr
    ⟨mem_univ _,le_antisymm (mem_filter.mp ht).2 hv⟩)
  rw [show flipAxis v x = x by
    funext j
    by_cases e : j = v
    · subst j; simp [flipAxis,hu i hx v he]
    simp [flipAxis,e]]
  exact hx

theorem axesPath_mono {B : Fin (r+1) → SplitSet k} (h : Monotone B) : Monotone (axesPath B) :=
  fun _ _ e => axesOf_mono (h e)

theorem low_mono (a : ℝ) : Monotone (axesPath (beforePrice G a)) :=
  axesPath_mono fun _ _ h => filter_subset_filter _ (G.grows h)

theorem low_le_until (a : ℝ) : axesPath (beforePrice G a) ≤ axesPath (untilPrice G a) :=
  fun _ => axesOf_mono fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩

theorem path_induction (S : SplitSet k) (hc : ∀ v ∈ S, ∀ j, G.p j ≤ G.p v → j ∈ S)
    (W : Fin (r+1) → SplitSpace k) (hm : Monotone W)
    (hu : W ≤ axesPath (fun i => G.A i ∩ S)) (hne : W ≠ axesPath (fun i => G.A i ∩ S)) :
    pathBudget G (axesPath (fun i => G.A i ∩ S)) < pathBudget G W := by
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · apply (hne (hu.antisymm ?_)).elim
      intro i x hx
      have he : x = 0 := funext fun j => hx j (by simp)
      rw [he]; exact (W i).zero_mem
    obtain ⟨v,hv,hmax⟩ := S.exists_max_image G.p hn
    let a := G.p v
    let T := univ.filter fun j => G.p j < a
    have ht : T ⊂ S :=
      ⟨fun j h => hc _ hv _ (mem_filter.mp h).2.le,
        fun e => (lt_irrefl a) (mem_filter.mp (e hv)).2⟩
    have he : (fun i => G.A i ∩ S) = untilPrice G a := by
      funext i
      ext j
      simp only [untilPrice,uptoAxes,mem_filter,mem_inter,a]
      exact and_congr_right fun _ => ⟨hmax j, hc _ hv j⟩
    have ht' : (fun i => G.A i ∩ T) = beforePrice G a := by
      funext i; ext j; simp [T,beforePrice,lowAxes]
    rw [he] at hu hne ⊢
    let V := axesPath (beforePrice G a)
    have hm' := low_mono G a
    by_cases hh : W ⊓ V = V
    · exact price_block G a W hm ((inf_eq_right.mp hh)) hu hne
    have hlt : pathBudget G V < pathBudget G (W ⊓ V) := by
      have h := ih T ht (fun _ h _ e => mem_filter.mpr
        ⟨mem_univ _,e.trans_lt (mem_filter.mp h).2⟩) (W ⊓ V) (hm.inf hm')
      rw [ht'] at h
      exact h inf_le_right hh
    have hu' : pathBudget G (axesPath (untilPrice G a)) ≤ pathBudget G (W ⊔ V) := by
      by_cases h : W ⊔ V = axesPath (untilPrice G a)
      · rw [h]
      exact (price_block G a _ (hm.sup hm') le_sup_right (sup_le hu (low_le_until G a)) h).le
    linarith [path_submodular G W V]

theorem graded_minimum (W : Fin (r+1) → SplitSpace k) (hm : Monotone W)
    (hu : W ≤ axesPath G.A) (hne : W ≠ axesPath G.A) :
    pathBudget G (axesPath G.A) < pathBudget G W := by
  have h := path_induction G univ (fun _ _ _ _ => mem_univ _) W hm
  simp only [inter_univ] at h
  exact h hu hne

end
end Rigidity
