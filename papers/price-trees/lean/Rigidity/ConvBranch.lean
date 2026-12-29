import Rigidity.ConvSide
import Rigidity.BottomBranchesProof

/-! Atom comparisons at an arbitrary retained history. A flip of a free
projected child sends zero to the union of the signs and sends each
separate sign to zero. The map reflects all lower suffixes on each
source event because the old and new letters together identify the
two representative bits. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Fin k} {v j : Slot k} {A : SplitSet k}
  {d : Bool} {x y : BitColumn k} {τ : Equiv.Perm (Slot k)}
  {p : Prices k} {q : BitColumn k → ℝ}

private theorem kept_left (hc : canonicalRows L) (ha : legalSplits L i A)
    (hv : v ∈ A) (x) : retainedBits L A x (L.left v) = x (L.left v) :=
  retainedBits_apply fun _ h => ha.ancestor (hc.left_true h) hv

private theorem kept_right (hc : canonicalRows L) (ha : legalSplits L i A)
    (hv : v ∈ A) (x) : retainedBits L A x (L.right v) = x (L.right v) := by
  apply retainedBits_apply
  intro j hj
  by_cases e : j = v
  · exact e.symm ▸ hv
  exact ha.ancestor (hc.left_true ((L.off v j e).trans hj)) hv

theorem fixed_child (hc : canonicalRows L) (ha : legalSplits L i A)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (hf : ¬ childFree L A v d x) (h : keptHistory L τ A v x y)
    {z} (hz : onSide L v d z) :
    retainedBits L A x z = retainedBits L A y z := by
  have hm : sideMixed L v d (retainedBits L A x) := by
    unfold childFree at hf
    push Not at hf
    obtain ⟨j,hj,h₁,h₂,h₃⟩ := hf
    exact ⟨j,⟨h₁,h₂⟩,by simpa only [retainedBits_eq hc ha,ite_eq_left hj] using h₃⟩
  refine side_bits hc ?_ hm hz
  intro j hj
  rw [retainedBits_eq hc ha,retainedBits_eq hc ha]
  by_cases e : j ∈ A
  · rw [h j e (ho _ _ hj.1)]
  simp [e]

private theorem flip_change (d : Bool) (y : BitColumn k) :
    letterCode L v (flipSide L v d y) = 0 ↔ letterCode L v y ≠ 0 := by
  cases d <;> cases hy : y (L.left v) <;> cases hy' : y (L.right v) <;>
    norm_num [letterCode,splitLetter,liftBits,flipSide,side_left,side_right,hy,hy']

private theorem flip_rep (d : Bool)
    (h : splitLetter L v x = splitLetter L v y)
    (h' : splitLetter L v (flipSide L v d x) = splitLetter L v (flipSide L v d y)) :
    flipSide L v d x (L.left v) = flipSide L v d y (L.left v) ∧
    flipSide L v d x (L.right v) = flipSide L v d y (L.right v) := by
  revert h h'
  cases d <;> cases hx : x (L.left v) <;> cases hx' : x (L.right v) <;>
    cases hy : y (L.left v) <;> cases hy' : y (L.right v) <;>
    norm_num [splitLetter,liftBits,flipSide,side_left,side_right,hx,hx',hy,hy']

theorem flip_reflects (hc : canonicalRows L) (d : Bool)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    {n : ℕ} (hn : n ≤ (τ v).val)
    (he : splitLetter L v x = splitLetter L v y)
    (h : tailObservation L τ n (flipSide L v d x) (flipSide L v d y)) :
    tailObservation L τ n x y := by
  have rep := flip_rep d he (h v hn)
  have eq (z) (hz : onSide L v d z) :
      flipSide L v d x z = flipSide L v d y z := by
    have step (u) (hu : onSide L v d u)
        (heq : flipSide L v d x u = flipSide L v d y u) :
        flipSide L v d x z = flipSide L v d y z := by
      have hl := side_const hc hz hu (tail_side ho hn h)
      unfold liftBits at hl
      rw [heq,sub_self] at hl
      split_ifs at hl <;> norm_num at * <;> grind
    cases d
    · exact step _ (side_left.mpr rfl) rep.1
    exact step _ (side_right.mpr rfl) rep.2
  have hf := flipSide_tail ho h (fun _ => eq)
  simpa only [flipSide_twice _ _ _ x,flipSide_twice _ _ _ y] using hf


theorem branch_flip (hc : canonicalRows L) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (ha : legalSplits L i A) (hv : v ∈ A) (hf : childFree L A v d x)
    (a : Fin 3) :
    eventMass q (fun y => keptHistory L τ A v x y ∧ letterCode L v y = a) ≤
    eventMass q (fun y => keptHistory L τ A v x y ∧ (letterCode L v y = 0 ↔ a ≠ 0)) := by
  have hv' := ha.1 hv
  refine optimal_injection v hp hs hq hm (mirrorSide L v d) (flipSide L v d) _ _
    (fun _ h => mirrorSide_support hv' d h) (mirrorSide_iff hc v d ho) (mirrorSide_twice L v d)
    ?_ (fun _ h => flipSide_support hv' d h) (fun y => mirrorSide_later L v d y ho) ?_ ?_
  · intro y z he hy
    exact ⟨fun j hj h => (hy.1 j hj h).trans (he j (Nat.zero_le _)),
      (letterCode_iff.mpr (he v (Nat.zero_le _))).symm.trans hy.2⟩
  · intro y hy z h
    constructor
    · intro j hj hlt
      refine Eq.trans ?_ (h j hlt.le)
      rw [flipSide_sign d y (τ.injective.ne_iff.mp hlt.ne') (fun g => hlt.not_gt (ho _ _ g))]
      rw [← hy.1 j hj hlt]
      split
      · rename_i he
        simp [hf j hj he.1 he.2]
      rfl
    rw [← letterCode_iff.mpr (h v le_rfl),flip_change,hy.2]
  intro n hn y hy z hz e
  exact flip_reflects hc d ho hn (letterCode_iff.mp (hy.2.trans hz.2.symm)) e


private theorem mirror_kept (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (hf : childFree L A v false x) (hg : childFree L A v true x)
    (h : keptHistory L τ A v x y) : keptHistory L τ A v x (mirror L v y) := by
  intro j hj hlt
  rw [mirror_sign _ _ _ _ (fun a => hlt.not_gt (ho _ _ a)),← h j hj hlt]
  split
  · rename_i ha
    rcases ha with ha|ha
    · exact (hlt.ne (congrArg τ ha)).elim
    have e : splitLetter L j x = 0 := by
      cases b : L.bit (L.left j) v
      · exact hf _ hj ha b
      exact hg _ hj ha b
    simp [e]
  rfl

theorem retainedAtoms_mass (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ)
    (A : SplitSet k) (v : Slot k) (x : BitColumn k) (a : Fin 3) :
    retainedAtoms L τ q A v x a =
      eventMass q (fun y => keptHistory L τ A v x y ∧ letterCode L v y = a) /
      blockMass q (keptHistory L τ A v) x := by
  unfold retainedAtoms reverseAtom eventMass
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases h : keptHistory L τ A v x y ∧ letterCode L v y = a <;> simp [h]

theorem branch_sign (hc : canonicalRows L) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (ha : legalSplits L i A) (hv : v ∈ A)
    (hf : childFree L A v false x) (hg : childFree L A v true x) :
    retainedAtoms L τ q A v x 1 = retainedAtoms L τ q A v x 2 := by
  have h₀ : legalSplits L i (initialSplits i) := by
    refine ⟨Subset.rfl,fun u w h hw => ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (show u.val < w.val from h.1.1) (mem_filter.mp hw).2⟩
  have he := optimal_invariant v hp hs hq hm (mirror L v)
    (fun y => keptHistory L τ A v x y ∧ letterCode L v y = 1)
    (fun _ h => mirror_support h₀ (ha.1 hv) h)
    (fun n y z => ⟨fun h => by
      simpa only [mirror_twice L v y,mirror_twice L v z] using mirror_tail hc v τ ho n h,
      fun h => mirror_tail hc v τ ho n h⟩)
    (fun y z e hy => ⟨fun j hj h => (hy.1 j hj h).trans (e j (Nat.zero_le _)),
        (letterCode_iff.mpr (e v (Nat.zero_le _))).symm.trans hy.2⟩)
  have hsign (y) : letterCode L v (mirror L v y) = 1 ↔ letterCode L v y = 2 := by
    have hne : ¬ splitAncestor L v v := fun h => lt_irrefl _ h.1
    have hD : splitLetter L v (mirror L v y) = -splitLetter L v y := by
      rw [mirror_sign _ _ _ _ hne,ite_eq_left (Or.inl rfl)]
    unfold letterCode
    rw [hD]
    cases hy : y (L.left v) <;> cases hy' : y (L.right v) <;>
      norm_num [splitLetter,liftBits,hy,hy']
  have e (y) : keptHistory L τ A v x (mirror L v y) ↔ keptHistory L τ A v x y :=
    ⟨fun h => by simpa only [mirror_twice L v y] using mirror_kept ho hf hg h,
      mirror_kept ho hf hg⟩
  simp only [hsign,e] at he
  rw [retainedAtoms_mass,retainedAtoms_mass,he]


private theorem branch_bounds (hc : canonicalRows L) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (ho : ∀ j u, splitAncestor L j u → τ j < τ u)
    (ha : legalSplits L i A) (hv : v ∈ A) (hf : childFree L A v d x) :
    let r := retainedAtoms L τ q A v x
    r 0 ≤ r 1 + r 2 ∧ r 1 ≤ r 0 ∧ r 2 ≤ r 0 := by
  let H := keptHistory L τ A v x
  let c := letterCode L v
  let m (a : Fin 3) := eventMass q (fun y => H y ∧ c y = a)
  have h₁ : m 1 ≤ m 0 := by
    simpa [m,H,c] using
      branch_flip hc hp hs hq hm ho ha hv hf 1
  have h₂ : m 2 ≤ m 0 := by
    simpa [m,H,c] using
      branch_flip hc hp hs hq hm ho ha hv hf 2
  have h₀ : m 0 ≤ m 1 + m 2 := by
    refine (branch_flip hc hp hs hq hm ho ha hv hf 0).trans_eq ?_
    unfold m eventMass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hh : c y = 0 ∨ c y = 1 ∨ c y = 2 := by
      generalize c y = a
      fin_cases a <;> simp
    unfold c H at *
    rcases hh with h|h|h <;> norm_num [h]
  have hz := pressBlock_nonneg hq.1.1 (keptHistory L τ A v) x
  dsimp only
  simp only [retainedAtoms_mass,← add_div]
  exact ⟨div_le_div_of_nonneg_right h₀ hz,div_le_div_of_nonneg_right h₁ hz,
    div_le_div_of_nonneg_right h₂ hz⟩

theorem branchChecks_proof (k : ℕ) : branchChecks k := by
  intro L hc p hcone hp i τ hs q hq hm A ha v hv x _
  have ho (j u) (h : splitAncestor L j u) : τ j < τ u :=
    hs j u (by linarith [hcone.2 j u h,hp j])
  dsimp only
  refine ⟨?_,fun h => branch_sign hc hp hs hq hm ho ha hv h.1 h.2,?_,?_⟩
  · rintro (h|h) <;> exact branch_bounds hc hp hs hq hm ho ha hv h
  · intro hf y hy
    simpa only [kept_left hc ha hv] using fixed_child hc ha ho hf hy (side_left.mpr rfl)
  intro hf y hy
  simpa only [kept_right hc ha hv] using fixed_child hc ha ho hf hy (side_right.mpr rfl)

theorem optimalBranches_proof (k : ℕ) : optimalBranches k :=
  optimalBranches_of_checks (branchChecks_proof k)

end
end Rigidity
