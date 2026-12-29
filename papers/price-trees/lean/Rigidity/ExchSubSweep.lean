import Rigidity.ExchSubState

/-! The cost determinant persists through the sweep, including the
optional insertions and ties between prices. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

variable {T : SplitSet k} {C : SplitSet k → Prices k}

structure exchPair (L : SplitRows k) (A : SplitSet k) (v w : Slot k) : Prop where
  a : lowerIdeal L A
  ne : v ≠ w
  v0 : v ∉ A
  w0 : w ∉ A
  av : lowerIdeal L (insert v A)
  aw : lowerIdeal L (insert w A)

theorem exchPair.swap (h : exchPair L A v w) : exchPair L A w v :=
  ⟨h.a,h.ne.symm,h.w0,h.v0,h.aw,h.av⟩

theorem exchPair.left (h : exchPair L A v w) : v ∉ exchAnc L w := by
  intro he
  exact h.v0 ((mem_insert.mp (h.aw _ _ (exchAnc_mem.mp he) (mem_insert_self _ _))).resolve_left h.ne)

theorem exchPair.both (h : exchPair L A v w) : lowerIdeal L (insert v (insert w A)) := by
  intro i j e hj
  rcases mem_insert.mp hj with rfl|hj
  · exact insert_subset_insert _ (subset_insert _ _) (h.av _ _ e (mem_insert_self _ _))
  exact mem_insert_of_mem (h.aw _ _ e hj)

def exchFour (r : ℝ) (L : SplitRows k) (A : SplitSet k) (v w : Slot k)
    (C : SplitSet k → Prices k) :=
  exchSquare r L v w (C A) (C (insert v A)) (C (insert w A)) (C (insert v (insert w A)))

theorem exchFour.swap (h : exchFour r L A v w C) : exchFour r L A w v C := by
  unfold exchFour
  rw [insert_comm w v]
  exact exchSquare.swap h

theorem exchFour.mark (h : exchFour (p v) L A v w C) (hp : lowerCone L p)
    (g : exchPair L A v w) (e : exchKnown T C) (hv : v ∉ T) :
    exchFour (p v) L A v w (exchSweep L p v C) := by
  unfold exchFour at *
  have hv' : v ∉ insert w A := by simp [g.ne,g.v0]
  simp only [exchSweep,g.v0,hv',mem_insert_self,↓reduceIte,e.insert hv,exchUpdate]
  exact exchSquare.mark (hp.1 _) (exchL_le hp) h.c0 h.e0 h.ce g.left g.swap.left

theorem exchFour.sweep (h : exchFour (p u) L A v w C) (hp : lowerCone L p)
    (g : exchPair L A v w) (e : exchKnown T C) (hu : u ∉ T)
    (ht : lowerIdeal L T) :
    exchFour (p u) L A v w (exchSweep L p u C) := by
  by_cases hv : u = v
  · subst u
    exact h.mark hp g e hu
  by_cases hw : u = w
  · subst u
    exact (h.swap.mark hp g.swap e hu).swap
  by_cases hm : u ∈ A
  · unfold exchFour at *
    simp only [exchSweep,hm,mem_insert,or_true,↓reduceIte,exchUpdate]
    refine exchSquare.progress h (hp.1 _) (exchL_le hp)
      (fun a => g.v0 (g.a _ _ (exchAnc_mem.mp a) hm))
      (fun a => g.w0 (g.a _ _ (exchAnc_mem.mp a) hm)) ?_ ?_
    · intro ha
      have h' : v ∉ T := fun hg => hu (ht _ _ (exchAnc_mem.mp ha) hg)
      exact ⟨e.insert h',e.insert h'⟩
    intro ha
    have h' : w ∉ T := fun hg => hu (ht _ _ (exchAnc_mem.mp ha) hg)
    rw [insert_comm v w]
    exact ⟨e.insert h',e.insert h'⟩
  simpa only [exchFour,exchSweep,mem_insert,hm,hv,hw,or_self,↓reduceIte] using h

theorem exchPrefix.erase (ht : exchPrefix τ T) (hu : u ∈ T)
    (hm : ∀ i ∈ T, τ i ≤ τ u) :
    exchPrefix τ (T.erase u) ∧ (∀ i, τ i < τ u → i ∈ T.erase u) := by
  constructor
  · intro i j hij hj
    have h := mem_of_mem_erase hj
    exact mem_erase.mpr ⟨fun e => hij.not_ge (e.symm ▸ hm j h),ht _ _ hij h⟩
  exact fun i e => mem_erase.mpr ⟨(ne_of_apply_ne _ e.ne),ht _ _ e hu⟩

theorem exchSchedule (hb : exchOneStep) (hm : lowerOrderMax) (hk : 2 ≤ k)
    (hc : canonicalRows L) (hp : lowerCone L p) (g : exchPair L A v w)
    (ho : ∀ i j, p i < p j → τ i < τ j)
    (ht : exchPrefix τ T) (hr : 0 < r) (hr' : ∀ i ∈ T, p i ≤ r) :
    ∃ C : SplitSet k → Prices k, exchKnown T C ∧
      (∀ B, lowerIdeal L B → exchState L p τ B T (C B)) ∧ exchFour r L A v w C := by
  have anc : ∀ i j, splitAncestor L i j → τ i < τ j :=
    fun i j e => ho i j (by linarith [hp.1 i,hp.2 _ _ e])
  induction T using Finset.strongInductionOn generalizing r with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨u,hu,hmax⟩ := T.exists_max_image τ he
      obtain ⟨ht',hu'⟩ := ht.erase hu hmax
      have bound : ∀ i ∈ T.erase u, p i ≤ p u :=
        fun i hi => le_of_not_gt fun e => (ho _ _ e).not_ge (hmax i (mem_of_mem_erase hi))
      obtain ⟨C,hC,hS,hF⟩ := ih _ (erase_ssubset hu) ht' (hp.1 _) bound
      have ideal : lowerIdeal L (T.erase u) := fun _ _ e => ht' _ _ (anc _ _ e)
      have h' := hF.sweep hp g hC (notMem_erase _ _) ideal
      refine ⟨exchSweep L p u C,?_,?_,exchSquare.price h' (hp.1 _) (hr' _ hu)⟩
      · simpa only [insert_erase hu] using hC.sweep (p := p) (u := u) (L := L)
      intro B ha
      simpa only [insert_erase hu] using (hS _ ha).sweep hb hk hc hp ha anc ht'
        (notMem_erase _ _) hu'
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => 0,fun _ _ _ => rfl,fun _ ha => .zero hm hk hc hp ha ho,
      exchSquare.diag le_rfl le_rfl .refl⟩

end
end Rigidity
