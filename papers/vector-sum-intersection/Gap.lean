import Pivot

/-! Compress only the shared intervals. Each endpoint label h ↦ x or d
is an original rank. A tag on a shared interval must increase strictly
across disjoint intervals in left-to-right order at that coordinate. -/
namespace Pivot
open Finset
noncomputable section
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]

theorem gap_size {k u t : ℕ} (hk : 0 < k) (x d tag : I → H → ℕ)
    (own : ∀ i h, 0 < d i h → x i h < d i h)
    (cross : ∀ i j, i ≠ j → ∃ h, 0 < d i h ∧ d i h ≤ x j h)
    (w : ∀ i, width (x i) (d i) ≤ u) (o : ∀ i, overlap (x i) (d i) ≤ t)
    (labels : ∀ i h, 0 < x i h → 0 < d i h → 0 < tag i h ∧ tag i h ≤ k)
    (ordered : ∀ i j h, 0 < x i h → 0 < d i h → 0 < d j h →
        d i h ≤ x j h → tag i h < tag j h) :
    Fintype.card I ≤ 3^u * k^(t-1) := by
  let y (i : I) (h : H) := if x i h = 0 then 0 else if d i h = 0 then k+1 else tag i h
  let e (i : I) (h : H) := if d i h = 0 then 0 else y i h + 1
  have ye (i : I) (h : H) : 0 < e i h ↔ 0 < d i h := by
    unfold e
    split <;> omega
  have yx (i : I) (h : H) : 0 < y i h ↔ 0 < x i h := by
    have := labels i h
    unfold y
    split_ifs <;> omega
  apply size hk y e
  · intro i h he
    have := (ye i h).mp he
    have := labels i h
    unfold y
    split_ifs <;> omega
  · intro i h he
    unfold e at *
    split at he <;> split <;> omega
  · intro i j ne
    obtain ⟨h,hp,hit⟩ := cross i j ne
    have := own i h hp
    have := labels i h
    have := labels j h
    have := ordered i j h
    refine ⟨h,(ye i h).mpr hp,?_⟩
    dsimp only [e,y]
    split_ifs <;> omega
  · intro i
    simpa only [width,ye,yx] using (show width (x i) (d i) ≤ u from w i)
  · intro i
    simpa only [overlap,shared,ye,yx] using (show overlap (x i) (d i) ≤ t from o i)

#print axioms gap_size
end
end Pivot
