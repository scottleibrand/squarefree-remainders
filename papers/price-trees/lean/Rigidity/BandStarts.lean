import Rigidity.WholeData
namespace Rigidity
open Finset
noncomputable section

theorem bandStarts {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k}
    (hp : prefixRows L F.V) (htop : F.V (Fin.last r) = ⊤) :
    ∃ (n : Fin (r+1) → ℕ) (a : Fin (k-1) → Fin (r+1)),
      (∀ i, F.V i = rowSpace L (n i)) ∧ (∀ i, n i ≤ k-1) ∧
        Monotone a ∧ ∀ i j, j.val < n i ↔ a j ≤ i := by
  obtain ⟨m,he⟩ := hp
  let n (i) := min (m i) (k-1)
  have hn (i) : n i ≤ k-1 := min_le_right _ _
  have eq (i) : F.V i = rowSpace L (n i) := by
    ext x
    rw [he]
    change _ ↔ ∀ j : Fin (k-1), n i ≤ j.val → _
    exact forall_congr' fun j => imp_congr_left (by unfold n; omega)
  have mono : Monotone n := by
    intro i j hij
    by_contra! h
    have hu := F.growing.monotone hij
    rw [eq,eq] at hu
    exact (rowSpace_mono L h (hn _)).not_ge hu
  have last : n (Fin.last r) = k-1 := by
    by_contra e
    have hu := rowSpace_mono L (lt_of_le_of_ne (hn _) e) le_rfl
    rw [← eq,htop] at hu
    exact hu.not_ge le_top
  let S (i : Fin (k-1)) := univ.filter fun j => i.val < n j
  have hs (i) : (S i).Nonempty := ⟨Fin.last r,mem_filter.mpr ⟨mem_univ _,last.symm ▸ i.isLt⟩⟩
  let a (i) := (S i).min' (hs i)
  have ha (i) := (mem_filter.mp ((S i).min'_mem (hs i))).2
  have main (i j) : j.val < n i ↔ a j ≤ i :=
    ⟨fun h => min'_le (S j) i (mem_filter.mpr ⟨mem_univ _,h⟩),fun h => (ha j).trans_le (mono h)⟩
  exact ⟨n,a,eq,hn,fun i j h => (main _ _).mp (lt_of_le_of_lt h (ha j)),main⟩
end
end Rigidity
