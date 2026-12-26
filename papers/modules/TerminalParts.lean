import TerminalCut

/-! Sum the groups for the viable completions. Replacing a partially
covered group by the empty set loses at most one group's capacity. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement Spread
open scoped Classical
noncomputable section
variable {h k j n : ℕ} {s t : Finset ℕ} {F : Finset (Finset ℕ)}

def part (h : ℕ) (F : Finset (Finset ℕ)) (s : Finset ℕ) :=
  F.filter (belongs h s)

lemma partition (inc : F ⊆ layer h k) (fit : k+j ≤ h) :
    (∑ s ∈ layer h (k+j), size (part h F s)) = size F := by
  have one (t) (m : t ∈ F) : ∑ s ∈ layer h (k+j), flag (belongs h s t) = 1 := by
    obtain ⟨s,xs,bt⟩ := complete (inc m) fit
    have eq : ((layer h (k+j)).filter fun u => belongs h u t) = {s} := by
      ext u
      rw [mem_filter,mem_singleton]
      exact ⟨fun ⟨y,b⟩ => unique y xs b bt,by rintro rfl; exact ⟨xs,bt⟩⟩
    rw [flag_sum,eq,size,card_singleton,Nat.cast_one]
  have by_flag (s) : size (part h F s) = ∑ t ∈ F, flag (belongs h s t) :=
    (flag_sum ..).symm
  simp_rw [by_flag]
  rw [sum_comm]
  exact (sum_congr rfl one).trans (sum_size ..)

lemma cap (inc : F ⊆ layer h k) (xs : s ∈ layer h (k+j)) :
    size (part h F s) ≤ ((k+j).choose j : ℝ) := by
  have sub : part h F s ⊆ powersetCard k s := by
    intro t ht
    obtain ⟨m,a,_⟩ := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨a,(layer_mem.mp (inc m)).2⟩
  have b := size_mono sub
  change _ ≤ ((powersetCard k s).card:ℝ) at b
  rwa [card_powersetCard,(layer_mem.mp xs).2,
    Nat.choose_symm_of_eq_add (show k+j=k+j from rfl)] at b

theorem cut (inc : F ⊆ viable h k n) (fit : k+j ≤ h) :
    0 ≤ size F - (∑ s ∈ viable h (k+j) n, size (part h F s)) ∧
    size F - (∑ s ∈ viable h (k+j) n, size (part h F s)) ≤ ((k+j).choose j:ℝ) := by
  let A := layer h (k+j)
  let R := A.filter (crosses h k n)
  let f := fun s => size (part h F s)
  have sub : F ⊆ layer h k := inc.trans (filter_subset ..)
  have b : viable h (k+j) n ⊆ A := filter_subset ..
  have eq : size F - (∑ s ∈ viable h (k+j) n, f s) =
      ∑ s ∈ A \ viable h (k+j) n, f s := by
    rw [sub_eq_iff_eq_add, sum_sdiff b,partition sub fit]
  change 0 ≤ size F - (∑ s ∈ viable h (k+j) n, f s) ∧
    size F - (∑ s ∈ viable h (k+j) n, f s) ≤ _
  rw [eq]
  refine ⟨sum_nonneg (fun _ _ => size_nonneg _),?_⟩
  have u : R ⊆ A \ viable h (k+j) n := by
    intro s hs
    obtain ⟨m,le,_⟩ := mem_filter.mp hs
    exact mem_sdiff.mpr ⟨m,fun v => le.not_gt (mem_filter.mp v).2⟩
  have e : ∑ s ∈ R, f s = ∑ s ∈ A \ viable h (k+j) n, f s := by
    apply sum_subset u
    intro s hs out
    obtain ⟨m,no⟩ := mem_sdiff.mp hs
    have z : part h F s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨w,a⟩ := mem_filter.mp ht
      exact out (mem_filter.mpr ⟨m,le_of_not_gt (fun lt => no (mem_filter.mpr ⟨m,lt⟩)),t,inc w,a⟩)
    simp [f,z,size]
  rw [← e]
  have small : size R ≤ 1 := by
    unfold size
    exact_mod_cast one_split h k j n
  exact (sum_le_sum fun s hs => cap sub (mem_filter.mp hs).1).trans
    ((sum_scale ..).le.trans (mul_le_of_le_one_left (by positivity) small))

#print axioms cut
end
end Terminal
