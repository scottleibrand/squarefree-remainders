import Rigidity.MemoryMarginal
import Rigidity.SharpBetaDelete

/-! Accepted tests control the surplus on every ancestral ideal. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memorySuper (L : SplitRows k) (p : Prices k) (e : ℝ) :=
  ∀ A, lowerIdeal L A → A.Nonempty →
    1/20 ≤ lowerSurplus L A p + 2 * e * ∑ i ∈ A, p i

/-- Rational estimates are represented by their real images. -/
def memoryTest (x y e : ℝ) := ∃ t : ℝ, y ≤ t ∧ |t-x| ≤ e/4

structure MemoryChecks (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (n : ℕ) : Prop where
  cone : memoryCone L p
  chrono : lowerOrder L τ
  first : ∀ A ⊆ lowerPrefix τ n, lowerIdeal L A → A.Nonempty →
    memoryTest (lowerSurplus L A p) (1/16) (memoryE n)
  merged : ∀ w, n ≤ (τ w).val →
    ∃ u B, splitAncestor L u w ∧
      B ⊆ lowerPrefix τ (τ w).val ∩ memoryTree L u ∧ memoryIdeal L u (insert w B) ∧
      memoryAgree L u w (lowerPrefix τ (τ w).val) B ∧ n ≤ B.card ∧
      memoryTest (memoryMarginal L p B w) (-3*memoryE n*p u) (memoryE n*p u)

theorem memory_small (hn : 16 ≤ n) : memoryE n ≤ 1/1000000 :=
  (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num) hn).trans (by norm_num)

theorem MemoryChecks.entry (h : MemoryChecks L p τ n) (hk : 2 ≤ k) (hc : canonicalRows L)
    (w : Slot k) (hw : n ≤ (τ w).val) :
    -(198/100)*memoryE n*p w ≤ memoryMarginal L p (lowerPrefix τ (τ w).val) w := by
  obtain ⟨u,B,hu,hs,hB,hg,hn,t,ht,he⟩ := h.merged w hw
  have hb := lowerPrefix_ideal h.chrono ((τ w).val+1)
  rw [lowerPrefix_succ,τ.symm_apply_apply] at hb
  have h' := memory_marginal_error hk hc h.cone hu
    (lowerPrefix_ideal h.chrono _) hb (by simp) hs hB hg hn
  linarith only [(abs_le.mp he).2,(abs_le.mp h').1,ht,
    mul_le_mul_of_nonneg_left (h.cone.2 u w hu) (memoryE_pos n).le]

theorem memory_prefix_nonempty (ho : lowerOrder L τ) (ha : lowerIdeal L A)
    (hne : A.Nonempty) (hn : 1 ≤ n) :
    (A ∩ lowerPrefix τ n).Nonempty := by
  obtain ⟨u,hu⟩ := hne
  let v : Slot k := ⟨0,by have := u.isLt; omega⟩
  have h := lowerPrefix_ideal ho (v.val+1)
  rw [lowerPrefix_succ,show v.val = 0 from rfl,lowerPrefix_zero] at h
  have he := sharpRoot_common ha ⟨u,hu⟩ h
  refine ⟨τ.symm v,mem_inter.mpr ⟨he,?_⟩⟩
  rw [lowerPrefix_mem,τ.apply_symm_apply]
  exact hn

theorem MemoryChecks.super (h : MemoryChecks L p τ n) (hk : 2 ≤ k)
    (hc : canonicalRows L) (hn : 16 ≤ n) : memorySuper L p (memoryE n) := by
  intro A ha hne
  have base (B : SplitSet k) (hb : B ⊆ lowerPrefix τ n) (hi : lowerIdeal L B)
      (he : B.Nonempty) :
      1/20 ≤ lowerSurplus L B p + 2 * memoryE n * ∑ i ∈ B, p i := by
    obtain ⟨t,ht,he'⟩ := h.first B hb hi he
    have hp : 0 ≤ 2 * memoryE n * ∑ i ∈ B, p i :=
      mul_nonneg (mul_nonneg (by norm_num) (memoryE_pos n).le)
        (sum_nonneg (fun i _ => (h.cone.1 i).le))
    linarith only [memory_small hn,ht,(abs_le.mp he').2,hp]
  by_cases hs : A ⊆ lowerPrefix τ n
  · exact base _ hs ha hne
  obtain ⟨u,_,hu⟩ := not_subset.mp hs
  have hn' : n ≤ k-1 :=
    (le_of_not_gt (mt lowerPrefix_mem.mpr hu)).trans (τ u).isLt.le
  have step (m) (hm : n ≤ m) (hm' : m ≤ k-1) :
      1/20 ≤ lowerSurplus L (A ∩ lowerPrefix τ m) p +
        2 * memoryE n * ∑ i ∈ A ∩ lowerPrefix τ m, p i := by
    induction m,hm using Nat.le_induction with
    | base =>
      exact base _ inter_subset_right (sharpInter ha (lowerPrefix_ideal h.chrono _))
        (memory_prefix_nonempty h.chrono ha hne (by omega))
    | succ m hm ih =>
      let j : Slot k := ⟨m,hm'⟩
      let w := τ.symm j
      have hv : w ∉ lowerPrefix τ m := by simp [w,j]
      have he : lowerPrefix τ (m+1) = insert w (lowerPrefix τ m) :=
        lowerPrefix_succ τ j
      have hh := ih (by omega)
      by_cases hw : w ∈ A
      · have e : A ∩ lowerPrefix τ (m+1) = insert w (A ∩ lowerPrefix τ m) := by
          rw [he]; ext x; by_cases hx : x = w <;> simp [hx,hw]
        have hb := sharpInter ha (lowerPrefix_ideal h.chrono (m+1))
        rw [e] at hb
        have h₁ := lowerPrefix_ideal h.chrono m
        have h₂ := sharpMarginal hk hc h.cone.lower (sharpInter ha h₁) h₁
          inter_subset_right hv hb
        have h₃ := h.entry hk hc w (by simpa [w,j])
        rw [memoryMarginal,show τ w = j from τ.apply_symm_apply _,show j.val = m from rfl] at h₃
        rw [e,sum_insert (by simp [hv])]
        linarith only [hh,h₂,h₃,mul_pos (memoryE_pos n) (h.cone.1 w)]
      have e : A ∩ lowerPrefix τ (m+1) = A ∩ lowerPrefix τ m := by
        rw [he]; ext x; by_cases hx : x = w <;> simp [hx,hw]
      rwa [e]
  simpa only [lowerPrefix_last,inter_univ] using step (k-1) hn' le_rfl

end
end Rigidity
