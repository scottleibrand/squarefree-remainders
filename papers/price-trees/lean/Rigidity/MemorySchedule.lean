import Rigidity.MemoryScore

/-! Delete one terminal split at a time and record an actual schedule.
The schedule times are a separate output, needed for the time change. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {e : ℝ} {g b : Prices k}

def memorySlice (A : SplitSet k) (r : Slot k → ℕ) (j : ℕ) :=
  A.filter fun i => j ≤ r i

structure MemorySchedule (L : SplitRows k) (A : SplitSet k) (p : Prices k)
    (e : ℝ) (b : Prices k) where
  idx : Slot k → ℕ
  t : ℕ → ℝ
  f : ℕ → Prices k
  bound : ∀ v ∈ A, idx v < A.card
  distinct : ∀ v ∈ A, ∀ w ∈ A, idx v = idx w → v = w
  parent : ∀ v w, splitAncestor L v w → w ∈ A → idx w < idx v
  zero : t 0 = 0
  mono : Monotone t
  total : t A.card ≤ 20*priceEval p b
  score : ∀ j < A.card, MemoryScore L (memorySlice A idx j) p e (f j)
  pay : ∀ i, ∑ j ∈ range A.card,
    (t (j+1)-t j) * memoryPay (memorySlice A idx j) e (f j) i = b i

theorem memory_schedule (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (he : e ≤ 1/1000000) (hs : memorySuper L p e)
    (ha : lowerIdeal L A) (hb : 0 ≤ b) (ho : ∀ i ∉ A, b i = 0) :
    Nonempty (MemorySchedule L A p e b) := by
  induction A using Finset.strongInductionOn generalizing b with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · have he : b = 0 := funext fun i => ho _ (by simp)
      exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,by simp,by simp,by simp,rfl,
        monotone_const,by simp [he,priceEval],by simp,by simp [he]⟩⟩
    obtain ⟨g,hg⟩ := memory_score hk hc hp hs ha hne
    obtain ⟨v,hv,ha',u,hu,hb',ho'⟩ := hg.drop hp ha he hb ho
    obtain ⟨F⟩ := ih _ (erase_ssubset hv) ha' hb' ho'
    let r (i : Slot k) := if i = v then 0 else F.idx i + 1
    let t : ℕ → ℝ
      | 0 => 0
      | j+1 => u + F.t j
    let f : ℕ → Prices k
      | 0 => g
      | j+1 => F.f j
    have ht : t 0 = 0 := rfl
    have ht' (j) : t (j+1) = u + F.t j := rfl
    have hf : f 0 = g := rfl
    have hf' (j) : f (j+1) = F.f j := rfl
    have h0 : memorySlice A r 0 = A := by ext; simp [memorySlice]
    have hS (j) : memorySlice A r (j+1) = memorySlice (A.erase v) F.idx j := by
      ext x
      by_cases hx : x = v
      · subst x; simp [memorySlice,r]
      simp [memorySlice,r,hx]
    have hn : A.card = (A.erase v).card+1 := (card_erase_add_one hv).symm
    refine ⟨⟨r,t,f,?_,?_,?_,ht,?_,?_,?_,?_⟩⟩
    · intro i hi
      rw [hn]
      unfold r
      split
      · exact Nat.zero_lt_succ _
      next h => exact Nat.succ_lt_succ (F.bound i (mem_erase.mpr ⟨h,hi⟩))
    · intro i hi j hj h
      by_cases h₁ : i = v
      · by_cases h₂ : j = v
        · exact h₁.trans h₂.symm
        simp [r,h₁,h₂] at h
      by_cases h₂ : j = v
      · simp [r,h₁,h₂] at h
      exact F.distinct _ (mem_erase.mpr ⟨h₁,hi⟩) _ (mem_erase.mpr ⟨h₂,hj⟩)
        (by simpa [r,h₁,h₂] using h)
    · intro i j h hj
      have hi : i ≠ v := by
        rintro rfl
        exact (notMem_erase _ _) (ha' _ _ h (mem_erase.mpr ⟨h.1.ne.symm,hj⟩))
      by_cases hj' : j = v
      · simp [r,hj',hi]
      simpa [r,hj',hi] using F.parent i j h (mem_erase.mpr ⟨hj',hj⟩)
    · refine monotone_nat_of_le_succ fun j => ?_
      cases j with
      | zero => rw [ht,ht',F.zero,add_zero]; exact hu
      | succ j => rw [ht',ht']; exact add_le_add_right (F.mono (Nat.le_succ _)) _
    · rw [hn,ht']
      have hh := F.total
      rw [sharpDelete_eval] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hg.active hu]
    · intro j hj
      rw [hn] at hj
      cases j with
      | zero => rw [h0,hf]; exact hg
      | succ j => rw [hS,hf']; exact F.score _ (Nat.lt_of_succ_lt_succ hj)
    intro i
    rw [hn,sum_range_succ']
    simp only [ht',ht,hS,h0,hf',hf,F.zero,add_zero,sub_zero,add_sub_add_left_eq_sub]
    rw [F.pay]
    change b i - u * memoryPay A e g i + u * memoryPay A e g i = b i
    ring

end
end Rigidity
