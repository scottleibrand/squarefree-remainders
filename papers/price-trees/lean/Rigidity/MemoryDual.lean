import Rigidity.MemoryChange

/-! The time-changed schedule gives an explicit lower bound for the
original log-Bernoulli equal-sum threshold via the CP8 tree theorem. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {e : ℝ}

theorem MemorySchedule.order (F : MemorySchedule L univ p e 1) :
    ∃ τ : Equiv.Perm (Slot k), lowerOrder L τ ∧
      ∀ j < (univ : SplitSet k).card,
        memorySlice univ F.idx j = lowerPrefix τ (k-1-j) := by
  have hn : (univ : SplitSet k).card = k-1 := by simp
  let r (i : Slot k) : Slot k := ⟨F.idx i,by simpa using F.bound i (mem_univ _)⟩
  have hi : Function.Injective r :=
    fun i j h => F.distinct i (mem_univ _) j (mem_univ _) (congrArg Fin.val h)
  let τ := Equiv.ofBijective (fun i => (r i).rev)
    (Finite.injective_iff_bijective.mp (Fin.rev_injective.comp hi))
  refine ⟨τ,fun i j h => Fin.rev_lt_rev.mpr (F.parent _ _ h (mem_univ _)),?_⟩
  intro j hj
  ext i
  rw [memorySlice,mem_filter,lowerPrefix_mem]
  simp only [mem_univ,true_and]
  change j ≤ (r i).val ↔ ((r i).rev).val < k-1-j
  rw [Fin.val_rev]
  omega

theorem MemorySchedule.value (F : MemorySchedule L univ p e 1)
    (hk : 2 ≤ k) (hc : canonicalRows L) (he : 0 < e) (he' : e ≤ 1/1000000) :
    ∃ τ : Equiv.Perm (Slot k), lowerOrder L τ ∧
      1 ≤ treeValue (permuteRows L τ.symm) * memoryClock e (20 * ∑ i, p i) := by
  obtain ⟨τ,ho,hτ⟩ := F.order
  refine ⟨τ,ho,?_⟩
  let M := permuteRows L τ.symm
  obtain ⟨q,hq,hb,_⟩ := treeValue_attained M hk
  let m := (univ : SplitSet k).card
  let t (j : ℕ) := memoryClock e (F.t j)
  let r := q ∘ τ
  have h0 (j) : 0 ≤ F.t j := F.zero ▸ F.mono (Nat.zero_le j)
  have hm : Monotone t := fun i _ h => memory_clock_mono he (h0 i) (F.mono h)
  have hs : ∑ i, r i = 1 := (Equiv.sum_comp τ q).trans hq.1.2
  have hz : t 0 = 0 := by simp [t,memoryClock,F.zero,memory_power_zero he]
  have ht : F.t m ≤ 20 * ∑ i, p i := by simpa [priceEval,m] using F.total
  have h : ∑ i, r i ≤ ∑ j ∈ range m, (t (j+1)-t j)*priceEval r (F.f j) := by
    simp only [priceEval,mul_sum]
    rw [sum_comm (s:=range m) (t:=univ)]
    refine sum_le_sum fun i _ => ?_
    rw [show (∑ j ∈ range m, (t (j+1)-t j)*(r i*F.f j i)) =
      r i*∑ j ∈ range m, (t (j+1)-t j)*F.f j i from by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    exact le_mul_of_one_le_right (hq.1.1 (τ i)) (F.changed he he' (mem_univ _))
  rw [hs] at h
  refine h.trans (le_trans (sum_le_sum (g:=fun j => (t (j+1)-t j)*treeValue M) ?_) ?_)
  · intro j hj
    have h' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hm (Nat.le_succ _)))
    apply ((F.score j h').upper _).trans
    let u : Fin k := ⟨k-1-j,by omega⟩
    rw [hτ _ h']
    exact (ho.net hc u q).trans_le (hb _)
  rw [←sum_mul,sum_range_sub,hz,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (memory_clock_mono he (h0 m) ht) (treeValue_nonneg _ hk)

theorem memory_beta (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (he : 0 < e) (he' : e ≤ 1/1000000) (hs : memorySuper L p e) :
    1/(1+memoryClock e (20*∑ i, p i)) ≤ beta k := by
  obtain ⟨F⟩ := memory_schedule hk hc hp he' hs (A:=univ) (b:=1)
    (fun _ _ _ _ => mem_univ _) (fun _ => zero_le_one) (by simp)
  obtain ⟨τ,ho,h⟩ := F.value hk hc he he'
  let M := permuteRows L τ.symm
  have h' := (optimal_tree hk (pressureUpper_proof hk) (pressure_recovery hk)).2
    (show treeEndpoint M ∈ treeEndpoint '' {T | canonicalRows T}
      from ⟨M,ho.relabel hc,rfl⟩)
  have ht := treeValue_nonneg M hk
  have hn : 0 ≤ 20 * ∑ i, p i :=
    mul_nonneg (by norm_num) (sum_nonneg (fun i _ => (hp.1 i).le))
  have hm : 0 ≤ memoryClock e (20 * ∑ i, p i) :=
    add_nonneg hn (mul_nonneg (by norm_num) (memory_power_nonneg hn e))
  refine le_trans ?_ h'
  rw [treeEndpoint,div_le_div_iff₀ (by positivity) (by positivity)]
  change 1 ≤ treeValue M * memoryClock e (20 * ∑ i, p i) at h
  linarith

theorem MemoryChecks.beta_bound (h : MemoryChecks L p τ n)
    (hk : 2 ≤ k) (hc : canonicalRows L) (hn : 16 ≤ n) :
    1/(1+memoryClock (memoryE n) (20*∑ i, p i)) ≤ beta k :=
  memory_beta hk hc h.cone.lower (memoryE_pos n) (memory_small hn) (h.super hk hc hn)

end
end Rigidity
