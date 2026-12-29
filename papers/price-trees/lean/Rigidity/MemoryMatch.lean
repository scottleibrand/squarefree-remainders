import Rigidity.MemoryZero

/-! The first forgetting estimate, with arbitrary positive prices
outside the subtree. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryMarginal (L : SplitRows k) (p : Prices k) (A : SplitSet k) (w : Slot k) :=
  lowerSurplus L (insert w A) p - lowerSurplus L A p

def memoryReady (L : SplitRows k) (u w : Slot k) (A : SplitSet k) (n : ℕ) :=
  w ∉ A ∧ lowerIdeal L A ∧ lowerIdeal L (insert w A) ∧ n ≤ (A ∩ memoryTree L u).card

theorem memory_match (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : memoryCone L p) (hq : memoryCone L q) (hw : splitAncestor L u w)
    (hA : memoryReady L u w A n) (hB : memoryReady L u w B n)
    (hg : memoryAgree L u w A B) (he : ∀ i ∈ memoryTree L u, p i = q i)
    (ht : ∀ i j, p i < p j → τ i < τ j) (hs : ∀ i j, q i < q j → σ i < σ j)
    (ho : ∀ i ∈ memoryTree L u, ∀ j ∈ memoryTree L u, τ i < τ j → σ i < σ j) :
    |memoryMarginal L p A w - memoryMarginal L q B w| ≤ 17/10 * memoryE n * p u := by
  obtain ⟨hA,h₁,h₂,hn⟩ := hA
  obtain ⟨hB,h₃,h₄,hn'⟩ := hB
  obtain ⟨a,ha,ea⟩ := memory_trace hk hc hp h₁ ht
  obtain ⟨c,hc',ec⟩ := memory_trace hk hc hp h₂ ht
  obtain ⟨b,hb,eb⟩ := memory_trace hk hc hq h₃ hs
  obtain ⟨d,hd,ed⟩ := memory_trace hk hc hq h₄ hs
  have h₅ := ha.diff hb hc' hd hw hA hB hp hq he ho hg hn hn'
  have h₆ := hb.diff ha hd hc' hw hB hA hq hp (fun i hi => (he i hi).symm)
    (fun i hi j hj h => lt_of_not_ge (fun g => h.not_ge (by
      rcases g.eq_or_lt with e|g
      · exact (congrArg σ (τ.injective e)).le
      exact (ho _ hj _ hi g).le))) hg.symm hn' hn
  have h₇ := he w (memoryTree_mem.mpr (Or.inr hw))
  rw [←he u (mem_insert_self ..)] at h₆
  rw [memoryMarginal,memoryMarginal,ea,eb,ec,ed,sum_insert hA,sum_insert hB,
    exchBase,exchBase,memory_parent he hw,h₇,abs_le]
  constructor <;> linarith only [h₅,h₆]

theorem memoryCone.scale (hp : memoryCone L p) (hD : memoryDown L D) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) : memoryCone L (memoryScale p D t) := by
  constructor
  · intro i
    unfold memoryScale
    split
    · exact hp.1 i
    exact mul_pos ht (hp.1 i)
  intro i j e
  by_cases hi : i ∈ D
  · simpa only [memoryScale,hi,hD i hi _ e,↓reduceIte] using hp.2 i j e
  rw [memoryScale,ite_eq_right hi,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (hp.2 i j e) ht.le).trans
  by_cases hj : j ∈ D
  · rw [memoryScale,ite_eq_left hj]
    exact mul_le_of_le_one_left (hp.1 j).le ht'
  rw [memoryScale,ite_eq_right hj]

theorem MemorySort.eventually (h : MemorySort D τ σ) (hp : ∀ i, 0 < p i)
    (ho : ∀ i j, p i < p j → τ i < τ j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, memoryScale p D t i < memoryScale p D t j → σ i < σ j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t * p j < p i :=
    ((continuous_id.mul (continuous_const (y:=p j))).tendsto' 0 0 (by simp)).eventually_lt_const
      (hp i) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,self_mem_nhdsWithin] with t ht ht'
  intro e
  by_cases hi : i ∈ D
  · by_cases hj : j ∈ D
    · simp only [memoryScale,hi,hj,↓reduceIte] at e
      exact h.inside _ hi _ hj (ho _ _ e)
    simp only [memoryScale,hi,hj,↓reduceIte] at e
    exact (e.not_ge ht.le).elim
  by_cases hj : j ∈ D
  · exact h.first _ hi _ hj
  simp only [memoryScale,hi,hj,↓reduceIte] at e
  exact h.outside _ hi _ hj (ho _ _ (lt_of_mul_lt_mul_left e (show 0 < t from ht').le))

theorem memoryMarginal_continuous (L : SplitRows k) (p : Prices k) (D A : SplitSet k)
    (w : Slot k) : Continuous (fun t => memoryMarginal L (memoryScale p D t) A w) := by
  have h : Continuous (memoryScale p D) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ D
    · simp [memoryScale,hi,continuous_const]
    simp only [memoryScale,hi,↓reduceIte]
    fun_prop
  have he (B : SplitSet k) : Continuous (fun t => lowerSurplus L B (memoryScale p D t)) :=
    ((lowerPress_continuous L B).comp h).sub
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp h)
  exact (he _).sub (he _)

end
end Rigidity
