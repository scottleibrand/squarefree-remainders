import Rigidity.RowData

/-! The split differences give coordinates modulo the constant line.
Their dual bit columns are the right-subtree indicators. The proofs do
not require a particular tree layout or distinct split times. -/
namespace Rigidity
open Finset
noncomputable section

variable {k : ℕ}

/-- Even though connectivity is tested with natural numbers, it detects
equality of arbitrary rational values by testing a single level set. -/
theorem rowSpace_zero (L : SplitRows k) : rowSpace L 0 = diagonalLine k := by
  ext x
  constructor
  · intro hx
    apply Submodule.mem_span_singleton.mpr
    by_cases hu : Nonempty (Fin k)
    · obtain ⟨u⟩ := hu
      let f (v : Fin k) : ℕ := if x v = x u then 1 else 0
      have he (i : Fin (k-1)) : f (L.left i) = f (L.right i) := by
        unfold f
        rw [hx i (Nat.zero_le _)]
      refine ⟨x u,?_⟩
      funext v
      have hv := L.connected f he v u
      simp [f] at hv
      simp [hv]
    · exact ⟨0,funext fun i => (hu ⟨i⟩).elim⟩
  · intro hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact fun _ _ => rfl

theorem rowMap_apply (L : SplitRows k) (x : Fin k → ℚ) (i : Fin (k-1)) :
    rowMap L x i.val = x (L.right i) - x (L.left i) := by
  simp [rowMap,i.isLt]

theorem rowMap_ker (L : SplitRows k) : (rowMap L).ker ≤ diagonalLine k := by
  rw [← rowSpace_zero L]
  intro x hx i _
  have h := congrFun (LinearMap.mem_ker.mp hx) i.val
  rw [rowMap_apply,Pi.zero_apply] at h
  exact (sub_eq_zero.mp h).symm

theorem rowSpace_pad (L : SplitRows k) (n : ℕ) :
    ∀ x ∈ rowSpace L n, ∀ j, n ≤ j → rowMap L x j = 0 := by
  intro x hx j hj
  by_cases h : j < k-1
  · rw [show rowMap L x j = _ from rowMap_apply L x ⟨j,h⟩,hx ⟨j,h⟩ hj,sub_self]
  · simp [rowMap,h]

def rowIndicator (L : SplitRows k) (i : Fin (k-1)) :=
  liftBits (fun u => L.bit u i)

theorem rowMap_indicator (L : SplitRows k) (i j : Fin (k-1)) :
    rowMap L (rowIndicator L i) j.val = if i = j then 1 else 0 := by
  rw [rowMap_apply]
  by_cases e : i = j
  · subst j
    simp [rowIndicator,liftBits,L.first,L.second]
  · simp [rowIndicator,liftBits,L.off j i e,e]

theorem rowIndicator_mem (L : SplitRows k) (i : Fin (k-1)) {n : ℕ} (hi : i.val < n) :
    rowIndicator L i ∈ rowSpace L n := by
  intro j hj
  have he : i ≠ j := by intro e; subst j; omega
  simp [rowIndicator,liftBits,L.off j i he]

theorem rowSpace_full (L : SplitRows k) {n : ℕ} (hn : n ≤ k-1) :
    ∀ i < n, ¬ lacksPivot ((rowSpace L n).map (rowMap L)) i := by
  intro i hi h
  let a : Fin (k-1) := ⟨i,hi.trans_le hn⟩
  refine h ⟨rowMap L (rowIndicator L a),Submodule.mem_map.mpr
    ⟨_,rowIndicator_mem L a hi,rfl⟩,?_,?_⟩
  · change rowMap L (rowIndicator L a) a.val ≠ 0
    simp [rowMap_indicator]
  · intro j hj
    exact rowSpace_pad L (i+1) _ (rowIndicator_mem L a (Nat.lt_succ_self _)) j hj

theorem rowSpace_mono (L : SplitRows k) {n m : ℕ} (h : n < m) (hu : m ≤ k-1) :
    rowSpace L n < rowSpace L m := by
  refine lt_of_le_not_ge (fun _ hx j hj => hx j (h.le.trans hj)) ?_
  intro hle
  let i : Fin (k-1) := ⟨n,h.trans_le hu⟩
  have he := rowSpace_pad L n _ (hle (rowIndicator_mem L i h)) i.val le_rfl
  simp [rowMap_indicator] at he

/-- Subtract all split differences times their indicators. The remainder
is constant, including when there are no splits. -/
theorem rowMap_remainder (L : SplitRows k) (x : Fin k → ℚ) :
    x - (∑ i : Fin (k-1), rowMap L x i.val • rowIndicator L i) ∈ diagonalLine k := by
  rw [← rowSpace_zero L]
  intro j _
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← rowMap_apply, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
  simp [map_smul,Pi.smul_apply,rowMap_indicator]

theorem rowSpace_generated (L : SplitRows k) (n : ℕ) :
    Submodule.span ℚ (Set.range (@liftBits k) ∩ (rowSpace L n : Set (Fin k → ℚ))) =
      rowSpace L n := by
  let U := Submodule.span ℚ (Set.range (@liftBits k) ∩ (rowSpace L n : Set (Fin k → ℚ)))
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  have hd : diagonalLine k ≤ U := by
    apply Submodule.span_le.mpr
    rintro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Submodule.subset_span ⟨⟨fun _ => true,by ext; simp [liftBits]⟩,fun _ _ => rfl⟩
  intro x hx
  have hu : (∑ i : Fin (k-1), rowMap L x i.val • rowIndicator L i) ∈ U := by
    refine U.sum_mem fun i _ => ?_
    by_cases hi : i.val < n
    · exact U.smul_mem _ (Submodule.subset_span ⟨⟨fun u => L.bit u i,rfl⟩,rowIndicator_mem L i hi⟩)
    · rw [rowSpace_pad L n x hx _ (le_of_not_gt hi),zero_smul]
      exact U.zero_mem
  simpa using U.add_mem (hd (rowMap_remainder L x)) hu

end
end Rigidity
