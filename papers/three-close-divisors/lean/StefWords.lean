import StefAttach
namespace StefCount
open Finset Real
def Separated (A : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, U ≠ V → log A ≤ |(∑ i ∈ U, f i) - ∑ i ∈ V, f i|

theorem divisorSubset (S : Finset ℕ) (prime : ∀ p ∈ S, Nat.Prime p)
    (d : ℕ) (hd : d ∣ ∏ p ∈ S, p) :
    ∃ U ⊆ S, d = ∏ p ∈ U, p := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨∅,by simp,?_⟩
    simpa using hd
  | @insert p s hp ih =>
    rw [prod_insert hp] at hd
    have pr := prime p (mem_insert_self _ _)
    have rest : ∀ q ∈ s, Nat.Prime q := fun q hq => prime q (mem_insert_of_mem hq)
    rcases split pr hd with h|⟨a,ha,rfl⟩
    · obtain ⟨U,hU,he⟩ := ih rest d h
      exact ⟨U,hU.trans (subset_insert _ _),he⟩
    · obtain ⟨U,hU,rfl⟩ := ih rest a ha
      exact ⟨insert p U,insert_subset_insert p hU,by rw [prod_insert (show p ∉ U from fun h => hp (hU h))]⟩

theorem uniqueProducts (S T : Finset ℕ) (p : ∀ i ∈ S, Nat.Prime i)
    (q : ∀ i ∈ T, Nat.Prime i) (e : (∏ i ∈ S, i) = ∏ i ∈ T, i) : S = T := by
  have sub (U V : Finset ℕ) (u : ∀ i ∈ U, Nat.Prime i) (v : ∀ i ∈ V, Nat.Prime i)
      (h : (∏ i ∈ U, i) = ∏ i ∈ V, i) : U ⊆ V := by
    intro i hi
    have dvd : i ∣ ∏ j ∈ V, j := h ▸ dvd_prod_of_mem (fun j => j) hi
    obtain ⟨j,hj,hij⟩ := ((u i hi).prime.dvd_finsetProd_iff (fun j => j)).mp dvd
    rw [((Nat.dvd_prime (v j hj)).mp hij).resolve_left (u i hi).ne_one]
    exact hj
  exact Subset.antisymm (sub S T p q e) (sub T S q p e.symm)

theorem logProd (S : Finset ℕ) (p : ∀ i ∈ S, Nat.Prime i) :
    log ((∏ i ∈ S, i : ℕ) : ℝ) = ∑ i ∈ S, log (i:ℝ) := by
  rw [Nat.cast_prod,Real.log_prod]
  exact fun i hi => by exact_mod_cast (p i hi).ne_zero

theorem gap {A : ℝ} {d e : ℕ} (ha : 0 < A) (hd : 0 < d) (he : 0 < e) :
    A*d ≤ e ↔ log A ≤ log (e:ℝ) - log (d:ℝ) := by
  rw [le_sub_iff_add_le,← Real.log_mul ha.ne' (by positivity)]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).symm

theorem productSparse (S : Finset ℕ) (p : ∀ i ∈ S, Nat.Prime i)
    {A : ℝ} (ha : 0 < A) :
    Sparse A (∏ i ∈ S, i) ↔ Separated A S (fun i => log (i:ℝ)) := by
  have pos (U : Finset ℕ) (hu : U ⊆ S) : 0 < ∏ i ∈ U, i :=
    prod_pos (fun i hi => (p i (hu hi)).pos)
  constructor
  · intro h U hu V hv ne
    have pu := fun i hi => p i (hu hi)
    have pv := fun i hi => p i (hv hi)
    rw [← logProd U pu,← logProd V pv]
    have du := prod_dvd_prod_of_subset U S (fun i => i) hu
    have dv := prod_dvd_prod_of_subset V S (fun i => i) hv
    rcases lt_or_gt_of_ne (mt (uniqueProducts U V pu pv) ne) with e|e
    · rw [abs_sub_comm]
      exact ((gap ha (pos U hu) (pos V hv)).mp (h _ _ du dv e)).trans (le_abs_self _)
    exact ((gap ha (pos V hv) (pos U hu)).mp (h _ _ dv du e)).trans (le_abs_self _)
  · intro h d e hd he lt
    obtain ⟨U,hu,rfl⟩ := divisorSubset S p d hd
    obtain ⟨V,hv,rfl⟩ := divisorSubset S p e he
    have ne : V ≠ U := by intro e; subst V; exact lt_irrefl _ lt
    have hg := h V hv U hu ne
    rw [← logProd V (fun i hi => p i (hv hi)),← logProd U (fun i hi => p i (hu hi)),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log
        (by exact_mod_cast pos U hu) (by exact_mod_cast lt.le)))] at hg
    exact (gap ha (pos U hu) (pos V hv)).mpr hg

/-- The total log displacement budget suffices simultaneously for all
pairs. A factor two keeps shared labels without cancelling them first. -/
theorem rounded {S : Finset ℕ} {A : ℝ} {n : ℕ} (h : Sparse A n) (ha : 0 < A)
    (sub : S ⊆ n.primeFactors) (f : ℕ → ℝ) (E : ℝ)
    (err : ∑ i ∈ S, |log (i:ℝ)-f i| ≤ E) :
    ∀ U ⊆ S, ∀ V ⊆ S, U ≠ V → log A - 2*E ≤ |(∑ i ∈ U, f i) - ∑ i ∈ V, f i| := by
  have hp := hereditary h ((prod_dvd_prod_of_subset S _ (fun i => i) sub).trans
    (Nat.prod_primeFactors_dvd n))
  have hs := (productSparse S (fun i hi => (Nat.mem_primeFactors.mp (sub hi)).1) ha).mp hp
  have bound (U : Finset ℕ) (hu : U ⊆ S) :
      |(∑ i ∈ U, log (i:ℝ)) - ∑ i ∈ U, f i| ≤ E := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hu
      (fun _ _ _ => abs_nonneg _)).trans err)
  intro U hu V hv ne
  have l := hs U hu V hv ne
  have u := abs_le.mp (bound U hu)
  have v := abs_le.mp (bound V hv)
  rcases le_abs.mp l with h'|h'
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))
end StefCount
#print axioms StefCount.divisorSubset
#print axioms StefCount.uniqueProducts
#print axioms StefCount.productSparse
#print axioms StefCount.rounded
