import TowellAllStatement
import TowellModel

/-! Adding a prime changes the conditional score only at residues of
the shifts. In particular a residue collision counts just once. -/
namespace TowellComparison
open TowellStatement TowellAllStatement Finset PairBound.Correlation Filter
open scoped Classical Topology
noncomputable section

variable {P H : Finset ℕ} {b N p q h t n X T U : ℕ} {F : Score}

lemma pool_mem : p ∈ pool T ↔ p ≤ T ∧ p.Prime ∧ 2 < p := by
  simp [pool]

lemma pool_ok (T : ℕ) : Primes (pool T) := fun _ hp => (pool_mem.mp hp).2.1

lemma pool_step (T : ℕ) : pool (T+1) =
    if (T+1).Prime ∧ 2 < T+1 then insert (T+1) (pool T) else pool T := by
  unfold pool
  rw [range_add_one,filter_insert]

lemma row_empty (miss : t ∉ H.image (fun h => h % (p^2))) (small : t < p^2) :
    row H p t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨q,h⟩ m
  simp only [row,observed,mem_filter,mem_product,mem_singleton] at m
  obtain ⟨⟨rfl,hh⟩,eq⟩ := m
  exact miss (mem_image.mpr ⟨h,hh,by rw [show h % (q^2) = t % (q^2) from eq,Nat.mod_eq_of_lt small]⟩)

lemma step_error (top : ∀ q ∈ P, q < p) (pp : p.Prime) (pr : Primes P)
    (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) :
    |model (insert p P) H F - model P H F| ≤ 2*H.card/(p:ℝ)^2 := by
  have pos := pp.pos
  let A := H.image fun h => h % (p^2)
  let g := fun t => model P H (fun s => F (s ∪ row H p t))
  have sub : A ⊆ range (p^2) := by
    intro t m
    obtain ⟨h,_,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have sum : ∑ t ∈ range (p^2), (g t - model P H F) =
      ∑ t ∈ A, (g t - model P H F) := by
    symm
    apply sum_subset sub
    intro t ht miss
    simp [g,row_empty miss (mem_range.mp ht)]
  have diff : model (insert p P) H F - model P H F =
      (∑ t ∈ A, (g t - model P H F)) / (p:ℝ)^2 := by
    rw [← sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,model_step top]
    unfold g
    field_simp
  rw [diff,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ ∈ A, (2:ℝ))
  · apply sum_le_sum
    intro t _
    exact (abs_sub ..).trans ((add_le_add
      (model_bound pr H (fun s => ok (s ∪ row H p t))) (model_bound pr H ok)).trans (by norm_num))
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by norm_num)

lemma next_error (H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) (T : ℕ) :
    |prediction H F (T+1) - prediction H F T| ≤ 2*H.card/(↑(T+1:ℕ):ℝ)^2 := by
  unfold prediction
  rw [pool_step]
  split
  · rename_i h
    exact step_error (fun _ m => Nat.lt_succ_of_le (pool_mem.mp m).1) h.1 (pool_ok T) H ok
  rw [sub_self,abs_zero]
  positivity

end
end TowellComparison
