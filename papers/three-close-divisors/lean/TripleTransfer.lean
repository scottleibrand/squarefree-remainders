import TripleWords
import StefUpperTransfer
namespace TripleCount
open Real Finset DivisorMean
open StefPrime (euler intensity mean normC memps normalizer)
open StefCount (reciprocal)
open scoped Classical
noncomputable section

def admissible (A : ℝ) (N : ℕ) :=
  (ps N).powerset.filter fun S => Free (log A) S (fun p => log (p:ℝ))

lemma support {A : ℝ} (ha : 1 < A) (N : ℕ) :
    reciprocal (exceptions A N) ≤ ∑ S ∈ admissible A N, ∏ p ∈ S, intensity p := by
  have h : ∀ n ∈ exceptions A N, n.primeFactors ∈ admissible A N := by
    intro n hn
    obtain ⟨⟨_,hN⟩,h⟩ := mem.mp hn
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro p hp
      obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp hp
      exact (memps (Nat.cast_nonneg _)).mpr ⟨a,by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero c) b).trans hN⟩
    · exact (squarefree (by linarith : 0 < A) _ (fun p hp => (Nat.mem_primeFactors.mp hp).1)).mp (hereditary h (Nat.prod_primeFactors_dvd n))
  rw [reciprocal,← sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro S hS
  apply le_trans _ (euler N S fun p hp =>
    ((memps (Nat.cast_nonneg N)).mp (mem_powerset.mp (mem_filter.mp hS).1 hp)).1)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr (mem.mp a).1,b⟩
def clean (A : ℝ) (N : ℕ) :=
  exp (-mean N) * ∑ S ∈ admissible A N, ∏ p ∈ S, intensity p

lemma harmonicUpper {A : ℝ} (ha : 1 < A) {N : ℕ} (hn : 2 ≤ N) :
    reciprocal (exceptions A N) ≤ exp normC * log N * clean A N := by
  have nn : 0 ≤ clean A N := by
    apply mul_nonneg (exp_pos _).le
    refine sum_nonneg fun S hS => prod_nonneg fun p hp => ?_
    have pp := ((memps (Nat.cast_nonneg N)).mp (mem_powerset.mp (mem_filter.mp hS).1 hp)).1
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast pp.pos))
  apply le_trans _ (mul_le_mul_of_nonneg_right (normalizer hn) nn)
  rw [clean,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  exact support ha N


/-- Direct upper bound with no polynomial loss in log log N. -/
theorem upper {A : ℝ} (ha : 1 < A) {N : ℕ} (hn : 2 ≤ N) :
    ((exceptions A N).card : ℝ) ≤ (log 4 + 5) * exp normC * N * clean A N := by
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N))
  refine (transfer N A).trans ?_
  have h4 := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  exact (mul_le_mul_of_nonneg_left (harmonicUpper ha hn)
    (show 0 ≤ (log 4 + 5) * N by positivity)).trans_eq (by ring)

def weight (S : Finset ℕ) := ∏ p ∈ S, (1:ℝ)/p

/-- Distinct supports are counted once, even when obtained from many
different ordered arrival histories. -/
theorem realize {A : ℝ} (ha : 1 < A) {N : ℕ} (hn : 2 ≤ N)
    (F : Finset (Finset ℕ))
    (pr : ∀ S ∈ F, ∀ p ∈ S, Nat.Prime p)
    (ok : ∀ S ∈ F, Free (log A) S fun p => log p)
    (big : ∀ S ∈ F, 128 ≤ (N:ℝ)/↑(∏ p ∈ S, p : ℕ))
    (small : ∀ S ∈ F, A*↑(∏ p ∈ S, p : ℕ) * log N ≤ (N:ℝ)/↑(∏ p ∈ S, p : ℕ)/4) :
    (N:ℝ)/(4 * log N) * (∑ S ∈ F, weight S) ≤ (exceptions A N).card := by
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have inj : Set.InjOn f F := fun S hs T ht he =>
    StefCount.uniqueProducts S T (pr S hs) (pr T ht) he
  have base : ∀ m ∈ F.image f, 0 < m ∧ Sparse A m := by
    intro m hm
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hm
    exact ⟨prod_pos fun p hp => (pr S hs p hp).pos,
      (squarefree (by linarith) S (pr S hs)).mpr (ok S hs)⟩
  have r := produce (N:=N) ha (F.image f) base
    (by intro m hm; obtain ⟨S,hs,rfl⟩ := mem_image.mp hm; exact big S hs)
    (by intro m hm; obtain ⟨S,hs,rfl⟩ := mem_image.mp hm; exact small S hs)
  rw [sum_image inj] at r
  have hp := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  apply le_of_mul_le_mul_right _ hp
  refine le_trans (le_of_eq ?_) r
  simp only [weight, f, Nat.cast_prod, prod_div_distrib, prod_const_one]
  field_simp
end
end TripleCount
#print axioms TripleCount.upper
#print axioms TripleCount.realize
