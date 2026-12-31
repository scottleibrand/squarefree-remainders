import StefBins
namespace StefPrime
open Real Finset StefCount
open scoped Classical
noncomputable section

def L (U : Finset ℕ) := ∑ p ∈ U, log p
def spaced (A : ℝ) (S : Finset ℕ) := Separated A S (fun i => log (i:ℝ))
lemma remSum {p : ℕ} {U S : Finset ℕ} (h : U ⊆ insert p S) :
    U.erase p ⊆ S ∧ L U = L (U.erase p) + if p ∈ U then log p else 0 := by
  constructor
  · intro i hi
    exact (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  unfold L
  split
  next hp => exact (sum_erase_add _ _ hp).symm
  next hp => rw [erase_eq_of_notMem hp,add_zero]

/-- Compress all ordered subset differences. Equal common coordinates have
zero coefficient. Keeping them as two choices would lose the base three. -/
theorem cover (S : Finset ℕ) : ∃ Z : Finset ℝ, Z.card ≤ 3^S.card ∧
    ∀ U ⊆ S, ∀ V ⊆ S, L U - L V ∈ Z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0},by simp,?_⟩
    intro U hu V hv
    simp [subset_empty.mp hu,subset_empty.mp hv]
  | @insert p S hp ih =>
    obtain ⟨Z,hz,old⟩ := ih
    refine ⟨Z ∪ Z.image (· + log p) ∪ Z.image (· - log p),?_,?_⟩
    · rw [card_insert_of_notMem hp,pow_succ]
      apply (card_union_le _ _).trans
      have f := card_union_le Z (Z.image (· + log p))
      have a := card_image_le (s:=Z) (f:=fun z => z+log p)
      have b := card_image_le (s:=Z) (f:=fun z => z-log p)
      omega
    intro U hu V hv
    obtain ⟨su,eu⟩ := remSum hu
    obtain ⟨sv,ev⟩ := remSum hv
    have j := old _ su _ sv
    rw [eu,ev]
    split <;> split
    · exact mem_union_left _ (mem_union_left _ (by simpa using j))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,j,by ring⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨_,j,by ring⟩)
    · exact mem_union_left _ (mem_union_left _ (by simpa using j))

lemma extend {S : Finset ℕ} {p : ℕ} {A : ℝ} (ha : 1 < A) (old : spaced A S)
    (far : ∀ U ⊆ S, ∀ V ⊆ S, log A ≤ |log p-(L U-L V)|) :
    p ∉ S ∧ spaced A (insert p S) := by
  constructor
  · intro h
    have e := far {p} (singleton_subset_iff.mpr h) ∅ (empty_subset _)
    simp [L] at e
    exact (not_le_of_gt (log_pos ha)) e
  intro U hu V hv ne
  change log A ≤ |L U-L V|
  obtain ⟨su,eu⟩ := remSum hu
  obtain ⟨sv,ev⟩ := remSum hv
  have same (e : p ∈ U ↔ p ∈ V) : log A ≤ |L (U.erase p) - L (V.erase p)| := by
    apply old _ su _ sv
    intro eq
    apply ne
    ext i
    by_cases h : i = p
    · subst i; exact e
    simpa [h] using (show i ∈ U.erase p ↔ i ∈ V.erase p by rw [eq])
  rw [eu,ev]
  split <;> split
  · simpa using same (by tauto)
  · convert far _ sv _ su using 2
    ring
  · rw [abs_sub_comm]
    convert far _ su _ sv using 2
    ring
  · simpa using same (by tauto)

def choices (A t : ℝ) (S : Finset ℕ) :=
  (bin t).filter fun p => p ∉ S ∧ spaced A (insert p S)

def fee (A : ℝ) := 2*D + width A
lemma feePos {A : ℝ} (ha : 1 < A) : 0 < fee A := by
  unfold fee; linarith [Dpos,widthPos ha]

lemma unionRec (Z : Finset ℝ) (B : ℝ → Finset ℕ) :
    reciprocal (Z.biUnion B) ≤ ∑ z ∈ Z, reciprocal (B z) := by
  induction Z using Finset.induction_on with
  | empty => simp [reciprocal]
  | @insert z Z hz ih =>
    rw [biUnion_insert, sum_insert hz]
    apply le_trans _ (add_le_add le_rfl ih)
    unfold reciprocal
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)

theorem available {A : ℝ} (ha : 1 < A) (t : ℝ) (S : Finset ℕ) (old : spaced A S) :
    1 - fee A * 3^S.card / exp t ≤ reciprocal (choices A t S) := by
  obtain ⟨Z,hz,cov⟩ := cover S
  let B := fun z : ℝ => (bin t).filter fun (p : ℕ) => |log p-z| < log A
  have sub : bin t ⊆ choices A t S ∪ Z.biUnion B := by
    intro p hp
    by_cases h : p ∈ Z.biUnion B
    · exact mem_union_right _ h
    apply mem_union_left
    refine mem_filter.mpr ⟨hp,extend ha old ?_⟩
    intro U hu V hv
    exact le_of_not_gt fun e => h (mem_biUnion.mpr ⟨_,cov U hu V hv,mem_filter.mpr ⟨hp,e⟩⟩)
  have b : reciprocal (bin t) ≤ reciprocal (choices A t S)+reciprocal (Z.biUnion B) := by
    unfold reciprocal
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)
  have r : reciprocal (Z.biUnion B) ≤ (3:ℝ)^S.card * (width A / exp t) := by
    calc
      _ ≤ ∑ z ∈ Z, reciprocal (B z) := unionRec Z B
      _ ≤ ∑ _z ∈ Z, width A / exp t := sum_le_sum fun z _ =>
        window (z:=z) ha _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (div_pos (widthPos ha) (exp_pos _)).le
  have m : 2*D / exp t ≤ 2*D * 3^S.card / exp t :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith [Dpos])
      (one_le_pow₀ (by norm_num))) (exp_pos _).le
  unfold fee
  rw [add_mul,add_div,mul_comm (width A),mul_div_assoc ((3:ℝ)^S.card)]
  linarith only [m,r,b,binMass t]
end
end StefPrime
#print axioms StefPrime.available
