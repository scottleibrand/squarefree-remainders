import LawUniform
import TwinLimit

/-! The event of an empty record. Its probability is an Euler product.
No admissibility assumption is necessary for an absolute error. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
open scoped Topology

def blank : Test := fun s => if s = ∅ then 1 else 0
def localFactor (f : Masks) (p : ℕ) := 1 - (f p).card/(p:ℝ)^2
def main (H : Finset ℕ) := ⨅ T : ℕ, ∏ p ∈ primes T, localFactor (mask 1 H) p
def countAll (H : Finset ℕ) (b N : ℕ) :=
  ((range N).filter fun i => ∀ a ∈ H, Squarefree (b+i-a)).card

lemma blank_ok : Bounded blank 1 := by
  intro s
  unfold blank
  split <;> norm_num

lemma ideal_empty (v : Valid 2 f P) :
    ideal 2 f P blank = ∏ p ∈ P, localFactor f p := by
  induction P using induction_on_max with
  | empty => simp [ideal_zero,blank]
  | insert p P top ih =>
    have u := v.sub (subset_insert p P)
    have z (t) : ideal 2 f P (put p t blank) = 0 := by
      apply abs_nonpos_iff.mp
      exact ideal_le u (by intro s;simp [put,blank])
    rw [ideal_step _ _ _ top,prod_insert (show p ∉ P from fun h => (top _ h).false),ih u]
    simp [z,localFactor]

lemma factor_range (H : Finset ℕ) (pp : p.Prime) :
    0 ≤ localFactor (mask 1 H) p ∧ localFactor (mask 1 H) p ≤ 1 := by
  have h := (mask_valid 1 H (primes_ok p)).2 p (covers le_rfl p pp le_rfl)
  have w : ((mask 1 H p).card:ℝ) ≤ (p:ℝ)^2 := by
    exact_mod_cast (card_le_card h).trans_eq (card_range _)
  have pos := pp.pos
  unfold localFactor
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr w),sub_le_self _ (by positivity)⟩

theorem limit (H : Finset ℕ) :
    Tendsto (fun T => ideal 2 (mask 1 H) (primes T) blank) atTop (𝓝 (main H)) := by
  simp_rw [fun T => ideal_empty (mask_valid 1 H (primes_ok T))]
  apply tendsto_atTop_ciInf _ ⟨0,?_⟩
  · intro U V le
    have sub : primes U ⊆ primes V := fun p hp =>
      covers le p (primes_ok U p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
    exact prod_le_prod_of_subset_of_le_one₀ sub (fun p hp => (factor_range H (primes_ok V p hp)).1)
      (fun p hp _ => (factor_range H (primes_ok V p hp)).2)
  rintro _ ⟨T,rfl⟩
  exact prod_nonneg (fun p hp => (factor_range H (primes_ok T p hp)).1)

lemma empty_record (pr : Primes P) (cp : Covers P X)
    (lo : ∀ a ∈ H, a < n) (hi : n ≤ X) :
    emit 2 (mask 1 H) P n = ∅ ↔ ∀ a ∈ H, Squarefree (n-a) := by
  rw [emit,image_eq_empty,eq_empty_iff_forall_notMem]
  constructor
  · intro no a ha
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp dv
    rw [← sq] at dv
    have lt := lo a ha
    have px := (Nat.le_of_dvd (by omega : 0 < n-a)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).trans (by omega : n-a ≤ X)
    exact no p (mem_filter.mpr ⟨cp p pp px,mem_image.mpr ⟨a,ha,
      by rw [one_mul];exact (Nat.modEq_iff_dvd' lt.le).mpr dv⟩⟩)
  intro sf p hp
  obtain ⟨u,h⟩ := mem_filter.mp hp
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  rw [one_mul] at e
  apply Nat.squarefree_iff_prime_squarefree.mp (sf a ha) p (pr p u)
  rw [← sq]
  exact (Nat.modEq_iff_dvd' (lo a ha).le).mp e

lemma blank_count (pr : Primes P) (cp : Covers P X)
    (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ X+1) :
    total 2 (mask 1 H) P b (range N) blank = (countAll H b N:ℝ) := by
  rw [total,countAll,← sum_boole]
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  exact if_congr (empty_record pr cp (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..))
    (by omega : b+i ≤ X)) rfl rfl

end
end PairBound.Law
