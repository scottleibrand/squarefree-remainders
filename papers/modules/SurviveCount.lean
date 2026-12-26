import SurvivePick
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff

/-! Count the good residues obtained on lifting from N to pN. -/
namespace ResidueFloor
open Finset
open scoped Classical
noncomputable section

def free (N : ℕ) (m a : ℕ → ℕ) (S : Finset ℕ) := (range N).filter (safe m a S)
def changing (N : ℕ) (m : ℕ → ℕ) (S : Finset ℕ) := S.filter (fun i => ¬m i ∣ N)

variable {m a : ℕ → ℕ} {S T : Finset ℕ} {p N t x : ℕ}

lemma across (hx : x ∈ free N (lower N m) a (S \ T)) :
    (slots p N m a T x).card ≤
      ((free (N*p) m a S).filter (fun y => y%N = x)).card := by
  obtain ⟨rng,surv⟩ := mem_filter.mp hx
  have l := mem_range.mp rng
  apply card_le_card_of_injOn (fun j => x+N*j)
  · intro j hj
    obtain ⟨small,good⟩ := mem_filter.mp hj
    have bound : x+N*j < N*p := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left N (mem_range.mp small : j+1 ≤ p))
      rw [Nat.mul_succ]
      omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr bound,?_⟩,?_⟩
    · intro i hi
      by_cases mem : i ∈ T
      · exact good i mem
      intro hit
      have base : x+N*j ≡ x [MOD N] := Nat.add_mul_mod_self_left ..
      exact surv i (mem_sdiff.mpr ⟨hi,mem⟩) ((base.symm.of_dvd (Nat.gcd_dvd_left ..)).trans
        (hit.of_dvd (Nat.gcd_dvd_right ..)))
    · exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt l)
  intro i _ j _ eq
  exact Nat.mul_left_cancel (by omega : 0 < N) (Nat.add_left_cancel eq)

lemma project (avoid : safe m a S t) (kept : active N t m a (changing N m S) ⊆ T) :
    safe (lower N m) a (S \ T) t := by
  intro i hi hit
  obtain ⟨mem,out⟩ := mem_sdiff.mp hi
  by_cases h : m i ∣ N
  · rw [lower,Nat.gcd_eq_right h] at hit
    exact avoid i mem hit
  exact out (kept (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,h⟩,hit⟩))

lemma lift_card (np : 0 < N)
    (all : ∀ x < N, p-debit p (changing N m S) ≤ (slots p N m a T x).card) :
    (free N (lower N m) a (S \ T)).card * (p-debit p (changing N m S)) ≤
    (free (N*p) m a S).card := by
  let A := free N (lower N m) a (S \ T)
  let g := fun x => ((free (N*p) m a S).filter (fun y => y%N = x)).card
  have maps : Set.MapsTo (fun y => y%N) ↑(free (N*p) m a S) ↑(range N) :=
    fun y _ => mem_range.mpr (Nat.mod_lt y np)
  rw [card_eq_sum_card_fiberwise maps]
  apply le_trans _ (sum_le_sum_of_subset (f:=g) (show A ⊆ range N from filter_subset ..))
  have id : A.card*(p-debit p (changing N m S)) =
      ∑ _ ∈ A, (p-debit p (changing N m S)) := by rw [sum_const]; rfl
  rw [id]
  exact sum_le_sum (fun x hx => (all x (mem_range.mp (mem_filter.mp hx).1)).trans (across hx))

end
end ResidueFloor
