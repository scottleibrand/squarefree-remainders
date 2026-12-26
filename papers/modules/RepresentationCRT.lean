import RepresentationRefined

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Count the permitted residues for a finite, odd square sieve. -/

def within (S : Finset ℕ) (n : ℕ) {M : ℕ} (x : ZMod M) :=
  ∀ p ∈ S, ¬ x.val ≡ n [MOD p^2]

def volume (M : ℕ) [NeZero M] (S : Finset ℕ) (n : ℕ) :=
  ∑ x : ZMod M, flag (within S n x)

def expected (B : ℕ) := ∏ p ∈ primes B, (1-1/(p:ℝ)^2)

lemma within_cast {M : ℕ} (covers : ∀ p ∈ S, p^2 ∣ M) (a n : ℕ) :
    within S n (a : ZMod M) ↔ ∀ p ∈ S, ¬ a ≡ n [MOD p^2] := by
  unfold within
  rw [ZMod.val_natCast]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  rw [Nat.ModEq,Nat.ModEq,Nat.mod_mod_of_dvd _ (covers p h)]

lemma mass_one (a : ℕ) [NeZero a] (n : ℕ) :
    ∑ x : ZMod a, flag (x ≠ n) = (a:ℝ)-1 := by
  have h (x : ZMod a) : flag (x ≠ n) = 1 - flag ((n:ZMod a) = x) := by
    by_cases eq : x = (n:ZMod a)
    · simp [eq,flag]
    simp [flag,eq,Ne.symm eq]
  simp_rw [h]
  rw [sum_sub_distrib,sum_eq_flag (mem_univ (n:ZMod a)),sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,mul_one]

lemma crt_step {M p : ℕ} [NeZero M] [NeZero p] (n : ℕ)
    (covers : ∀ q ∈ S, q^2 ∣ M) (cop : (p^2).Coprime M) :
    volume (p^2*M) (insert p S) n = ((p:ℝ)^2-1)*volume M S n := by
  let e := ZMod.chineseRemainder cop
  let f := fun u : ZMod (p^2) × ZMod M => flag (u.1 ≠ n)*flag (within S n u.2)
  have proj (x : ZMod (p^2*M)) :
      flag (within (insert p S) n x) = f (e x) := by
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod (p^2*M)) = x :=
      ⟨x.val,ZMod.natCast_zmod_val x⟩
    have big : ∀ q ∈ insert p S, q^2 ∣ p^2*M := by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact dvd_mul_right ..
      exact dvd_mul_of_dvd_right (covers q h) _
    rw [within_cast big,map_natCast]
    change _ = flag ((a:ZMod (p^2)) ≠ n) * flag (within S n (a : ZMod M))
    rw [within_cast covers,← flag_and,Finset.forall_mem_insert,ne_eq,ZMod.natCast_eq_natCast_iff]
  unfold volume
  simp_rw [proj]
  rw [show ∑ x, f (e x) = ∑ u, f u from e.toEquiv.sum_comp f,Fintype.sum_prod_type]
  simp only [f,← mul_sum,← sum_mul]
  rw [mass_one,Nat.cast_pow]

end
end Representation
