import LinkAverage

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

def relates (i L : ℕ) (D E : Record) :=
  ¬shown D 0 ∧ ∀ j ≤ L, shown E (2^(1+(i+j))) → shown D (2^j)

lemma advance (hp : 3 < p) (pr : p.Prime) (hit : relates i L D E) (lt : t < p^2)
    (ne : t ≠ 0) (hi : i < 6) (c : ℕ) (w : ℕ) (le : w < p^2)
    (hw : w = 2^(1+i)*t%(p^2) ∨ w = 0) :
    relates i L (draw (A c L) p t D) (draw (B L) p w E) := by
  unfold A B
  constructor
  · rw [drawn (pad0 ..) lt]
    simp [hit.1,Nat.ModEq,Nat.mod_eq_of_lt lt,Ne.symm ne]
  intro j hj
  rw [drawn (pow_cut (show i+j<L+6 by omega)) le,drawn (inpad c hj) lt]
  rintro (old|⟨_,e⟩)
  · exact .inl (hit.2 j hj old)
  have cp : Nat.Coprime 2 p := coprime_two ⟨pr,by omega⟩
  rcases hw with rfl|rfl
  · rw [← add_assoc,pow_add] at e
    exact .inr ⟨by omega,Nat.ModEq.cancel_left_of_coprime (cp.pow (1+i) 2).symm
      (e.trans (show 2^(1+i)*t%(p^2) ≡ 2^(1+i)*t [MOD p^2] from Nat.mod_mod ..))⟩
  have v := unit_mod (Nat.ModEq.symm e) (cp.pow (1+(i+j)) 2)
  simp at v
  omega

lemma core (hi : i < 6) (turn : u.Coprime 9 → 2^(1+i)*c ≡ u [MOD 9])
    (hit : relates i L D E) (yes : ready u L E) :
    ok c L D := by
  refine ⟨hit.1,fun j hj => ?_⟩
  rcases yes (i+j) (by omega) with h|v
  · exact .inl (hit.2 j hj h)
  have cp : Nat.Coprime 2 9 := by decide
  have w := v.trans (turn (unit_mod v.symm (cp.pow_left _))).symm
  rw [← add_assoc,pow_add] at w
  exact .inr (Nat.ModEq.cancel_left_of_coprime (cp.pow_left _).symm w)

lemma lowpr (pr : Primes P) : Primes (both P) := by
  intro q hq
  simp only [both,mem_union,mem_insert,mem_singleton] at hq
  rcases hq with g|rfl|rfl
  · exact pr q g
  · exact Nat.prime_three
  · exact Nat.prime_two

lemma lift (hc : c.Coprime 36) (hi : i < 6) (turn : u.Coprime 9 → 2^(1+i)*c ≡ u [MOD 9])
    (hit : relates i L D E) (pr : Primes P) (big : high P) (zp : 0 < z) (ceil : ∀ p ∈ P, p ≤ z) :
    K z * ideal 2 (B L) P (after (slice u L) E) ≤
      72 * ideal 2 (A c L) (both P) (after (pay c L) D) := by
  have nn (s) : 0 ≤ pay c L s := by unfold pay;split <;> norm_num
  induction P using induction_on_max generalizing D E z with
  | empty =>
    rw [ideal_zero,after,union_empty,slice]
    split
    next yes =>
      have a := base c L hc D (core hi turn hit yes)
      have l : K z ≤ 2 := by
        unfold K
        have : (1:ℝ) ≤ z := by exact_mod_cast zp
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) this]
      linarith
    next =>
      have a := posIdeal (H:=pad c L) (F:=after (pay c L) D) (lowpr pr) (fun _ => nn _)
      unfold A
      linarith
  | insert p P top ih =>
    have pp := pr p (mem_insert_self ..)
    have hp := big p (mem_insert_self ..)
    have sub := pr.sub (subset_insert ..)
    have bg : high P := fun q h => big q (mem_insert_of_mem h)
    have h' : ∀ q ∈ both P, q < p := by
      intro q h
      simp only [both,mem_union,mem_insert,mem_singleton] at h
      rcases h with a|rfl|rfl
      · exact top _ a
      all_goals omega
    have eq : both (insert p P) = insert p (both P) := by ext; simp only [both,mem_union,mem_insert];tauto
    have v := lowpr pr
    rw [eq] at v
    have cp := (coprime_two (p:=p) ⟨pp,by omega⟩).pow (1+i) 2
    unfold A B
    rw [eq,full pp ((mask_valid 1 (cuts (L+6)) pr).2 _ (mem_insert_self ..)) top,
      full pp ((mask_valid 1 (pad c L) v).2 _ (mem_insert_self ..)) h',
      ← mul_div_assoc,← mul_div_assoc]
    simp_rw [joined]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [Far.mul_sum _ cp (fun t => ideal 2 (mask 1 (cuts (L+6))) P (after (slice u L) (draw (mask 1 (cuts (L+6))) p t E)))]
    apply pool_step hp (ceil _ (mem_insert_self ..))
    · exact fun t => posIdeal sub (fun s => by unfold after slice;split <;> norm_num)
    · exact posIdeal (lowpr sub) (fun s => nn _)
    · intro t lt ne
      exact ih (advance hp pp hit lt ne hi c _ (Nat.mod_lt _ (by positivity)) (.inl rfl))
        sub bg (by omega) (fun q h => by have := top q h;omega)
    · intro t lt ne
      rw [mul_zero,Nat.zero_mod]
      exact ih (advance hp pp hit lt ne hi c 0 (by positivity) (.inr rfl))
        sub bg (by omega) (fun q h => by have := top q h;omega)

end
end PairBound.Law.Link
