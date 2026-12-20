import SieveMass
import WindowTree

/-! A fully finite bound for prime inputs. We sieve each leaf of the
adaptive tree rather than dividing an integer density by a prime density. -/
namespace ShiftGap.Window
open Finset Real
noncomputable section
open scoped Classical
set_option exponentiation.threshold 1024

theorem absorb {B X D : ℕ} (hB : 1 < B) (hd : 0 < D)
    (modsize : D ≤ B^370) (size : B^376 ≤ X) :
    (B:ℝ) + X/(D:ℝ) * (744 / log B) + (B:ℝ)^4 ≤ (746*X/log B)/(D:ℝ) := by
  have h1 : 1 < (B:ℝ) := by exact_mod_cast hB
  have h2 := log_pos h1
  have nle : B^5 * D ≤ X := by
    calc
      _ ≤ B^5 * B^370 := Nat.mul_le_mul_left _ modsize
      _ = B^375 := (pow_add ..).symm
      _ ≤ B^376 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ X := size
  have le : (B:ℝ)^4 * log B * D ≤ (X:ℝ) := by
    calc
      _ ≤ (B:ℝ)^4 * B * D := by
        gcongr
        exact log_le_self (by positivity)
      _ ≤ _ := by rw [← pow_succ]; exact_mod_cast nle
  have le' : (B:ℝ) * log B * D ≤ (X:ℝ) := by
    apply le_trans _ le
    have up : (B:ℝ) ≤ (B:ℝ)^4 := by
      simpa using pow_le_pow_right₀ h1.le (by decide : 1 ≤ 4)
    gcongr
  have hD : 0 < (D:ℝ) := by positivity
  field_simp
  linarith

theorem prime_leaves {A : Finset ℕ} {B X : ℕ} (hB : 1 < B)
    (hx : ∀ n ∈ A, n ≤ X) (prime : ∀ n ∈ A, n.Prime)
    (size : B^376 ≤ X) : Leaves B A (746*X/log B) := by
  intro s hs card V sub pat
  have hs' : ∀ p ∈ s, Allowed p := fun _ hp => (in_pool.mp (hs hp)).1
  have lp := log_pos (show 1 < (B:ℝ) by exact_mod_cast hB)
  by_cases ne : V.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have inClass (n : ℕ) (hn : n ∈ V) : n ∈ ShortSieve.prog X (modulus s) a :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨(prime n (sub hn)).pos,hx n (sub hn)⟩,
        sameClass hs' (pat n hn a ha)⟩
    have h := ShortSieve.prime_ap hB s hs' inClass (fun n hn => prime n (sub hn))
    rw [card,show 4*(((185:ℕ):ℝ)+1) = 744 by norm_num] at h
    exact h.trans (absorb hB (mod_pos hs') (bounded_modulus hs card) size)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  positivity

theorem small_inputs {B X : ℕ} (hB : 1 < B) (size : B^376 ≤ X) :
    (2:ℝ)^257 ≤ X/(B:ℝ) := by
  have le : 2^257*B ≤ X := by
    calc
      _ ≤ B^257*B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _)
      _ = B^258 := (pow_succ ..).symm
      _ ≤ B^376 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ X := size
  have b0 : 0 < B := by omega
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast le

theorem prime_count {A : Finset ℕ} {B X : ℕ} (hB : 1 < B)
    (hx : ∀ n ∈ A, n ≤ X) (prime : ∀ n ∈ A, n.Prime)
    (bad : ∀ n ∈ A, Fails n) (size : B^376 ≤ X) :
    (A.card:ℝ) ≤ X*(746 / (10^514 * log (B:ℝ)) + 258/(B:ℝ)) := by
  let V := A.filter (fun n => 2^257 < n)
  let I := A.filter (fun n => ¬ 2^257 < n)
  have sub : V ⊆ A := filter_subset ..
  have sm : I ⊆ Ioc 0 (2^257) := by
    intro n hn
    obtain ⟨a,le⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(prime n a).pos,by omega⟩
  have init : I.card ≤ 2^257 := by simpa using card_le_card sm
  have ip : (I.card:ℝ) ≤ X/(B:ℝ) := le_trans (by exact_mod_cast init) (small_inputs hB size)
  have hx' := fun n (hn : n ∈ V) => hx n (sub hn)
  have prime' := fun n (hn : n ∈ V) => prime n (sub hn)
  have lp := log_pos (show 1 < (B:ℝ) by exact_mod_cast hB)
  have odd (n : ℕ) (hn : n ∈ V) : Odd n := by
    have large := (mem_filter.mp hn).2
    exact (prime' n hn).odd_of_ne_two (by omega)
  have bound := window (b:=1) (by decide) (by omega) (by positivity) (prime_leaves hB hx' prime' size)
    hx' odd (fun n hn => actual_block (mem_filter.mp hn).2 (bad n (sub hn)))
  have c : A.card = V.card + I.card := (card_filter_add_card_filter_not ..).symm
  rw [c,Nat.cast_add]
  exact (add_le_add bound ip).trans_eq (by ring)

end
end ShiftGap.Window
