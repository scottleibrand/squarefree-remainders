import FormDivide
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Elementary modular grouping. A primitive zero modulo an arbitrary
modulus can serve as the pivot. Recurse after grouping by a divisor. -/
namespace Binary
open Finset

variable {N : ℕ} {a b : ℤ}

lemma drop_gcd (nz : N ≠ 0) (dv : (N:ℤ) ∣ a*b) :
    (↑(N/N.gcd a.natAbs):ℤ) ∣ b := by
  have pos := Nat.gcd_pos_of_pos_left a.natAbs (Nat.pos_of_ne_zero nz)
  have g := Nat.gcd_dvd_left N a.natAbs
  have h := Nat.gcd_dvd_right N a.natAbs
  have d := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul,Int.natAbs_natCast] at d
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rwa [Nat.mul_div_cancel' g,← mul_assoc,Nat.mul_div_cancel' h]

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn} {n B : ℕ}

theorem arithmetic (hf : Hom n F) (nz : N ≠ 0)
    (pr : ∀ i ∈ S, IsCoprime (p i).1 (p i).2)
    (hit : ∀ i ∈ S, (N:ℤ) ∣ F (p i))
    (cap : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (N:ℤ) ∣ F (p i-p j)) → T.card ≤ B) :
    S.card ≤ B*N.divisors.card^n := by
  induction n generalizing S F N with
  | zero =>
    rw [pow_zero,mul_one]
    exact cap S (Subset.refl S) (fun i hi _ _ => by rw [const_eq hf _ (p i)];exact hit i hi)
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨L,G,hg,e⟩ := primitive_divide hf (pr i hi)
    let d (j : ι) := N.gcd (wedge (p i) (p j)).natAbs
    have maps (j) (_ : j ∈ S) : d j ∈ N.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,nz⟩
    rw [pow_succ,← mul_assoc]
    apply card_le_mul_card_image_of_maps_to maps
    intro g h
    have gn := (Nat.mem_divisors.mp h).1
    let T := S.filter (fun j => d j = g)
    have sub : T ⊆ S := filter_subset ..
    have gnz : N/g ≠ 0 := ne_zero_of_dvd_ne_zero nz (Nat.div_dvd_of_dvd gn)
    have dd (j : ι) (hj : j ∈ T) : (g:ℤ) ∣ wedge (p i) (p j) := by
      rw [← (mem_filter.mp hj).2,← Int.dvd_natAbs,Int.natCast_dvd_natCast]
      exact Nat.gcd_dvd_right ..
    have step (j : ι) (hj : j ∈ T) : (↑(N/g):ℤ) ∣ G (p j) := by
      rw [← (mem_filter.mp hj).2]
      apply drop_gcd nz
      rw [eq_sub_of_add_eq' (e (p j)).symm]
      exact dvd_sub (hit j (sub hj)) (dvd_mul_of_dvd_left (hit i hi) _)
    have z := Nat.divisors_subset_of_dvd nz (Nat.div_dvd_of_dvd gn)
    apply le_trans _ (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (card_le_card z) n))
    apply ih hg gnz (fun j hj => pr j (sub hj)) step
    intro U hu hU
    apply cap U (hu.trans sub)
    intro j hj k hk
    rw [e]
    apply dvd_add (dvd_mul_of_dvd_left (hit i hi) _)
    have dv : (g:ℤ) ∣ wedge (p i) (p j-p k) := by
      rw [wedge_sub];exact dvd_sub (dd j (hu hj)) (dd k (hu hk))
    have m := mul_dvd_mul dv (hU j hj k hk)
    rwa [← Nat.cast_mul,Nat.mul_div_cancel' gn] at m

end Binary
