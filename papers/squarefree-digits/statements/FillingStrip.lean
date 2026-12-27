import FillingHeavy

/-! Sparse large squares in short progressions of polynomial height. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Filling
open RadicalSieve
open BinaryLayer.Switch
variable {U : ℝ} {K d q N Z : ℕ} {x y : ℤ}


def Strip (d K : ℕ) :=
  ∀ U : ℝ, 2 ≤ U → ∀ x y : ℤ, ht x y ≤ U^d →
    ∀ l : ℕ, y.natAbs = 2^l → ∀ T : Finset ℕ,
    (∀ n ∈ T, (n:ℝ) ≤ U ∧ marked U (x+y*n)) → T.card ≤ K

theorem strip_bound (rb : RowBound) (dp : 0 < d) : ∃ K, Strip d K := by
  obtain ⟨K,v⟩ := rb (show 0 < (d:ℝ)⁻¹ by positivity)
  refine ⟨K,?_⟩
  intro U up x y h l dy T bad
  by_cases e : T.Nonempty
  · let z := Plane.part (x,y)
    have yz : (x,y) ≠ (0:Plane.V) := by
      have m : y.natAbs ≠ 0 := by rw [dy];positivity
      intro w
      have y0 : y = 0 := congrArg Prod.snd w
      exact m (by rw [y0];rfl)
    have co : z.1.gcd z.2 = 1 := Plane.part_primitive yz
    have lim : ht z.1 z.2 ≤ U^d := (Plane.part_size yz).trans h
    have yes (i : ℕ) (hi : i ∈ T) : marked U (z.1 + z.2*i) := reduction dy _ (bad i hi).2
    let R := ht z.1 z.2/U^2
    have rp : 1 ≤ R := by
      obtain ⟨i,hi⟩ := e
      exact (show (1:ℝ) ≤ rad (z.1 + z.2*i).natAbs from by
        exact_mod_cast (rad_pos (Int.natAbs_ne_zero.mpr (yes i hi).1) :
          1 ≤ rad (z.1 + z.2*i).natAbs)).trans (small_rad up (bad i hi).1 (yes i hi))
    have u : 1 ≤ U := by linarith
    have wp : 1 ≤ U^d := one_le_pow₀ u
    have uw : U ≤ U^d := le_self_pow₀ u dp.ne'
    have extra : U * R * (U^d)^((d:ℝ)⁻¹) ≤ ht z.1 z.2 := by
      rw [Real.pow_rpow_inv_natCast (by linarith : 0 ≤ U) dp.ne']
      unfold R
      have pu : 0 < U := by linarith
      field_simp
      exact le_rfl
    have wz : U^d ≤ (U^d)^2 := le_self_pow₀ wp (by decide)
    refine v T (fun _ => 1) (fun n => (n:ℤ)) z.1 z.2 (U^d) U R wp u rp co
      (lim.trans wz) (uw.trans wz) extra ?_ ?_
    · intro i _ j _ eq
      simp only [one_mul,Int.ofNat_inj] at eq
      exact eq.symm
    intro i hi
    obtain ⟨a,_⟩ := bad i hi
    refine ⟨by simp,?_,?_,?_⟩
    · simpa [ht] using And.intro u a
    · simpa only [mul_one] using (yes i hi).1
    · simpa only [mul_one] using small_rad up a (yes i hi)
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty];exact Nat.zero_le _

#print axioms strip_bound
end Filling

end
end Preset
