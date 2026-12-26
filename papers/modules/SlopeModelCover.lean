import SlopeModelBound
import CoverTail

/-! A residue choice can be realized by one integer. It suffices to use
the primes with a nonempty row in the simultaneous congruences. -/
namespace Slope
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

variable {P S : Finset ℕ} {W p t : ℕ} {F : Score} {a c x : ℝ} {f : ℕ → ℕ}
open ShiftGap.Envelope (Good count left left_mem)
open Probe (powers)

lemma from_row {s : ℕ} (m : (p,s) ∈ record P S f) :
    s ∈ S ∧ s ≡ f p [MOD p^2] := by
  obtain ⟨q,_,hq⟩ := mem_biUnion.mp m
  simp only [row,observed,mem_filter,mem_product,mem_singleton] at hq
  obtain ⟨⟨rfl,hs⟩,eq⟩ := hq
  exact ⟨hs,eq⟩

lemma active_good (pr : Good P) (S : Finset ℕ) (f : ℕ → ℕ) :
    Good (active P S f) := fun q m => pr q (mem_filter.mp m).1

lemma realized (pr : Good P) (W : ℕ) (ok : legal P f) :
    ∃ n, count (active P (powers W) f) n W ≤
      (clear P (powers W) (record P (powers W) f)).card := by
  let U := active P (powers W) f
  have good : Good U := active_good pr _ _
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset f (fun q => q^2)
    U (fun q hq => pow_ne_zero 2 (good _ hq).1.ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (good p hp).1 (good q hq).1).mpr ne).pow 2 2)
  refine ⟨n,?_⟩
  unfold count
  apply card_le_card_of_injOn (fun i => 2^(1+i))
  · intro i hi
    obtain ⟨lt,free⟩ := left_mem.mp hi
    have mem : 2^(1+i) ∈ powers W := mem_image.mpr
      ⟨1+i,mem_Ioc.mpr ⟨by omega,by omega⟩,rfl⟩
    refine mem_filter.mpr ⟨mem,fun p mp hit => ?_⟩
    have eq := (from_row hit).2
    have entered : p ∈ U := mem_filter.mpr ⟨mp,mem_image.mpr
      ⟨2^(1+i),mem,Eq.trans eq (Nat.mod_eq_of_lt (ok _ mp))⟩⟩
    exact free p entered (eq.trans (hn p entered).symm)
  intro i _ j _ e
  exact Nat.add_left_cancel (Nat.pow_right_injective (by decide : 2 ≤ 2) e)

lemma low_one (P S : Finset ℕ) (x : ℝ) (s : Labels) : low P S x s ≤ 1 := by
  unfold low
  split <;> norm_num

lemma powers_size (W : ℕ) : (powers W).card ≤ W :=
  card_image_le.trans (by rw [Nat.card_Ioc,Nat.sub_zero])

/-- Use any deterministic lower bound on the number of positions left
plus the number of distinct primes. The real thresholds need no rounding. -/
theorem finite_bound {D : ℝ} (wp : 0 < W)
    (avoid : ∀ s : Finset ℕ, Good s → ∀ n, D ≤ count s n W + (s.card:ℝ))
    (pr : Good P) (x : ℝ) :
    prob P (powers W) x ≤ exp (4 * W - (D-x) * log W) := by
  apply charge (fun p hp => (pr p hp).1.pos) wp (powers_size W) (low_one _ _ _)
  intro f ok lt
  unfold low at lt
  split at lt
  · rename_i few
    obtain ⟨n,le⟩ := realized pr W ok
    have small := (Nat.cast_le.mpr le).trans_lt few
    linarith only [small,avoid _ (active_good pr (powers W) f) n]
  exact (lt_irrefl _ lt).elim

#print axioms finite_bound

end
end Slope
