import DyadicOrder

/-! Split a complete period into nine congruence classes and all their lifts. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

def rest (B : ℕ) := ∏ p ∈ primes B \ primes 3, p^2

lemma rest_prime (p : ℕ) (hp : p ∈ primes B \ primes 3) : p.Prime :=
  (prime_mem.mp (mem_sdiff.mp hp).1).1.1

lemma rest_pos (B : ℕ) : 0 < rest B := prod_pos (fun p h => pow_pos (rest_prime p h).pos _)
instance instRest (B : ℕ) : NeZero (rest B) := ⟨(rest_pos B).ne'⟩

def lift (B a : ℕ) (x : ZMod (rest B)) :=
  (Nat.chineseRemainder (diff_coprime 3 B) a x.val).val

lemma left (B a : ℕ) (x : ZMod (rest B)) : lift B a x ≡ a [MOD modulus 3] :=
  Nat.ModEq.of_dvd (dvd_mul_left ..)
    (Nat.chineseRemainder (diff_coprime 3 B) a x.val).property.1

lemma right (B a : ℕ) (x : ZMod (rest B)) : lift B a x ≡ x.val [MOD rest B] :=
  (Nat.chineseRemainder (diff_coprime 3 B) a x.val).property.2

lemma modulus_eq (ge : 3 ≤ B) : modulus B = 9 * rest B := by
  have sub : primes 3 ⊆ primes B := fun _ m =>
    prime_mem.mpr ⟨(prime_mem.mp m).1,(prime_mem.mp m).2.trans ge⟩
  rw [← mod_nine,mul_comm]
  exact (prod_sdiff sub).symm

lemma avg_lift (ge : 3 ≤ B) (g : ℕ → ℝ)
    (per : ∀ i j, i ≡ j [MOD modulus B] → g i = g j) :
    avg (product B) g = avg 9 (fun a =>
      (∑ x : ZMod (rest B), g (lift B a x)) / (rest B:ℝ)) := by
  let S := range 9 ×ˢ (univ : Finset (ZMod (rest B)))
  let u := fun z : ℕ × ZMod (rest B) => lift B z.1 z.2 % modulus B
  have map : Set.MapsTo u S (range (modulus B)) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ (modulus_pos _))
  have one : Set.InjOn u S := by
    intro z hz w hw eq
    have p : lift B z.1 z.2 ≡ lift B w.1 w.2 [MOD modulus B] := eq
    have d : 9 ∣ modulus B := by rw [modulus_eq ge];exact dvd_mul_right ..
    have e : rest B ∣ modulus B := by rw [modulus_eq ge];exact dvd_mul_left ..
    have o := ((left B z.1 z.2).symm.trans
      (Nat.ModEq.of_dvd (mod_nine.symm ▸ d) p)).trans (left B w.1 w.2)
    rw [mod_nine] at o
    have lz : z.1 ∈ range 9 := (mem_product.mp (show z ∈ S from hz)).1
    have lw : w.1 ∈ range 9 := (mem_product.mp (show w ∈ S from hw)).1
    have b := ((right B z.1 z.2).symm.trans (Nat.ModEq.of_dvd e p)).trans (right B w.1 w.2)
    exact Prod.ext (o.eq_of_lt_of_lt (mem_range.mp lz) (mem_range.mp lw))
      (ZMod.val_injective _ (b.eq_of_lt_of_lt z.2.val_lt w.2.val_lt))
  have c : #(range (modulus B)) ≤ S.card := by
    rw [card_range,modulus_eq ge]
    simp [S,ZMod.card]
  have e : ∑ z ∈ S, g (lift B z.1 z.2) = ∑ i ∈ range (modulus B), g i :=
    sum_nbij u (fun _ m => map m) one (surjOn_of_injOn_of_card_le _ map one c)
      (fun _ _ => per _ _ (Nat.mod_modEq _ _).symm)
  unfold S at e
  rw [avg,avg,Terminal.product_eq,← e,sum_product,← sum_div,div_div,
    modulus_eq ge]
  push_cast
  ring

#print axioms avg_lift

end
end DyadicEdge
