import ZeroCycle

/-! For primes beyond C, pay for one possible chosen sum per residue modulo the smaller period. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

def big (C x n : ℕ) := x < n ∧ hitAbove C (n-x)

lemma single (cp : 0 < C) (h x : ℕ) :
    (∑ i ∈ range (2^h), flag (big C x (input h i))) ≤
      (2:ℝ)^(h+2) * (1/(C:ℝ)) := by
  let A := (range (2^h)).filter fun i => big C x (input h i)
  have inj : Set.InjOn (input h) A := fun _ u _ v =>
    DyadicEdge.inj (mem_range.mp (mem_filter.mp u).1) (mem_range.mp (mem_filter.mp v).1)
  have ok (n) (m : n ∈ A.image (input h)) : n ≤ 2^(h+2) ∧ x < n ∧ ∃ q > C, q^2 ∣ n-x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨_,lt,p,l,_,dv⟩ := mem_filter.mp hi
    exact ⟨Nat.sub_le ..,lt,p,l,dv⟩
  have c := ShiftGap.largeOne cp ok
  rw [flag_sum,size,← card_image_of_injOn inj]
  push_cast at c
  exact c

lemma account (low : 2 ≤ B) (le : B ≤ C) (f : ℕ → ℕ) (n : ℕ) :
    flag (miss B f n) ≤ flag (alarm B C (select B C f n)) +
      ∑ a ∈ range (modulus B), flag (big C (f a) n) := by
  have pos := sum_nonneg (s:=range (modulus B)) (f:=fun a => flag (big C (f a) n))
    (fun _ _ => nn _)
  by_cases e : miss B f n
  · rw [yes e]
    rw [miss,same] at e
    obtain ⟨lt,p,l,pr,dv⟩ := e
    by_cases pc : p ≤ C
    · rw [yes (swept low le f n lt l pr pc dv)]
      exact le_add_of_nonneg_right pos
    have y : big C (f (n%modulus B)) n := ⟨lt,p,lt_of_not_ge pc,pr,dv⟩
    have a := single_le_sum (f:=fun a => flag (big C (f a) n)) (fun _ _ => nn _)
      (mem_range.mpr (Nat.mod_lt n (modulus_pos B)))
    rw [yes y] at a
    exact a.trans (le_add_of_nonneg_left (nn _))
  rw [no e]
  exact add_nonneg (nn _) pos

theorem selection : ZeroStatement.selection := by
  intro B C h low le f
  change block h (fun n => flag (miss B f n)) ≤ _
  rw [same,same]
  refine le_trans (b:=block h (fun n => flag (alarm B C (select B C f n)) +
    ∑ a ∈ range (modulus B), flag (big C (f a) n)))
    (div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => account low le f _)) (by positivity)) ?_
  rw [block,sum_add_distrib,add_div]
  refine add_le_add (charge_alarm le h f) ?_
  rw [div_le_iff₀ (by positivity),sum_comm]
  refine (sum_le_sum (fun a _ => single (C:=C) (by omega) h (f a))).trans_eq ?_
  rw [sum_scale,size,card_range,pow_add]
  ring

#print axioms selection

end
end NoHit
