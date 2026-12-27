import HorizonJoint

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {L H k n p i j : ℕ}

open Slide.Cost

/-- Choose the smallest odd prime whose square divides the remainder. -/
def firstLabels (L n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < L, Allowed (f i) ∧ Hit (f i) n (1+i) ∧
    ∀ p, Allowed p → Hit p n (1+i) → f i ≤ p

theorem labels_exist (odd : Odd n) (fail : exhausted n) (fit : 2^L < n) :
    ∃ f, firstLabels L n f := by
  obtain ⟨g,hg⟩ := select odd fail fit
  have step (i : ℕ) : ∃ p, i < L → Allowed p ∧ Hit p n (1+i) ∧
      ∀ q, Allowed q → Hit q n (1+i) → p ≤ q := by
    by_cases a : i < L
    · have ex : ∃ q, Allowed q ∧ Hit q n (1+i) := ⟨g i,hg i a⟩
      exact ⟨Nat.find ex,fun _ => ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,
        fun q hp u => Nat.find_min' ex ⟨hp,u⟩⟩⟩
    exact ⟨0, fun t => (a t).elim⟩
  choose f hf using step
  exact ⟨f,hf⟩

variable {d q b : ℕ} {f : ℕ → ℕ}

lemma echo (hp : Allowed p) (cy : 2^d ≡ 1 [MOD p^2]) (eq : i ≡ j [MOD d])
    (hit : Hit p n (1+i)) : Hit p n (1+j) := by
  have a : d ≡ 0 [MOD period p] := (periodic hp).mp (by simpa using cy)
  have same := Nat.ModEq.of_dvd (Nat.modEq_zero_iff_dvd.mp a) eq.symm
  exact ((periodic hp).mpr (same.add_left 1)).trans hit

lemma frequent (hp : Allowed p) (cy : 2^d ≡ 1 [MOD p^2]) (pos : 0 < d)
    (hit : Hit p n (1+i)) : L/d ≤ (window L 1 n p).card := by
  let a := i % d
  have alt : a < d := Nat.mod_lt i pos
  suffices (range (L/d)).card ≤ (window L 1 n p).card by simpa
  apply card_le_card_of_injOn (fun j => a+j*d)
  · intro j hj
    have le := Nat.mul_le_mul_right d (mem_range.mp hj : j+1 ≤ L/d)
    rw [Nat.succ_mul] at le
    have h := Nat.div_mul_le_self L d
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp only;omega),echo hp cy ?_ hit⟩
    simp [Nat.ModEq,a]
  intro j _ k _ eq
  exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)

/-- The first prime used owns all its positions, regardless of overlap. -/
lemma first_owns (lab : firstLabels L n f) (low : ∀ j < L, p ≤ f j)
    (hp : Allowed p) : ((range L).image f).card + (window L 1 n p).card ≤ L+1 := by
  let U := window L 1 n p
  have sub : (range L).image f ⊆ insert p (((range L) \ U).image f) := by
    intro a ha
    obtain ⟨j,m,rfl⟩ := mem_image.mp ha
    by_cases z : j ∈ U
    · have lt := mem_range.mp m
      exact mem_insert.mpr (.inl ((lab j lt).2.2 p hp (mem_filter.mp z).2 |>.antisymm (low j lt)))
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨m,z⟩))
  have c := (card_le_card sub).trans (card_insert_le ..)
  have e : (((range L) \ U).image f).card ≤ ((range L) \ U).card := card_image_le
  have z := card_sdiff_add_card_eq_card (show U ⊆ range L from filter_subset ..)
  rw [card_range] at z
  change _ + U.card ≤ _
  omega

theorem first_saves (lab : firstLabels L n f) (low : ∀ j < L, p ≤ f j)
    (hp : Allowed p) (cy : 2^d ≡ 1 [MOD p^2]) (pos : 0 < d)
    (hit : Hit p n (1+i)) : ((range L).image f).card + L/d ≤ L+1 :=
  (Nat.add_le_add_left (frequent hp cy pos hit) _).trans (first_owns lab low hp)

lemma nine (off : ¬3 ∣ n) : ∃ i < 6, Hit 3 n (1+i) := by
  have rem : n%9=1 ∨ n%9=2 ∨ n%9=4 ∨ n%9=5 ∨ n%9=7 ∨ n%9=8 := by omega
  rcases rem with h|h|h|h|h|h
  · exact ⟨5,by decide, (by decide : 2^(1+5)%3^2=1).trans h.symm⟩
  · exact ⟨0,by decide, (by decide : 2^(1+0)%3^2=2).trans h.symm⟩
  · exact ⟨1,by decide, (by decide : 2^(1+1)%3^2=4).trans h.symm⟩
  · exact ⟨4,by decide, (by decide : 2^(1+4)%3^2=5).trans h.symm⟩
  · exact ⟨3,by decide, (by decide : 2^(1+3)%3^2=7).trans h.symm⟩
  · exact ⟨2,by decide, (by decide : 2^(1+2)%3^2=8).trans h.symm⟩

theorem thirdOn (lab : firstLabels L n f) (off : ¬3 ∣ n) :
    ((range L).image f).card + L/6 ≤ L+1 := by
  obtain ⟨i,_,a⟩ := nine off
  exact first_saves lab (fun j h => (lab j h).1.2) (by unfold Allowed; decide) (by decide) (by decide) a

lemma thirdOff (lab : firstLabels L n f) (on3 : 3 ∣ n) :
    3 ∉ (range L).image f := by
  intro h
  obtain ⟨i,mi,e⟩ := mem_image.mp h
  have u := (lab i (mem_range.mp mi)).2.1
  rw [e] at u
  have dv : 3 ∣ 2^(1+i) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.of_dvd (by decide : 3 ∣ 3^2) u).trans (Nat.modEq_zero_iff_dvd.mpr on3))
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)

#print axioms labels_exist
#print axioms first_saves
#print axioms thirdOn
end
end FuturePair.Size
