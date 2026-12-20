import PriceGrowth

/-! A small certificate supplies a reduced arithmetic progression of exceptions from its first term. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open PairBound Law.Far


lemma active (L : ℕ) :
    ∃ s, Envelope.Good s ∧ P s = least L ∧ ∃ b, (∀ i < L, Blocks s b (1+i)) ∧
      b.Coprime (modulus s) := by
  obtain ⟨s,⟨pr,b,v⟩,e⟩ := spec L
  let t := s.filter fun p => ∃ i < L, Hit p b (1+i)
  have sub : t ⊆ s := filter_subset ..
  have ts : Envelope.Good t := fun p hp => pr p (sub hp)
  have ok : ∀ i < L, Blocks t b (1+i) := by
    intro i hi
    obtain ⟨p,hp,h⟩ := v i hi
    exact ⟨p,mem_filter.mpr ⟨hp,i,hi,h⟩,h⟩
  have eq : P t = least L := le_antisymm
    ((prod_le_prod_of_subset_of_one_le sub (fun p hp _ => (pr p hp).1.pos)).trans_eq e)
    (bound ⟨ts,b,ok⟩)
  refine ⟨t,ts,eq,b,ok,Nat.Coprime.prod_right ?_⟩
  intro p hp
  obtain ⟨i,_,u⟩ := (mem_filter.mp hp).2
  exact unit_mod (Nat.ModEq.symm u) (((coprime_two (ts p hp)).pow_left _).pow_right 2)

lemma primitive (L : ℕ) :
    ∃ a : ℕ, a%4 = 1 ∧ a.Coprime (4*(least L)^2) ∧
      ∀ n : ℕ, n ≤ 2^(L+1) → n ≡ a [MOD 4*(least L)^2] → failure n := by
  obtain ⟨s,pr,e,b,v,unit⟩ := active L
  have two : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (pr q hq)).pow_right _)
  have cop : Nat.Coprime 4 (modulus s) := two.pow_left 2
  obtain ⟨a,ha,hm⟩ := Nat.chineseRemainder cop 1 b
  rw [← e,← mod_eq]
  refine ⟨a,ha,(unit_mod ha (Nat.coprime_one_left _)).mul_right (unit_mod hm unit),?_⟩
  intro n hn eq
  obtain ⟨u,w⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr eq
  have r : n%4=1 := u.trans ha
  refine ⟨Nat.odd_iff.mpr (by omega),fun i lt clean => ?_⟩
  rcases eq_zero_or_pos i with rfl|ip
  · rw [pow_zero] at clean
    exact Nat.squarefree_iff_prime_squarefree.mp clean 2 Nat.prime_two (by omega)
  have il := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt.trans_le hn)
  obtain ⟨p,hp,hit⟩ := v (i-1) (by omega)
  rw [show 1+(i-1)=i by omega] at hit
  have div : p^2 ∣ modulus s := dvd_prod_of_mem (fun q => q^2) hp
  have g := Nat.ModEq.trans hit ((w.trans hm).symm.of_dvd div)
  exact Nat.squarefree_iff_prime_squarefree.mp clean p (pr p hp).1
    (by rw [← pow_two];exact (Nat.modEq_iff_dvd' lt.le).mp g)

def extreme (δ : ℝ) (L : ℕ) :=
  ∃ d a : ℕ, 0 < d ∧ (4*d^2:ℕ) ≤ size L δ ∧ a%4=1 ∧ a.Coprime (4*d^2) ∧
    ∀ n : ℕ, n ≤ 2^(L+1) → n ≡ a [MOD 4*d^2] → failure n

theorem families (no : ¬saving) (dp : 0 < δ) :
    ∃ᶠ L : ℕ in atTop, extreme δ L := by
  have sm : ∃ᶠ L : ℕ in atTop, (least L:ℝ) < size L (δ/4) := by
    by_contra h
    rw [not_frequently] at h
    exact no (test.mpr ⟨δ/4,by positivity,h.mono (fun _ u => le_of_not_gt u)⟩)
  apply (sm.and_eventually (large (by linarith : 0 < δ-2*(δ/4)) 4)).mono
  rintro L ⟨lt,z⟩
  obtain ⟨a,ha,u,b⟩ := primitive L
  refine ⟨least L,a,Price.pos L,?_,ha,u,b⟩
  push_cast
  rw [show δ=δ-2*(δ/4)+2*(δ/4) by ring,add,twice]
  exact mul_le_mul z (pow_le_pow_left₀ (by positivity) lt.le 2) (by positivity) (size_pos ..).le

end
end ShiftGap.Price
