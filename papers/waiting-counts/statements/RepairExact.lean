import RepairComponent

namespace Repair
open Finset Real Filter
open scoped Classical Topology
noncomputable section

open PairBound PairBound.Law PairBound.Correlation WeightedGap
variable {P A S H U : Finset ℕ} {p q n x i k a b t z r d N M L T j K : ℕ}
variable {f : Masks} {F G : Test} {B C α η X Y : ℝ}

open PairBound.Law.Far PairBound.Law.Runs
variable {D E : Record}
open ShiftGap
variable {γ ε : ℝ}

lemma matches_input (h : shape j b M L) (lo : 2^L < n) (hi : n ≤ 2^(L+1)) :
    occurs j (steps b M) n ↔ omits j n := by
  constructor
  · rintro ⟨nr,all⟩
    refine ⟨nr,fun e lt sf => ?_⟩
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt.trans_le hi)
    by_cases small : e < b
    · have g : n%4=1 ∧ e=0 := by unfold shape at h;omega
      rw [g.2,pow_zero] at sf
      exact Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
        (by norm_num;omega)
    have pos : e ∈ steps b M :=
      mem_image.mpr ⟨e-b,mem_range.mpr (by unfold shape at h;omega),by omega⟩
    obtain ⟨p,pr,dv⟩ := all e pos
    exact Nat.squarefree_iff_prime_squarefree.mp sf p pr.1 (by rwa [← pow_two])
  rintro ⟨nr,no⟩
  refine ⟨nr,?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have u := mem_range.mp hi
  have lt : 2^(b+i) < n :=
    (Nat.pow_le_pow_right (by decide) (show b+i ≤ L by unfold shape at h;omega)).trans_lt lo
  obtain ⟨p,hp,_,dv⟩ := Far.witness nr h lt no
  exact ⟨p,hp,dv⟩

def exceptional (n : ℕ) := Odd n ∧ UniversalFailure n

def count (n M : ℕ) : ℝ := ((Ioc n M).filter exceptional).card

lemma one_input (lo : 2^L < n) (hi : n ≤ 2^(L+1)) :
    (if occurs 1 (steps 1 L) n then (1:ℝ) else 0) +
      (if occurs 3 (steps 0 (L+1)) n then (1:ℝ) else 0) =
        if exceptional n then (1:ℝ) else 0 := by
  have a := matches_input (show shape 1 1 L L from .inl ⟨rfl,rfl,rfl⟩) lo hi
  have b := matches_input (show shape 3 0 (L+1) L from .inr ⟨rfl,rfl,rfl⟩) lo hi
  simp only [a,b,omits,exceptional,Nat.odd_iff]
  by_cases v : UniversalFailure n
  · simp only [v,and_true]
    split_ifs <;> first | omega | norm_num
  simp [v]

lemma measure (n N : ℕ) :
    count n (n+N) = ∑ i ∈ range N, if exceptional (n+1+i) then (1:ℝ) else 0 := by
  rw [sum_boole,count]
  congr 1
  symm
  apply card_bij (fun i _ => n+1+i)
  · intro i hi
    obtain ⟨g,f⟩ := mem_filter.mp hi
    have := mem_range.mp g
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
  · exact fun _ _ _ _ v => Nat.add_left_cancel v
  intro a ha
  obtain ⟨g,f⟩ := mem_filter.mp ha
  have := mem_Ioc.mp g
  exact ⟨a-(n+1),mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [show n+1+(a-(n+1))=a by omega]⟩,by omega⟩

theorem exact_count (lo : 2^L ≤ n) (hi : n+N ≤ 2^(L+1)) :
    observed n N L = count n (n+N) := by
  rw [measure,observed,component,component,measured,measured,← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  have l := mem_range.mp h
  exact one_input (by omega : 2^L < n+1+i) (by omega)

#print axioms exact_count
end
end Repair
