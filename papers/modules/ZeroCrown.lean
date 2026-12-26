import ZeroLimit

/-! A d-digit sum missing the top place cannot exceed the all-ones prefix of length d. -/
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

variable {d L b : ℕ}

lemma leading (s : Finset ℕ) (inc : s ⊆ range L) :
    value s + 2^(L-s.card) ≤ 2^L := by
  induction L generalizing s with
  | zero =>
    have a : s = ∅ := by simpa using inc
    simp [a,value]
  | succ L ih =>
    by_cases m : L ∈ s
    · have sub : s.erase L ⊆ range L := by
        intro i h
        obtain ⟨ne,f⟩ := mem_erase.mp h
        exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (inc f))) ne)
      have a := ih _ sub
      have e : value s = 2^L+value (s.erase L) := (add_sum_erase _ _ m).symm
      rw [e,← card_erase_add_one m,Nat.succ_sub_succ_eq_sub,pow_succ]
      omega
    have sub : s ⊆ range L := by
      intro i hi
      have b := mem_range.mp (inc hi)
      have q : i ≠ L := by rintro rfl;contradiction
      exact mem_range.mpr (by omega)
    have a := ih s sub
    have b : s.card ≤ L := (card_le_card sub).trans_eq (card_range _)
    rw [show L+1-s.card=L-s.card+1 by omega,pow_succ,pow_succ]
    omega

lemma must (mem : s ∈ layer L d) (big : 2^L-2^(L-d) ≤ b)
    (lt : b < value s) : L ∈ s := by
  by_contra n
  obtain ⟨inc,w⟩ := layer_mem.mp mem
  have sub : s ⊆ range L := fun i hi => mem_range.mpr (lt_of_le_of_ne
    (slots_mem.mp (inc hi)).2 (by rintro rfl;contradiction))
  have z := leading s sub
  rw [w] at z
  omega

def remove (B L x : ℕ) := x + TerminalStatement.opposite B (2^L)

lemma put (B L x : ℕ) : 2^L + remove B L x ≡ x [MOD modulus B] := by
  rw [remove,add_left_comm]
  exact (Terminal.zero ..).add_left x

lemma top_test (n : L ∉ s) : test B x (insert L s) ↔ test B (remove B L x) s := by
  have v : value (insert L s) = 2^L + value s := sum_insert n
  rw [test_eq (put B L x).symm,test,test,v]
  exact ⟨fun y p pr o l z => y p pr o l (z.add_left _),
    fun y p pr o l z => y p pr o l (Nat.ModEq.add_left_cancel' _ z)⟩

lemma using_top (cy : cycle B T) (fit : L = (r+1)*T) (good : b < 2^L) :
    (∃ s ∈ page B L (r+1) x, b < value s ∧ L ∈ s) ↔
      possible B r (remove B L x) := by
  constructor
  · rintro ⟨s,m,_,inS⟩
    obtain ⟨l,t⟩ := mem_filter.mp m
    obtain ⟨sub,w⟩ := layer_mem.mp l
    refine ⟨s.erase L,by rw [card_erase_of_mem inS,w];omega,fun i h =>
      (slots_mem.mp (sub (mem_erase.mp h).2)).1,(top_test (notMem_erase _ _)).mp ?_⟩
    rwa [insert_erase inS]
  intro poss
  obtain ⟨s,m⟩ := (compressed cy).mp poss
  obtain ⟨l,t⟩ := mem_filter.mp m
  obtain ⟨sub,w⟩ := layer_mem.mp l
  have e : r*T < L := by rw [fit,Nat.succ_mul];exact Nat.lt_add_of_pos_right cy.1
  have n : L ∉ s := fun z => e.not_ge (slots_mem.mp (sub z)).2
  refine ⟨insert L s,mem_filter.mpr ⟨layer_mem.mpr ⟨insert_subset
    (slots_mem.mpr ⟨by omega,le_rfl⟩) (sub.trans (slots_mono e.le)),
    by rw [card_insert_of_notMem n,w]⟩,(top_test n).mpr t⟩,?_,mem_insert_self ..⟩
  have v : value (insert L s) = 2^L + value s := sum_insert n
  omega

#print axioms leading
#print axioms using_top

end
end NoHit
