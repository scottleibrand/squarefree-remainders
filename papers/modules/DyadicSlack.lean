import DyadicStatement
import EdgeConclusion

/-! Count the total room for a positive remainder by charging each omitted position once. -/
namespace DyadicEdge
open Finset BinaryLayer Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

lemma bounds (lt : i < 2^h) :
    2^(h+1) ≤ input h i ∧ input h i ≤ WeightCounts.full (h+1) ∧ Odd (input h i) := by
  have a := (WeightCounts.full_info (h+1)).1
  rw [show h+1+1=h+2 by omega,pow_succ,pow_succ] at a
  rw [input,pow_succ,pow_succ,Nat.odd_iff]
  omega

lemma ht (lt : i < 2^h) : H (input h i) = h+1 := by
  obtain ⟨a,b,_⟩ := bounds lt
  have c := (WeightCounts.full_info (h+1)).1
  exact Nat.log_eq_of_pow_le_of_lt_pow a (by omega)

lemma inj (u : i < 2^h) (v : j < 2^h) (eq : input h i = input h j) : i = j := by
  rw [input,input,pow_succ,pow_succ] at eq
  omega

lemma denom (odd : Odd n) (height : H n = h+1) (k : ℕ) : h.choose k ≤ D k n := by
  have low : 2^(h+1) ≤ n := height ▸ (show 2^(H n) ≤ n from Nat.pow_log_le_self 2 odd.pos.ne')
  have inc : layer h k ⊆ viable (h+1) k n := by
    intro s hs
    obtain ⟨u,v⟩ := layer_mem.mp hs
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨u.trans (slots_mono (by omega)),v⟩,
      (small_value u).trans_le low⟩
  rw [Buffer.possible odd,height,← layer_card]
  exact card_le_card inc

lemma missing (ha : a ∈ slots (h+1)) (k : ℕ) :
    ((layer (h+1) k).filter fun s => a ∉ s).card = h.choose k := by
  have eq : ((layer (h+1) k).filter fun s => a ∉ s) = powersetCard k ((slots (h+1)).erase a) := by
    ext s
    rw [mem_filter,layer_mem,mem_powersetCard]
    constructor
    · rintro ⟨⟨inc,len⟩,miss⟩
      exact ⟨fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,inc hj⟩,len⟩
    rintro ⟨u,z⟩
    exact ⟨⟨u.trans (erase_subset ..),z⟩,fun ha => notMem_erase _ _ (u ha)⟩
  rw [eq,card_powersetCard,card_erase_of_mem ha,slots_card,Nat.add_sub_cancel]

lemma omitted (h k : ℕ) :
    ∑ s ∈ layer (h+1) k, value (slots (h+1) \ s) = h.choose k * value (slots (h+1)) := by
  have eq (s : Finset ℕ) :
      value (slots (h+1) \ s) = ∑ a ∈ slots (h+1), if a ∉ s then 2^a else 0 := by
    rw [← sum_filter]
    have same : (slots (h+1)).filter (fun a => a ∉ s) = slots (h+1) \ s := by
      ext
      simp
    rw [same]
    rfl
  simp_rw [eq]
  rw [sum_comm,value,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter,sum_const,missing ha,smul_eq_mul]

lemma count_cost (le : k ≤ h) : (h+1).choose k ≤ 2^h * h.choose k := by
  have a : (h+1).choose k ≤ h.choose k * (h+1) := by
    rw [Nat.choose_mul_succ_eq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_comm]
  exact a.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

lemma cost (le : k ≤ h) :
    ∑ s ∈ layer (h+1) k, (1 + value (slots (h+1) \ s)) ≤ 5 * 2^h * h.choose k := by
  have v : value (slots (h+1)) ≤ 4 * 2^h := by
    have a := small_value (Subset.refl (slots (h+1)))
    rw [pow_succ,pow_succ] at a
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,layer_card,omitted]
  exact (Nat.add_le_add (count_cost le) (Nat.mul_le_mul_left _ v)).trans_eq (by ring)

#print axioms cost

end
end DyadicEdge
