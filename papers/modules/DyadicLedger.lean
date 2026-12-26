import DyadicTail

/-! How far the exact number of eligible sets can exceed the mass assigned to leading omissions. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

def volume (h k i : ℕ) := size (viable (h+1) k (input h i))
def starts (h i : ℕ) := (range (h+1)).filter fun a => i < 2^a
def width (h i : ℕ) := size (starts h i)

lemma start_pos (lt : i < 2^h) : 0 < width h i := by
  unfold width size
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr (by omega),lt⟩⟩)

lemma vol_pos (lt : i < 2^h) (le : k ≤ h) :
    0 < (h.choose k:ℝ) ∧ (h.choose k:ℝ) ≤ volume h k i := by
  have d := denom (bounds lt).2.2 (ht lt) k
  rw [Buffer.possible (bounds lt).2.2,ht lt] at d
  exact ⟨Nat.cast_pos.mpr (Nat.choose_pos le),Nat.cast_le.mpr d⟩

lemma width_sum (h : ℕ) :
    (∑ i ∈ range (2^h), width h i) * 2 = (value (slots (h+1)):ℝ) := by
  have eq (a : ℕ) (l : a ∈ range (h+1)) :
      ∑ i ∈ range (2^h), flag (i < 2^a) = (2:ℝ)^a := by
    have p : ((range (2^h)).filter fun i => i < 2^a) = range (2^a) := by
      ext i
      rw [mem_filter,mem_range,mem_range,and_iff_right_of_imp]
      exact fun m => m.trans_le (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp l;omega))
    rw [flag_sum,p,size,card_range,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [width,starts,← flag_sum]
  rw [sum_comm,sum_congr rfl eq,Finset.sum_mul,value,Nat.cast_sum]
  refine sum_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact slots_mem.mpr ⟨by omega,mem_range.mp hi⟩
  · intro a ha
    have := slots_mem.mp ha
    exact mem_range.mpr (by omega)
  · intro i _;omega
  · intro a ha; have := slots_mem.mp ha;omega
  · intro i _;rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]

lemma count_column (xs : s ∈ layer (h+1) k) :
    2 * ((range (2^h)).filter fun i => value s < input h i).card ≤
      2 + value (slots (h+1) \ s) := by
  let A := ((range (2^h)).filter fun i => value s < input h i)
  let w := value (slots (h+1) \ s)
  have eq := (WeightCounts.complement (layer_mem.mp xs).1).2
  have f := (WeightCounts.full_info (h+1)).1
  have sub : A ⊆ range (w/2+1) := by
    intro i hi
    have z := (mem_filter.mp hi).2
    rw [input,pow_succ,pow_succ] at z
    rw [mem_range]
    unfold w
    omega
  have z := card_le_card sub
  rw [card_range] at z
  change 2 * A.card ≤ 2 + w
  omega

lemma account (h k : ℕ) :
    ∑ i ∈ range (2^h), (volume h k i - width h i * h.choose k) ≤ ((h+1).choose k:ℝ) := by
  have eq (i : ℕ) : volume h k i =
      ∑ s ∈ layer (h+1) k, flag (value s < input h i) := (flag_sum ..).symm
  have paid : 2 * (∑ i ∈ range (2^h), volume h k i) ≤
      2 * ((h+1).choose k:ℝ) + h.choose k * (value (slots (h+1)):ℝ) := by
    simp_rw [eq]
    rw [sum_comm,Finset.mul_sum]
    have a := sum_le_sum (s:=layer (h+1) k) (fun s xs => count_column xs)
    rw [sum_add_distrib,sum_const,smul_eq_mul,layer_card,omitted,Nat.mul_comm _ 2] at a
    simp_rw [flag_sum,size]
    exact_mod_cast a
  rw [sum_sub_distrib,← sum_mul]
  rw [← width_sum] at paid
  linarith only [paid]

#print axioms account

end
end DyadicEdge
