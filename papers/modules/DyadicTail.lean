import DyadicSlack

/-! An average large-square bound independent of height and weight, even at one power. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

def lost (B n : ℕ) (s : Finset ℕ) :=
  value s < n ∧ hitAbove B (n-value s)

lemma column (bp : 0 < B) (xs : s ∈ layer (h+1) k) :
    (∑ i ∈ range (2^h), flag (lost B (input h i) s)) ≤
      ((1 + value (slots (h+1) \ s) : ℕ):ℝ) * (1/(B:ℝ)) := by
  let A := (range (2^h)).filter fun i => lost B (input h i) s
  let Y := A.image (fun i => input h i-value s)
  have cover (y) (hy : y ∈ Y) :
      y ≤ 1 + value (slots (h+1) \ s) ∧ 0 < y ∧ ∃ q > B, q^2 ∣ y-0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,u,p,gt,_,d⟩ := mem_filter.mp hi
    have z := (bounds (mem_range.mp l)).2.1
    have eq := (WeightCounts.complement (layer_mem.mp xs).1).2
    exact ⟨by omega,by omega,p,gt,by rwa [Nat.sub_zero]⟩
  have injY : Set.InjOn (fun i => input h i-value s) A := by
    intro i u j v eq
    obtain ⟨li,si,_⟩ := mem_filter.mp u
    obtain ⟨lj,sj,_⟩ := mem_filter.mp v
    apply inj (mem_range.mp li) (mem_range.mp lj)
    change input h i-value s = input h j-value s at eq
    omega
  have c := ShiftGap.largeOne bp cover
  rw [flag_sum,size,← card_image_of_injOn injY]
  exact c

lemma total (le : k ≤ h) (bp : 0 < B) :
    (∑ i ∈ range (2^h), size (Screen.large B (h+1) k (input h i))) ≤
      5 * (2:ℝ)^h * h.choose k * (1/(B:ℝ)) := by
  have eq (i : ℕ) : size (Screen.large B (h+1) k (input h i)) =
      ∑ s ∈ layer (h+1) k, flag (lost B (input h i) s) := by
    rw [flag_sum,Screen.large,viable,filter_filter]
    congr 1
    ext s
    rw [mem_filter,mem_filter,lost]
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (fun s hs => column bp hs)).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast cost le

theorem tail : averageTail := by
  intro h k B le bp
  have np : (0:ℝ) < h.choose k := Nat.cast_pos.mpr (Nat.choose_pos le)
  have u : block h (sampleRate (hitAbove B) k) ≤ 5 / (B:ℝ) := by
    rw [block,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ np
    rw [sum_mul]
    refine le_trans (b:=∑ i ∈ range (2^h), size (Screen.large B (h+1) k (input h i)))
      (sum_le_sum ?_) ((total le bp).trans_eq (by ring))
    intro i hi
    have lt := mem_range.mp hi
    have o := (bounds lt).2.2
    have z : (h.choose k : ℝ) ≤ (D k (input h i):ℝ) := by exact_mod_cast denom o (ht lt) k
    rw [Screen.above_eq,Screen.above_odd o,ht lt]
    exact (mul_le_mul_of_nonneg_left z (div_nonneg (size_nonneg _) (by positivity))).trans_eq
      (div_mul_cancel₀ _ (np.trans_le z).ne')
  refine ⟨u,le_trans ?_ u⟩
  unfold block
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have z := Screen.applies (B:=B) le_rfl (le_refl (sampleRate (hitAbove B) k (input h i)))
  dsimp only
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr z.2.2.1)]
  exact sub_le_iff_le_add'.mpr z.2.2.2

#print axioms tail

end
end DyadicEdge
