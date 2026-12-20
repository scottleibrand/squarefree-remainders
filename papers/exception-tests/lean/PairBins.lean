import PairRational

/-! Counting rational bins with the same denominator. No average
equidistribution of the modular inverses is assumed. -/
namespace PairBound
open Finset
noncomputable section

variable {b Y K i : ℕ} {a : ℤ}

lemma numerator_limit (yp : 0 < Y) (bp : 0 < b) (top : i ≤ K*Y^2)
    (fit : |(b:ℤ)*i-a*(Y:ℤ)^2| ≤ Y) :
    a ∈ Icc (-((↑((K+1)*b:ℕ)):ℤ)) (↑((K+1)*b:ℕ)) := by
  have lt : (1:ℤ) ≤ Y := by exact_mod_cast yp
  have bt : (1:ℤ) ≤ b := by exact_mod_cast bp
  have g : (i:ℤ) ≤ K*(Y:ℤ)^2 := by exact_mod_cast top
  have k : (Y:ℤ) ≤ b*(Y:ℤ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right bt (sq_nonneg (Y:ℤ))]
  have lo := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg i)
  have up := mul_le_mul_of_nonneg_left g (Int.natCast_nonneg b)
  have mid := mul_nonneg (Int.natCast_nonneg K)
    (show 0 ≤ (b:ℤ)*(Y:ℤ)^2 by positivity)
  obtain ⟨t,s⟩ := abs_le.mp fit
  rw [mem_Icc]
  push_cast
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (Y:ℤ)^2)
    linarith
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (Y:ℤ)^2)
    linarith

lemma width_count {T : Finset ℕ} (bp : 0 < b)
    (fit : ∀ i ∈ T, |(b:ℤ)*i-a*(Y:ℤ)^2| ≤ Y) :
    T.card ≤ (2*Y)/b + 1 := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  let j := T.min' ne
  have sub : T ⊆ Icc j (j+2*Y/b) := by
    intro i hi
    have le : j ≤ i := min'_le _ i hi
    have hj := (abs_le.mp (fit j (min'_mem T ne))).1
    have hu := (abs_le.mp (fit i hi)).2
    have d : ((↑(i-j:ℕ)):ℤ)*b ≤ 2*(Y:ℤ) := by
      rw [Nat.cast_sub le]
      linarith
    have k : (i-j)*b ≤ 2*Y := by exact_mod_cast d
    have up := (Nat.le_div_iff_mul_le bp).mpr k
    exact mem_Icc.mpr ⟨le,by omega⟩
  apply (card_le_card sub).trans
  rw [Nat.card_Icc,Nat.add_assoc, Nat.add_sub_cancel_left]

def grid (K Y : ℕ) := Icc 0 (K*Y^2)
def layer (K Y b : ℕ) := (grid K Y).filter (fun i => (approx Y i).den = b)

theorem layer_count (K : ℕ) (bp : 0 < b) (by' : b ≤ Y) :
    (layer K Y b).card ≤ 9*(K+1)*Y := by
  have yp := bp.trans_le by'
  let num := fun i => (approx Y i).num
  have fits' (i : ℕ) (hi : i ∈ layer K Y b) :
      |(b:ℤ)*i-num i*(Y:ℤ)^2| ≤ Y := by
    rw [← (mem_filter.mp hi).2]
    exact (good yp i).2
  let D := (K+1)*b
  have map (i : ℕ) (hi : i ∈ layer K Y b) : num i ∈ Icc (-(D:ℤ)) D :=
    numerator_limit yp bp (mem_Icc.mp (mem_filter.mp hi).1).2 (fits' i hi)
  apply (card_le_mul_card_image_of_maps_to map (2*Y/b+1) ?_).trans
  · rw [Int.card_Icc]
    have c : ((D:ℤ)+1- -D).toNat ≤ 3*D := by
      have dp : 0 < D := by unfold D; positivity
      omega
    apply (Nat.mul_le_mul_left _ c).trans
    have s : (2*Y/b+1)*b ≤ 3*Y := by rw [add_mul,one_mul]; have := Nat.div_mul_le_self (2*Y) b;omega
    calc
      _ = 3*(K+1)*((2*Y/b+1)*b) := by unfold D;ring
      _ ≤ 3*(K+1)*(3*Y) := Nat.mul_le_mul_left _ s
      _ = _ := by ring
  intro a _
  apply width_count (a:=a) bp
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact fits' i (mem_filter.mp hi).1

end
end PairBound
