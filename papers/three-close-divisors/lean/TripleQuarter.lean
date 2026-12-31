import TripleSlots
namespace TripleCount
open Finset Real TripleEntropy
noncomputable section

/-- A test on arrival slots alone. B i is the upper mark size available
at the left endpoint of slot i. -/
structure Fits (l w : ℝ) (B : ℕ → ℝ) (S : Tiles) : Prop where
  lo : ∀ i ∈ S, 1 ≤ B i
  early : ∑ i ∈ S, shrink l B i ≤ 1/2
  budget : ∃ k : ℕ,
    (∑ i ∈ S, 3^(pref S i).card * rate l w B i ≤ exp (log (3/2)*k)) ∧
    (S.card:ℝ)^2 * (2*stride l) + ∑ i ∈ S, rate l w B i * capped (pref S i).card k ≤ 1/2

variable {S : Tiles} {B : ℕ → ℝ} {l w : ℝ}

lemma Fits.upper (f : Fits l w B S) (pos : ∀ i, 0 < B i) (i : ℕ) (hi : i ∈ S) :
    shrink l B i ≤ 1/2 :=
  (single_le_sum (f:=shrink l B) (fun j _ => div_nonneg
    (add_nonneg (by positivity) (strPos l).le) (pos j).le) hi).trans f.early

lemma Fits.slots (f : Fits l w B S) (pos : ∀ i, 0 < B i) (i : ℕ) (hi : i ∈ S) :
    B i ≤ (2*stride l) * (available l B i).card := by
  have h := (div_le_iff₀ (pos i)).mp (f.upper pos i hi)
  linarith only [h,floorMass l B i]

theorem Fits.panel (f : Fits l w B S) (pos : ∀ i, 0 < B i) (hw : 0 < w) :
    Panel S (available l B) l w (rate l w B) := by
  refine ⟨hw,?_,?_⟩
  · intro i hi
    by_contra! e
    have z := Nat.eq_zero_of_le_zero e
    have h := f.slots pos i hi
    rw [z,Nat.cast_zero,mul_zero] at h
    exact (pos i).not_ge h
  · intro i hi
    have h := mul_le_mul_of_nonneg_left (f.slots pos i hi)
      (by have := strPos l; positivity : 0 ≤ 2*w+stride l)
    change 2*w/stride l + 1 ≤ _ 
    unfold rate
    have a := strPos l
    have b := pos i
    field_simp
    linarith only [h]

theorem quarter (pos : ∀ i, 0 < B i) (mono : Monotone B)
    (hw : 0 < w) (f : Fits l w B S) :
    (∏ i ∈ S, slotMass B i)/4 ≤
      (kept S (available l B) l w).card * ∏ i ∈ S, atom l B i := by
  obtain ⟨k,r,c⟩ := f.budget
  have h := keepHalf (f.panel pos hw) (mul_nonneg (by norm_num) (strPos l).le)
    (fun i hi => (f.lo i hi).trans (f.slots pos i hi)) r c
  have q : 1/2 ≤ ∏ i ∈ S, (1-shrink l B i) :=
    (show (1:ℝ)/2 ≤ 1 - ∑ i ∈ S, shrink l B i by linarith [f.early]).trans
      (retain S _ (fun i _ => div_nonneg (add_nonneg (by positivity) (strPos l).le)
        (pos i).le) (fun i hi => (f.upper pos i hi).trans (by norm_num)))
  have a := mul_le_mul_of_nonneg_left q (prod_nonneg (s:=S) fun i _ => slotPos pos mono i)
  rw [←prod_mul_distrib] at a
  have b := a.trans (prod_le_prod₀ (fun i hi => mul_nonneg (slotPos pos mono i)
    (sub_nonneg.mpr ((f.upper pos i hi).trans (by norm_num)))) (fun i _ => atomCost pos mono l i))
  rw [prod_mul_distrib] at b
  have d := mul_le_mul_of_nonneg_right h (prod_nonneg (s:=S) fun i _ => atomPos pos mono l i)
  linarith only [b,d]

theorem slotTransfer {N : ℕ} {A : ℝ} (ha : 1 < A) (hL : 0 < L N)
    (pos : ∀ i, 0 < B i) (mono : Monotone B) (P : Tiles) (F : Finset Tiles)
    (sub : ∀ S ∈ F, S ⊆ P) (ok : ∀ S ∈ F, Fits (L N) (log A+1) B S)
    (size : ∀ S ∈ F, (S.card:ℝ) ≤ exp (L N)^2)
    (small : ∀ S ∈ F, ∑ i ∈ S, B i ≤ log N / 4) :
    ∃ G : Finset Tiles, (∀ I ∈ G, good (edge (L N)) (top (L N)) A N (L N) I) ∧
      (∑ S ∈ F, ∏ i ∈ S, slotMass B i)/4 ≤
        ∑ I ∈ G, volume (edge (L N)) (top (L N)) I := by
  let M := available (L N) B
  let a := atom (L N) B
  let w := log A+1
  have hw : 0 < w := add_pos (log_pos ha) one_pos
  refine ⟨collection F M (L N) w,collectionGood size ?_,?_⟩
  · intro S hs x hx
    exact (sum_le_sum fun i hi => limitMark ((rowSpec.mp hx).1 i hi)).trans (small S hs)
  · rw [Finset.sum_div]
    refine (sum_le_sum (fun S hs => quarter pos mono hw (ok S hs))).trans ?_
    refine (transposeSum sub a (fun i _ => atomPos pos mono (L N) i)).trans ?_
    refine sum_le_sum fun I _ => prod_le_prod₀ (fun j _ =>
      sum_nonneg fun i _ => atomPos pos mono (L N) i) (fun j _ => column pos mono hL P j)

end
end TripleCount
#print axioms TripleCount.quarter
#print axioms TripleCount.slotTransfer
