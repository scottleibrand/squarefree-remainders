import SlopeLocal

/-! Count all the anchors and exponent intervals tested by readiness.
Selections of at most K digits and omissions of at most K digits have
the same polynomial bound by complementation. -/
namespace Slope
open Finset BinaryLayer
open scoped Classical
noncomputable section
variable {R : ℕ → Prop}
variable {K h j W q n : ℕ} {s : Finset ℕ} {a δ : ℝ}

def anchors (h K : ℕ) :=
  ((range (h+1)).filter fun j => j ≤ K ∨ h-j ≤ K).biUnion (layer h)

lemma few_anchors (h K : ℕ) : (anchors h K).card ≤ (h+1)^(K+1) := by
  have small (j : ℕ) (lt : j ≤ K) : h.choose j ≤ (h+1)^K :=
    (Nat.choose_le_pow h j).trans ((Nat.pow_le_pow_left (Nat.le_succ h) j).trans
      (Nat.pow_le_pow_right (by omega) lt))
  let J := (range (h+1)).filter fun j => j ≤ K ∨ h-j ≤ K
  have count (j : ℕ) (m : j ∈ J) : (layer h j).card ≤ (h+1)^K := by
    obtain ⟨hi,ok⟩ := mem_filter.mp m
    rw [layer_card]
    rcases ok with l|r
    · exact small j l
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← Nat.choose_symm le]
    exact small _ r
  have cap : J.card ≤ h+1 := (card_filter_le ..).trans_eq (card_range _)
  refine (card_biUnion_le.trans (sum_le_sum count)).trans ?_
  rw [sum_const,smul_eq_mul,pow_succ']
  exact Nat.mul_le_mul_right _ cap

lemma anchor_mem (m : s ∈ layer h j) (edge : j ≤ K ∨ h-j ≤ K) : s ∈ anchors h K := by
  obtain ⟨u,e⟩ := layer_mem.mp m
  have lt : j ≤ h := e.symm.trans_le ((card_le_card u).trans_eq (slots_card _))
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le lt),edge⟩,m⟩

abbrev Request := ℕ × Finset ℕ × ℕ × Bool

def catalogue (h K : ℕ) : Finset Request :=
  range (h+1) ×ˢ anchors h K ×ˢ range (h+1) ×ˢ univ

lemma catalogue_size (h K : ℕ) : (catalogue h K).card ≤ 2*(h+1)^(K+3) := by
  rw [catalogue,card_product,card_product,card_product,card_range,card_univ,Fintype.card_bool]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (few_anchors h K))).trans_eq
  rw [show K+3=K+1+2 from rfl,pow_add]
  ring

def shifts (r : Request) :=
  if r.2.2.2 then minus r.2.1 r.2.2.1 r.1 else plus r.2.1 r.1

def faulty (R : ℕ → Prop) (a δ : ℝ) (h : ℕ) (r : Request) (n : ℕ) :=
  δ*h ≤ (r.1:ℝ) ∧ line (shifts r) r.1 ∧ shortfall R a r.1 (shifts r) n

lemma submitted (w : W ≤ h) (m : s ∈ anchors h K) (u : q ≤ h) (b : Bool) :
    (W,s,q,b) ∈ catalogue h K :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le w),mem_product.mpr
    ⟨m,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),mem_univ _⟩⟩⟩

lemma detected (no : ¬prepared R a δ h K n) :
    ∃ r ∈ catalogue h K, faulty R a δ h r n := by
  by_contra! ok
  apply no
  constructor
  · intro j small s m W w enough bad
    have valid : line (plus s W) W := by
      refine ⟨value s,0,even_value _ (layer_mem.mp m).1,Or.inl ?_⟩
      simp [plus]
    exact ok _ (submitted w (anchor_mem m (.inl small)) (Nat.zero_le _) false)
      ⟨enough,valid,bad⟩
  intro j _ small s m q u W w enough legal bad
  have valid : line (minus s q W) W :=
    ⟨value s,q,even_value _ (layer_mem.mp m).1,Or.inr ⟨legal,rfl⟩⟩
  exact ok _ (submitted w (anchor_mem m (.inr small)) u true) ⟨enough,valid,bad⟩

#print axioms few_anchors
#print axioms catalogue_size
#print axioms detected

end
end Slope
