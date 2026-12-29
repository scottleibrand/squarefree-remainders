import Rigidity.ForkInputs
import Rigidity.Orbit

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real
variable {X : Type} [Fintype X]

def pairWeights (a b : X → ℝ) (x : X × X) := a x.1 * b x.2

theorem pair_prob {a b : X → ℝ} (ha : a ∈ probVectors _) (hb : b ∈ probVectors _) :
    pairWeights a b ∈ probVectors _ := by
  exact ⟨fun _ => mul_nonneg (ha.1 _) (hb.1 _),by
    simp only [pairWeights,Fintype.sum_prod_type,← mul_sum,hb.2,mul_one,ha.2]⟩

def bothSee (R S : X → X → Prop) (x y : X × X) := R x.1 y.1 ∧ S x.2 y.2

theorem pair_mass (a b : X → ℝ) (R S : X → X → Prop) (x : X × X) :
    blockMass (pairWeights a b) (bothSee R S) x = blockMass a R x.1 * blockMass b S x.2 := by
  unfold blockMass
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hy : R x.1 y <;> by_cases hz : S x.2 z <;> simp [bothSee,hy,hz,pairWeights]

private theorem seen_positive {a : X → ℝ} (ha : a ∈ probVectors X)
    {R : X → X → Prop} (hr : Equivalence R) {x : X} (hx : a x ≠ 0) : 0 < blockMass a R x :=
  sum_pos' (fun y _ => by split; exact ha.1 _; exact le_rfl)
    ⟨x,mem_univ _,by rw [ite_eq_left (hr.refl x)]; exact (ha.1 x).lt_of_ne hx.symm⟩

theorem pair_entropy {a b : X → ℝ} (ha : a ∈ probVectors _) (hb : b ∈ probVectors _)
    {R S : X → X → Prop} (hr : Equivalence R) (hs : Equivalence S) :
    partitionEntropy (pairWeights a b) (bothSee R S) =
      partitionEntropy a R + partitionEntropy b S := by
  have e (x y : X) : pairWeights a b (x,y) *
      log (blockMass (pairWeights a b) (bothSee R S) (x,y)) =
      (a x * log (blockMass a R x)) * b y + a x * (b y * log (blockMass b S y)) := by
    by_cases hx : a x = 0
    · simp [pairWeights,hx]
    by_cases hy : b y = 0
    · simp [pairWeights,hy]
    rw [pair_mass,log_mul (seen_positive ha hr hx).ne' (seen_positive hb hs hy).ne']
    simp only [pairWeights]
    ring
  unfold partitionEntropy
  rw [Fintype.sum_prod_type]
  simp only [e,sum_add_distrib,← mul_sum,hb.2,mul_one,← sum_mul,ha.2,one_mul,neg_add]

def spliceBits (L : SplitRows k) (i : Slot k) (x : BitColumn k × BitColumn k) : BitColumn k :=
  fun j => if L.bit j i then x.2 j else x.1 j

def spliceLaw (L : SplitRows k) (i : Slot k) (a b : BitColumn k → ℝ) :=
  finitePush (spliceBits L i) (pairWeights a b)

variable {L : SplitRows k} {i : Slot k} {n : ℕ} {a b : BitColumn k → ℝ}

theorem splice_letter (i j : Slot k) (h : i ≠ j) (x : BitColumn k × BitColumn k) :
    splitLetter L j (spliceBits L i x) =
      if L.bit (L.left j) i then splitLetter L j x.2 else splitLetter L j x.1 := by
  cases he : L.bit (L.left j) i <;> simp [splitLetter,liftBits,spliceBits,← L.off j i h,he]

theorem splice_valid (hi : i.val < n) (ha : a ∈ splitLaws L n) (hb : b ∈ splitLaws L n) :
    spliceLaw L i a b ∈ splitLaws L n := by
  refine ⟨pushed_prob _ (pair_prob ha.1 hb.1),fun x hx => sum_eq_zero fun y hy => ?_⟩
  simp only [mem_filter] at hy
  rw [← hy.2] at hx
  by_cases h : liftBits y.1 ∈ rowSpace L n
  · by_cases h' : liftBits y.2 ∈ rowSpace L n
    · apply (hx ?_).elim
      intro j hj
      have ne : i ≠ j := fun e => hi.not_ge (e.symm ▸ hj)
      apply Eq.symm
      apply sub_eq_zero.mp
      change splitLetter L j (spliceBits L i y) = 0
      rw [splice_letter _ _ ne]
      simp [splitLetter,h j hj,h' j hj]
    simp [pairWeights,hb.2 _ h']
  simp [pairWeights,ha.2 _ h]

theorem splice_sees (T : SplitSet k) (ht : T ⊆ pressDesc L i) (x y : BitColumn k × BitColumn k) :
    pressLetters L T (spliceBits L i x) (spliceBits L i y) ↔
      bothSee (pressLetters L (T ∩ pressChild L i false))
        (pressLetters L (T ∩ pressChild L i true)) x y := by
  have e (j) (hj : j ∈ T) := ((pressDesc_iff L i j).mp (ht hj))
  constructor
  · intro h
    constructor <;> intro j hj <;>
      obtain ⟨h1,h2⟩ := mem_inter.mp hj <;>
      simpa only [splice_letter _ _ (e j h1).1.ne,((pressChild_mem _ _ _ _).mp h2).2,↓reduceIte,
        Bool.false_eq_true] using h j h1
  rintro ⟨h1,h2⟩ j hj
  rw [splice_letter _ _ (e j hj).1.ne,splice_letter _ _ (e j hj).1.ne]
  cases he : L.bit (L.left j) i
  · exact h1 j (mem_inter.mpr ⟨hj,(pressChild_mem ..).mpr ⟨e _ hj,he⟩⟩)
  exact h2 j (mem_inter.mpr ⟨hj,(pressChild_mem ..).mpr ⟨e _ hj,he⟩⟩)

theorem splice_zero (a b : BitColumn k → ℝ) (T : SplitSet k) (ht : T ⊆ pressDesc L i) :
    pressZero L T (spliceLaw L i a b) =
      pressZero L (T ∩ pressChild L i false) a * pressZero L (T ∩ pressChild L i true) b := by
  let e := (pressBlack k,pressBlack k)
  have he : spliceBits L i e = pressBlack k := by funext; simp [spliceBits,e,pressBlack]
  refine Eq.trans ?_ (pair_mass a b _ _ e)
  unfold pressZero spliceLaw blockMass
  rw [← sum_fiberwise univ (spliceBits L i)
    (fun y => if bothSee (pressLetters L (T ∩ pressChild L i false))
      (pressLetters L (T ∩ pressChild L i true)) e y then pairWeights a b y else 0)]
  refine sum_congr rfl fun x _ => ?_
  unfold finitePush
  simp only [← splice_sees T ht,he]
  by_cases hx : pressLetters L T (pressBlack k) x
  · rw [ite_eq_left hx]
    refine sum_congr (by ext; simp) fun y hy => ?_
    simp only [mem_filter] at hy
    rw [hy.2,ite_eq_left hx]
  rw [ite_eq_right hx]
  symm
  refine sum_eq_zero fun y hy => ?_
  simp only [mem_filter] at hy
  rw [hy.2,ite_eq_right hx]

theorem splice_entropy (ha : a ∈ probVectors _) (hb : b ∈ probVectors _)
    (T : SplitSet k) (ht : T ⊆ pressDesc L i) :
    partitionEntropy (spliceLaw L i a b) (pressLetters L T) =
      partitionEntropy a (pressLetters L (T ∩ pressChild L i false)) +
        partitionEntropy b (pressLetters L (T ∩ pressChild L i true)) := by
  rw [spliceLaw,partitionEntropy_push]
  simp_rw [splice_sees T ht]
  exact pair_entropy ha hb (sees_equiv _ _) (sees_equiv _ _)

end
end Rigidity
