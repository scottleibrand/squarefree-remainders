import Rigidity.MemoryChecks

/-! Shifted support vectors for the time change. The relative margin
1/20 is uniform in the number of vertices. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {e : ℝ} {g b : Prices k}

def memoryPay (A : SplitSet k) (e : ℝ) (g : Prices k) (v : Slot k) :=
  if v ∈ A then g v + 2*e else 0

structure MemoryScore (L : SplitRows k) (A : SplitSet k) (p : Prices k)
    (e : ℝ) (g : Prices k) : Prop where
  off : ∀ i ∉ A, g i = 0
  active : 1/20 ≤ priceEval p (memoryPay A e g)
  upper : ∀ q, priceEval q g ≤ lowerSurplus L A q
  high : ∀ i ∈ A, splitBottom L i A → 39/1000 ≤ g i ∧ g i ≤ 1/10
  low : ∀ i ∈ A, ¬splitBottom L i A → g i ≤ -(1/10)

theorem memory_score (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (hs : memorySuper L p e) (ha : lowerIdeal L A) (hne : A.Nonempty) :
    ∃ g, MemoryScore L A p e g := by
  obtain ⟨τ,hτ⟩ := hp.sorted
  obtain ⟨μ,hμ,_,he,hl⟩ := lowerOrderMax_proof hk hc hp ha hτ
  let g := lowerGradient L τ μ A
  refine ⟨g,fun i hi => by simp [g,lowerGradient,hi],?_,fun q => lowerGradient_le hμ,?_,?_⟩
  · have hx : priceEval p (memoryPay A e g) = priceEval p g + 2*e * ∑ i ∈ A, p i := by
      have hm : ∑ i ∈ A, p i = ∑ i, if i ∈ A then p i else 0 := by simp
      rw [hm,priceEval,priceEval,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · simp only [memoryPay,hi,↓reduceIte]; ring
      simp [memoryPay,hi,g,lowerGradient]
    rw [hx]
    unfold g
    rw [lowerGradient_value,←he]
    exact hs A ha hne
  · intro i hi hb
    obtain ⟨hl,hu,_⟩ := bottom_score (ha.full hk) hb hi hμ (hl _ Subset.rfl ha _ hi)
    simp only [g,lowerGradient,hi,↓reduceIte]
    constructor <;> linarith [log_two_gt_d9,log_three_lt_d9]
  intro i hi hb
  unfold splitBottom at hb
  push Not at hb
  obtain ⟨j,hj,hd⟩ := hb
  have h := internal_score hd.1 hj hi hμ (hp.ord hτ) (hl _ Subset.rfl ha)
  simp only [g,lowerGradient,hi,↓reduceIte]
  linarith [log_two_lt_d9,log_three_lt_d9]

theorem MemoryScore.pay_bound (h : MemoryScore L A p e g) (he : e ≤ 1/1000000)
    (hi : i ∈ A) : g i + 2*e ≤ 1 := by
  by_cases hb : splitBottom L i A
  · linarith [(h.high _ hi hb).2]
  linarith [h.low _ hi hb]

theorem MemoryScore.drop (h : MemoryScore L A p e g)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (he : e ≤ 1/1000000)
    (hb : 0 ≤ b) (ho : ∀ i ∉ A, b i = 0) :
    ∃ v ∈ A, lowerIdeal L (A.erase v) ∧ ∃ t : ℝ, 0 ≤ t ∧
      0 ≤ b - t • memoryPay A e g ∧ ∀ i ∉ A.erase v, (b - t • memoryPay A e g) i = 0 := by
  let f := memoryPay A e g
  let S := univ.filter (fun i => 0 < f i)
  have hx : S.Nonempty := by
    by_contra hh
    have h₁ : priceEval p f ≤ 0 := by
      refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 i).le
        (le_of_not_gt (fun hi => hh ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
    exact (show (0:ℝ) < 1/20 by norm_num).not_ge (h.active.trans h₁)
  obtain ⟨v,hv,hm⟩ := S.exists_min_image (fun i => b i/f i) hx
  have hv' := (mem_filter.mp hv).2
  have hw : v ∈ A := by
    by_contra hn
    simp [f,memoryPay,hn] at hv'
  have hvb : splitBottom L v A := by
    by_contra h'
    simp only [f,memoryPay,hw,↓reduceIte] at hv'
    linarith [h.low _ hw h']
  let t := b v / f v
  have ht : 0 ≤ t := div_nonneg (hb v) hv'.le
  refine ⟨v,hw,?_,t,ht,?_,?_⟩
  · intro i j e hj
    have hj' := mem_of_mem_erase hj
    refine mem_erase.mpr ⟨?_,ha _ _ e hj'⟩
    rintro rfl
    have hk : 2 ≤ k := by have := j.isLt; omega
    exact hvb.no_descendant (ha.full hk) hj' e
  · intro i
    change 0 ≤ b i - t * f i
    rw [sub_nonneg]
    rcases le_or_gt (f i) 0 with hi|hi
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hi).trans (hb i)
    exact (le_div_iff₀ hi).mp (hm i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  intro i hi
  change b i - t*f i = 0
  by_cases hi' : i = v
  · subst i
    rw [show t = b v/f v from rfl,div_mul_cancel₀ _ hv'.ne',sub_self]
  have hi'' : i ∉ A := fun h' => hi (mem_erase.mpr ⟨hi',h'⟩)
  simp [f,memoryPay,hi'',ho _ hi'']

end
end Rigidity
