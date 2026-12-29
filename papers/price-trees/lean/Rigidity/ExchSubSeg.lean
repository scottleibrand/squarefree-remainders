import Rigidity.ExchSubMix
import Rigidity.ExchSubInputs

/-! Interval costs on paths, and the price change lemma. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}

def exchSeg (P : SplitSet k) (a b : ℕ) := P.filter (fun i => a ≤ i.val ∧ i.val < b)

def exchCost (c : Prices k) (P : SplitSet k) (a b : ℕ) := ∑ i ∈ exchSeg P a b, c i

def exchD (r : ℝ) (c : Prices k) (P : SplitSet k) (a b : ℕ) :=
  1 - exp (-exchCost c P a b / r)

def exchRatio (r : ℝ) (P : SplitSet k) (c d : Prices k) : Prop :=
  (∀ a b, exchD r d P a b ≤ exchD r c P a b) ∧
  (∀ a i b, a ≤ i → i ≤ b →
    exchD r c P i b * exchD r d P a b ≤ exchD r c P a b * exchD r d P i b)

def exchDet (r : ℝ) (P : SplitSet k) (c d e f : Prices k) : Prop :=
  ∀ a, exchD r d P a k * exchD r e P a k ≤ exchD r c P a k * exchD r f P a k

theorem exchSlot (i : Slot k) : i.val < k := by have := i.isLt; omega

@[simp] theorem exchSeg_mem {v : Slot k} :
    v ∈ exchSeg P a b ↔ v ∈ P ∧ a ≤ v.val ∧ v.val < b := mem_filter

theorem exchCost_all (c : Prices k) (P : SplitSet k) :
    exchCost c P 0 k = ∑ i ∈ P, c i := by
  have : exchSeg P 0 k = P := by ext; simp [exchSlot]
  rw [exchCost, this]

theorem exchCost_empty (h : b ≤ a) : exchCost c P a b = 0 := by
  have : exchSeg P a b = ∅ := by ext; simp; omega
  rw [exchCost, this, sum_empty]

theorem exchCost_congr (h : ∀ v : Slot k, a ≤ v.val → v.val < b → (v ∈ P ↔ v ∈ Q))
    (g : ∀ v ∈ P, a ≤ v.val → v.val < b → c v = d v) :
    exchCost c P a b = exchCost d Q a b := by
  have e : exchSeg P a b = exchSeg Q a b := by
    ext v; simp only [exchSeg_mem]
    exact and_congr_left fun hv => h _ hv.1 hv.2
  refine sum_congr e ?_
  intro v hv
  rw [exchSeg_mem] at hv
  exact g _ ((h _ hv.2.1 hv.2.2).mpr hv.1) hv.2.1 hv.2.2

theorem exchCost_add (hi : a ≤ i) (hi' : i ≤ b) :
    exchCost c P a b = exchCost c P a i + exchCost c P i b := by
  have e : exchSeg P a b = exchSeg P a i ∪ exchSeg P i b := by
    ext; simp only [exchSeg_mem,mem_union]; grind
  have h : Disjoint (exchSeg P a i) (exchSeg P i b) := by
    simp only [disjoint_left,exchSeg_mem]; grind
  rw [exchCost,e,sum_union h]; rfl

theorem exchCost_nonneg (hc : 0 ≤ c) : 0 ≤ exchCost c P a b :=
  sum_nonneg (fun i _ => hc i)

theorem exchD_empty (h : b ≤ a) : exchD r c P a b = 0 := by
  simp [exchD,exchCost_empty h]

theorem exchD_congr (h : ∀ v : Slot k, a ≤ v.val → v.val < b → (v ∈ P ↔ v ∈ Q))
    (g : ∀ v ∈ P, a ≤ v.val → v.val < b → c v = d v) :
    exchD r c P a b = exchD r d Q a b := by
  rw [exchD,exchD,exchCost_congr h g]

theorem exchD_add (hi : a ≤ i) (hi' : i ≤ b) :
    exchD r c P a b = exchD r c P i b + (1-exchD r c P i b)*exchD r c P a i := by
  unfold exchD
  rw [exchCost_add hi hi',neg_add,add_div,exp_add]
  ring

theorem exchD_nonneg (hr : 0 < r) (hc : 0 ≤ c) : 0 ≤ exchD r c P a b := by
  exact sub_nonneg.mpr (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exchCost_nonneg hc)) hr.le))

theorem exchD_lt : exchD r c P a b < 1 :=
  sub_lt_self _ (exp_pos _)

theorem exchD_le (hr : 0 < r) (hc : 0 ≤ c) (hi : a ≤ i) (hi' : i ≤ b) :
    exchD r c P i b ≤ exchD r c P a b := by
  rw [exchD_add hi hi']
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr exchD_lt.le)
    (exchD_nonneg hr hc))

theorem exchD_pow (hr : 0 < r) :
    exchD s c P a b = exchPow (r/s) (exchD r c P a b) := by
  unfold exchD exchPow
  rw [sub_sub_cancel,← exp_mul]
  congr 2
  rw [← mul_div_assoc,div_mul_cancel₀ _ hr.ne']

theorem exchRatio_refl : exchRatio r P c c :=
  ⟨fun _ _ => le_rfl,fun _ _ _ _ _ => (mul_comm ..).le⟩

theorem exchRatio.price (h : exchRatio r P c d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r) (hrs : r ≤ s) :
    exchRatio s P c d := by
  have hq := div_pos hr (hr.trans_le hrs)
  constructor
  · intro a b
    simp only [exchD_pow (s := s) hr]
    exact exchPow_mono hq (h.1 _ _) exchD_lt
  · intro a i b hai hib
    simp only [exchD_pow (s := s) hr]
    rw [mul_comm, mul_comm (exchPow _ (exchD _ c P a b))]
    exact exchPow_ratio hq ((div_le_one (hr.trans_le hrs)).mpr hrs)
      (exchD_nonneg hr hd) (h.1 _ _) (exchD_nonneg hr hd) (h.1 _ _)
      (exchD_le hr hc hai hib) exchD_lt (by rw [mul_comm,mul_comm (exchD _ d P i b)]; exact h.2 _ _ _ hai hib)

theorem exchDet.price (h : exchDet r P c d e f)
    (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h1 : ∀ a, exchD r e P a k ≤ exchD r c P a k)
    (h2 : ∀ a, exchD r d P a k ≤ exchD r c P a k)
    (h3 : ∀ a, exchD r f P a k ≤ exchD r e P a k)
    (hr : 0 < r) (hrs : r ≤ s) : exchDet s P c d e f := by
  intro a
  simp only [exchD_pow (s := s) hr]
  rw [mul_comm (exchPow _ (exchD _ c P a k))]
  exact exchPow_ratio (div_pos hr (hr.trans_le hrs)) ((div_le_one (hr.trans_le hrs)).mpr hrs)
    (exchD_nonneg hr hf) (h3 _) (exchD_nonneg hr hd) (h2 _) (h1 _) exchD_lt
    (by rw [mul_comm (exchD _ f P a k)]; exact h a)

end
end Rigidity
