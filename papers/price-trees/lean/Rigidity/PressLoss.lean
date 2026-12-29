import Rigidity.PressGradient
import Rigidity.Surplus

/-! Conditional information discarded at each fork, including at cuts
that omit the fork. No positivity assumption on prices or masses. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

theorem pressMI_nonneg {μ : BitColumn k → ℝ} (hp : ∀ x, 0 ≤ μ x)
    (A B : RowSpace k) : 0 ≤ commonMI μ liftBits A B := by
  let f (t : ℝ) (x : BitColumn k) := μ x + t
  have hc (W : RowSpace k) : Continuous (fun t => quotH (f t) liftBits W) :=
    (partitionEntropy_continuous (coset_equiv W)).comp (show Continuous f by unfold f; fun_prop)
  have h : Continuous (fun t => commonMI (f t) liftBits A B) :=
    (((hc A).add (hc B)).sub (hc _)).sub (hc _)
  have hg : 0 ≤ commonMI (f 0) liftBits A B := by
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (h.tendsto 0))
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
      commonMInonneg _ _ (fun x => add_pos_of_nonneg_of_pos (hp x) ht) _ _
  simpa [f] using hg

variable (L : SplitRows k) (V : RowSpace k) (μ : BitColumn k → ℝ)
  (S : Finset (Slot k)) (i : Slot k)

def pressDesc := pressChild L i false ∪ pressChild L i true

theorem pressDesc_iff (j : Slot k) : j ∈ pressDesc L i ↔ splitAncestor L i j := by
  simp only [pressDesc,mem_union,pressChild_mem]
  cases L.bit (L.left j) i <;> simp

theorem pressDisjoint : Disjoint (pressChild L i false) (pressChild L i true) := by
  refine disjoint_left.mpr fun j ha hb => ?_
  exact Bool.false_ne_true (((pressChild_mem _ _ _ _).mp ha).2.symm.trans
    ((pressChild_mem _ _ _ _).mp hb).2)

def pressMI :=
  commonMI μ liftBits (pressMask L V (S ∩ pressChild L i false))
    (pressMask L V (S ∩ pressChild L i true))

theorem pressMI_expand :
    pressMI L V μ S i =
    pressEntropy μ (pressMask L V (S ∩ pressChild L i false)) +
    pressEntropy μ (pressMask L V (S ∩ pressChild L i true)) -
    pressEntropy μ (pressCommon L V S i) -
    pressEntropy μ (pressMask L V (S ∩ pressDesc L i)) := by
  rw [pressDesc,inter_union_distrib_left,pressMask_union]
  rfl

theorem pressMI_full (h : pressDesc L i ⊆ S) :
    pressMI L V μ S i = pressMI L V μ univ i := by
  have a : pressChild L i false ⊆ S := subset_union_left.trans h
  have b : pressChild L i true ⊆ S := subset_union_right.trans h
  simp [pressMI,inter_eq_right.mpr a,inter_eq_right.mpr b]

variable {p : Prices k} (C : PressCuts p)

def PressCuts.loss (L : SplitRows k) (V : RowSpace k) (μ : BitColumn k → ℝ)
    (i : Slot k) := ∑ j, C.w j * pressMI L V μ (C.mask j) i

theorem pressLoss_minimum (hμ : ∀ x, 0 ≤ μ x) (hp : p ∈ conePrices L) :
    7/5 * p i * pressMI L V μ univ i ≤ C.loss L V μ i := by
  have nn (s) : 0 ≤ pressMI L V μ s i := pressMI_nonneg hμ _ _
  by_cases he : (pressDesc L i).Nonempty
  · obtain ⟨j,hj,h⟩ := exists_min_image _ C.order he
    apply le_trans (mul_le_mul_of_nonneg_right
      (hp.2 i j ((pressDesc_iff _ _ _).mp hj)) (nn univ))
    rw [←C.recover j,sum_mul]
    refine sum_le_sum fun u _ => ?_
    split
    next hu =>
      have hs : pressDesc L i ⊆ C.mask u :=
        fun z hz => mem_filter.mpr ⟨mem_univ _,hu.trans (h z hz)⟩
      rw [pressMI_full L V μ _ _ hs]
    next =>
      rw [zero_mul]
      exact mul_nonneg (C.pos _) (nn _)
  have hem : pressDesc L i = ∅ := not_nonempty_iff_eq_empty.mp he
  have h : pressChild L i false = ∅ ∧ pressChild L i true = ∅ := by
    simpa [pressDesc] using hem
  have eq : pressMI L V μ univ i = 0 := by
    simp [pressMI,h,commonMI]
  rw [eq,mul_zero]
  exact sum_nonneg fun u _ => mul_nonneg (C.pos u) (nn _)


def pressIncrement :=
  pressEntropy μ (pressMask L V (insert i (pressDesc L i))) -
  pressEntropy μ (pressMask L V (pressDesc L i))

def pressDelta :=
  pressEntropy μ (pressMask L V (S ∩ insert i (pressDesc L i))) -
  pressEntropy μ (pressMask L V (S ∩ pressDesc L i))

theorem pressDelta_weighted (hp : p ∈ conePrices L) (j : Slot k) :
    C.w j * pressDelta L V μ (C.mask j) i =
    (if C.order j ≤ C.order i then C.w j else 0) * pressIncrement L V μ i := by
  by_cases hj : C.order j ≤ C.order i
  · rw [ite_eq_left hj]
    rcases (C.pos j).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    have wi : C.w j ≤ p i := by
      rw [←C.recover i]
      simpa [hj] using single_le_sum (f := fun v => if C.order v ≤ C.order i then C.w v else 0)
        (fun u _ => by split; exact C.pos _; exact le_rfl) (mem_univ j)
    have hd : pressDesc L i ⊆ C.mask j := by
      intro z hz
      have le := hp.2 i z ((pressDesc_iff _ _ _).mp hz)
      refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun t => ?_⟩
      linarith [C.ordered z i (t.le.trans hj)]
    have hf : insert i (pressDesc L i) ⊆ C.mask j :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,hj⟩) hd
    rw [pressDelta,inter_eq_right.mpr hf,inter_eq_right.mpr hd]
    rfl
  have he : C.mask j ∩ insert i (pressDesc L i) = C.mask j ∩ pressDesc L i := by
    ext z; simp [PressCuts.mask]; grind
  rw [pressDelta,he,sub_self,mul_zero,ite_eq_right hj,zero_mul]

theorem pressFork_weighted (hp : p ∈ conePrices L) :
    (∑ j, C.w j * (pressDelta L V μ (C.mask j) i - pressMI L V μ (C.mask j) i)) =
      p i * pressIncrement L V μ i - C.loss L V μ i := by
  simp_rw [mul_sub,pressDelta_weighted L V μ _ C hp,sum_sub_distrib,←sum_mul,C.recover]
  rfl

theorem pressDelta_balance (hc : canonicalRows L)
    (hμ : ∑ x, μ x = 1) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (n : ℕ) (u : Fin k) :
    (∑ i ∈ pressBelow L n u,
      (pressDelta L V μ S i - pressMI L V μ S i - pressEntropy μ (pressCommon L V S i))) =
      pressEntropy μ (pressMask L V (S ∩ pressBelow L n u)) := by
  by_cases hn : n < k-1
  · let a : Slot k := ⟨n,hn⟩
    by_cases ha : a ∈ pressBelow L a.val u
    · have hl := pressDelta_balance hc hμ hs (n+1) (L.left a)
      have hr := pressDelta_balance hc hμ hs (n+1) (L.right a)
      have no : a ∉ pressDesc L a :=
        fun h => lt_irrefl a ((pressDesc_iff _ _ _).mp h).1
      unfold pressDesc at no
      rw [pressFork L a u ha,sum_insert no,sum_union (pressDisjoint L a)]
      change (∑ i ∈ pressChild L a false, _) =
        pressEntropy μ (pressMask L V (S ∩ pressChild L a false)) at hl
      change (∑ i ∈ pressChild L a true, _) =
        pressEntropy μ (pressMask L V (S ∩ pressChild L a true)) at hr
      rw [hl,hr,pressMI_expand,pressDelta]
      unfold pressDesc
      ring
    rw [pressPass L hc a u ha]
    exact pressDelta_balance hc hμ hs (n+1) u
  have e : pressBelow L n u = ∅ := by
    ext j
    simp only [pressBelow, mem_filter, notMem_empty, iff_false]
    exact fun h => (not_lt_of_ge h.2.1) (lt_of_lt_of_le j.isLt (not_lt.mp hn))
  have z : pressMask L V ∅ = V := by ext; simp [pressMask]
  rw [e,inter_empty,z,sum_empty]
  exact (pressEntropy_const μ hμ (fun x hx y hy => V.sub_mem (hs _ hx) (hs _ hy))).symm
termination_by k-1-n

theorem pressAccount_balance (u : Fin k) (P : PressLayout F)
    (hμ : ∑ x, μ x = 1) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) :
    pressAccount P.L V μ S =
      ∑ i, (pressDelta P.L V μ S i - pressMI P.L V μ S i) := by
  have hu : pressBelow P.L 0 u = univ := by ext; simp [pressBelow]
  have h := pressDelta_balance P.L V μ S P.inside hμ hs 0 u
  rw [hu,sum_sub_distrib,inter_univ] at h
  exact (sub_eq_iff_eq_add.mp h).symm

theorem pressBill_balance (u : Fin k) (P : PressLayout F) (hp : p ∈ conePrices P.L)
    (hμ : ∑ x, μ x = 1) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) :
    C.bill P.L V μ =
      ∑ i, (p i * pressIncrement P.L V μ i - C.loss P.L V μ i) := by
  simp_rw [PressCuts.bill,pressAccount_balance V μ _ u P hμ hs,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => pressFork_weighted P.L V μ i C hp

end
end Rigidity
