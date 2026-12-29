import Rigidity.SharpTiedBudget

namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}


def tiedCone (L : SplitRows k) : Set (Prices k) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∀ i j, splitAncestor L i j → p i < p j}

def tiedEdge (L : SplitRows k) (p : Prices k) :=
  ∀ i j, splitAncestor L i j → (pressDesc L j).Nonempty → 2*p i ≤ p j

section
variable (L : SplitRows k) (V : RowSpace k) (μ : BitColumn k → ℝ)
  (S : Finset (Slot k)) (i : Slot k)
variable {p : Prices k} (C : PressCuts p)

theorem tiedLoss_minimum (hμ : ∀ x, 0 ≤ μ x) (hp : p ∈ tiedCone L) :
    1 * p i * pressMI L V μ univ i ≤ C.loss L V μ i := by
  have nn (s) : 0 ≤ pressMI L V μ s i := pressMI_nonneg hμ _ _
  by_cases he : (pressDesc L i).Nonempty
  · obtain ⟨j,hj,h⟩ := exists_min_image _ C.order he
    apply le_trans (mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using (hp.2 i j ((pressDesc_iff _ _ _).mp hj)).le : 1 * p i ≤ p j) (nn univ))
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


theorem tiedDelta_weighted (hp : p ∈ tiedCone L) (j : Slot k) :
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

theorem tiedFork_weighted (hp : p ∈ tiedCone L) :
    (∑ j, C.w j * (pressDelta L V μ (C.mask j) i - pressMI L V μ (C.mask j) i)) =
      p i * pressIncrement L V μ i - C.loss L V μ i := by
  simp_rw [mul_sub,tiedDelta_weighted L V μ _ C hp,sum_sub_distrib,←sum_mul,C.recover]
  rfl

theorem tiedBill_balance (u : Fin k) (P : PressLayout F) (hp : p ∈ tiedCone P.L)
    (hμ : ∑ x, μ x = 1) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) :
    C.bill P.L V μ =
      ∑ i, (p i * pressIncrement P.L V μ i - C.loss P.L V μ i) := by
  simp_rw [PressCuts.bill,pressAccount_balance V μ _ u P hμ hs,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => tiedFork_weighted P.L V μ i C hp


end
section
variable {L : SplitRows k} {V : RowSpace k} {n : ℕ} {p : Prices k}
  {U : Finset (Slot k)} {μ : BitColumn k → ℝ} {i : Slot k}

theorem tiedFull_actual (hc : canonicalRows L) (hu : pressPiece L U)
    (h : ¬pressMissing L V U) (hμ : μ ∈ probVectors (BitColumn k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ tiedCone L) (C : PressCuts p) :
    ∑ i ∈ U, C.actual L V μ i = C.score L U μ := by
  obtain ⟨d,u,rfl⟩ := hu
  have eq (j) : (∑ i ∈ pressBelow L d u,
      (pressDelta L V μ (C.mask j) i - pressMI L V μ (C.mask j) i)) =
      partitionEntropy μ (pressLetters L (C.mask j ∩ pressBelow L d u)) := by
    have hd := pressDelta_balance L V μ (C.mask j) hc hμ.2 hs d u
    rw [pressEntropy_letters L _ hs] at hd
    rw [←hd]
    refine sum_congr rfl fun i hi => ?_
    have he : pressCommon L V univ i = V := by_contra fun hn => h ⟨i,hi,hn⟩
    have hz : pressEntropy μ V = 0 := pressEntropy_const μ hμ.2
      (fun x hx y hy => V.sub_mem (hs _ hx) (hs _ hy))
    rw [pressCommon_monotone he,hz,sub_zero]
  unfold PressCuts.score
  simp_rw [←eq,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (tiedFork_weighted L V μ i C hp).symm

end
section
variable (L : SplitRows k) (V : RowSpace k) (i : Slot k)
  {μ a b : BitColumn k → ℝ}
theorem tiedLinear_scaled (hμ : μ ∈ probVectors (BitColumn k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (ha : pressReference L (pressChild L i false) μ a)
    (hb : pressReference L (pressChild L i true) μ b) {E τ : ℝ} (hE : 0 ≤ tiedG E)
    (hτ : τ * pressAtom L V i a ≤ 1) :
    τ * tiedG E * pressZero L (pressChild L i false) a *
      pressZero L (pressChild L i true) b ≤
      1 * (pressKL μ a (pressLetters L (pressChild L i false)) +
        pressKL μ b (pressLetters L (pressChild L i true)) + pressMI L V μ univ i) +
      E * pressZero L (pressDesc L i) μ := by
  have h : 0 ≤ pressG (7/5*E) := by unfold tiedG at hE; linarith
  have g := pressLinear_scaled L V i hμ hs ha hb h hτ
  unfold tiedG
  linarith only [g]

end
end
end Rigidity
