import Rigidity.ComparisonInputs
import Rigidity.FGKCounterexample
/-! A deterministic simultaneous projection test for the converse.
A pivot survives if its image is independent of all later pivots. -/
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}


def necSpan (v : Fin n → BitColumn k) (i : Fin n) : RowSpace k :=
  diagonalLine k ⊔ span ℚ (liftBits ∘ v '' Set.Iic i)

def necTail (v : Fin n → BitColumn k) (W : Fin n → RowSpace k) (i : Fin n)
    (m : ℕ) : RowSpace k :=
  W i ⊔ span ℚ (liftBits ∘ v '' {j | m ≤ j.val ∧ j ≤ i})

def necAlive (v : Fin n → BitColumn k) (W : Fin n → RowSpace k) (i p : Fin n) : Prop :=
  p ≤ i ∧ liftBits (v p) ∉ necTail v W i (p.val+1)

variable (v : Fin n → BitColumn k) (W : Fin n → RowSpace k)

theorem nec_rank (i : Fin n) (hd : diagonalLine k ≤ W i) (hw : W i ≤ necSpan v i) :
    ∑ p, (if necAlive v W i p then (1:ℝ) else 0) =
      ((finrank ℚ (necSpan v i) - finrank ℚ (W i) : ℕ) : ℝ) := by
  let t := necTail v W i
  have h0 : t 0 = necSpan v i := by
    have hs : {j : Fin n | 0 ≤ j.val ∧ j ≤ i} = Set.Iic i := by ext; simp
    unfold t necTail
    rw [hs]
    exact le_antisymm (sup_le hw le_sup_right) (sup_le_sup_right hd _)
  have hn : t n = W i := by
    have hs : {j : Fin n | n ≤ j.val ∧ j ≤ i} = ∅ := by
      ext j; simp [not_le_of_gt j.isLt]
    simp [t,necTail,hs]
  let f (j : ℕ) := (finrank ℚ (t j) : ℝ)
  have step (p : Fin n) : (if necAlive v W i p then (1:ℝ) else 0) =
      f p.val - f (p.val + 1) := by
    by_cases h : p ≤ i
    · have hs : {j : Fin n | p.val ≤ j.val ∧ j ≤ i} =
          insert p {j : Fin n | p.val+1 ≤ j.val ∧ j ≤ i} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]; omega
      have e : t p.val = t (p.val+1) ⊔ ℚ ∙ liftBits (v p) := by
        unfold t necTail
        rw [hs,Set.image_insert_eq,span_insert]
        simp only [Function.comp_apply,sup_assoc,sup_comm (ℚ ∙ _)]
      unfold f
      rw [e]
      by_cases hl : liftBits (v p) ∈ t (p.val+1)
      · have h' : ¬ necAlive v W i p := fun u => u.2 hl
        rw [ite_eq_right h',sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hl)),sub_self]
      · rw [ite_eq_left (show necAlive v W i p from ⟨h,hl⟩),finrank_sup_span_singleton hl]
        push_cast; ring
    · have hs : {j : Fin n | p.val ≤ j.val ∧ j ≤ i} =
          {j : Fin n | p.val+1 ≤ j.val ∧ j ≤ i} := by
        ext j; simp only [Set.mem_ofPred_eq]; omega
      have he : t p.val = t (p.val+1) := by unfold t necTail; rw [hs]
      unfold f
      rw [he,sub_self,ite_eq_right (show ¬necAlive v W i p from fun u => h u.1)]
  simp_rw [step]
  rw [← Finset.sum_range (fun j => f j - f (j+1)),sum_range_sub', Nat.cast_sub (finrank_mono hw)]
  unfold f
  rw [h0,hn]

def necNext (t : Fin (r+1) → ℝ) (b : ℝ) (i : Fin (r+1)) : ℝ :=
  if h : i.val < r then t ⟨i.val+1,by omega⟩ else b

def necCharge (v : Fin (r+1) → BitColumn k) (W : Fin (r+1) → RowSpace k)
    (t : Fin (r+1) → ℝ) (p : Fin (r+1)) :=
  ∑ i, if necAlive v W i p then t i - necNext t 0 i else 0


theorem nec_next_last (t : Fin (r+1) → ℝ) (b : ℝ) :
    necNext t b (Fin.last r) = b := by simp [necNext]

theorem nec_next_bounds {t : Fin (r+1) → ℝ} (ht : Antitone t) {b : ℝ}
    (hb : b ≤ t (Fin.last r)) (i : Fin (r+1)) :
    b ≤ necNext t b i ∧ necNext t b i ≤ t i := by
  unfold necNext; split
  · exact ⟨hb.trans (ht (Fin.le_last _)),ht (by simp only [Fin.le_def]; omega)⟩
  · exact ⟨le_rfl,hb.trans (ht (Fin.le_last _))⟩

theorem nec_next_upper {t : Fin (r+1) → ℝ} (ht : Antitone t) {b : ℝ}
    {i j : Fin (r+1)} (h : i < j) : t j ≤ necNext t b i := by
  unfold necNext; split
  · exact ht (by simp only [Fin.le_def]; omega)
  · omega

theorem nec_strip_sum (t : Fin (r+1) → ℝ) (b : ℝ) {p i : Fin (r+1)} (hp : p ≤ i) :
    ∑ j ∈ Icc p i, (t j - necNext t b j) = t p - necNext t b i := by
  let f (u : ℕ) := if hu : u < r+1 then t ⟨u,hu⟩ else b
  have fe (j : Fin (r+1)) : f j.val = t j := dite_eq_left j.isLt
  have fn (j : Fin (r+1)) : f (j.val+1) = necNext t b j := by
    unfold f necNext; split <;> split <;> first | rfl | omega
  symm
  rw [← fe p,← fn i, ← neg_sub, ← sum_Ico_sub f (show p.val ≤ i.val+1 by omega), ← sum_neg_distrib]
  symm
  refine sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro j hj; obtain ⟨_,_⟩ := mem_Icc.mp hj; exact mem_Ico.mpr (by omega)
  · intro u hu
    obtain ⟨_,_⟩ := mem_Ico.mp hu
    exact ⟨⟨u,by omega⟩,mem_Icc.mpr (by simp only [Fin.le_def]; omega),rfl⟩
  · intro j _; rw [fe,fn,neg_sub]

theorem nec_alive_cost {v : Fin (r+1) → BitColumn k} {W : Fin (r+1) → RowSpace k}
    {t : Fin (r+1) → ℝ} (ht : Antitone t) (h0 : 0 ≤ t (Fin.last r)) (p : Fin (r+1)) :
    necCharge v W t p = 0 ∨
    ∃ i, necAlive v W i p ∧ necNext t 0 i ≤ t p - necCharge v W t p := by
  let U := univ.filter (fun i => necAlive v W i p)
  have e : necCharge v W t p = ∑ j ∈ U, (t j - necNext t 0 j) := by rw [necCharge]; simp only [U,sum_filter]
  rw [e]
  by_cases hu : U.Nonempty
  · let i := U.max' hu
    have hi : necAlive v W i p := (mem_filter.mp (max'_mem U hu)).2
    right; refine ⟨i,hi,?_⟩
    have hsub : U ⊆ Icc p i := fun j hj =>
      mem_Icc.mpr ⟨(mem_filter.mp hj).2.1,le_max' U _ hj⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun j => t j - necNext t 0 j)
      hsub (fun j _ _ => sub_nonneg.mpr (nec_next_bounds ht h0 j).2)
    rw [nec_strip_sum t 0 hi.1] at h
    linarith
  · exact Or.inl (by rw [not_nonempty_iff_eq_empty.mp hu,sum_empty])

theorem nec_charge_sum {v : Fin (r+1) → BitColumn k} {W : Fin (r+1) → RowSpace k}
    (t : Fin (r+1) → ℝ) (hw : ∀ i, diagonalLine k ≤ W i ∧ W i ≤ necSpan v i) (b : ℝ) :
    ∑ p, necCharge v W t p =
      (∑ i, (t i - necNext t b i) * ((finrank ℚ (necSpan v i) - finrank ℚ (W i) : ℕ):ℝ)) +
      b * ((finrank ℚ (necSpan v (Fin.last r)) - finrank ℚ (W (Fin.last r)) : ℕ):ℝ) := by
  let f (i : Fin (r+1)) := ((finrank ℚ (necSpan v i) - finrank ℚ (W i) : ℕ):ℝ)
  unfold necCharge
  rw [sum_comm]
  have e (i : Fin (r+1)) : ∑ p, (if necAlive v W i p then t i - necNext t 0 i else 0) =
      (t i - necNext t b i) * f i + (if i = Fin.last r then b*f i else 0) := by
    have h := congrArg (fun z : ℝ => (t i-necNext t 0 i)*z)
      (nec_rank v W i (hw i).1 (hw i).2)
    simp only [mul_sum,mul_ite,mul_one,mul_zero] at h
    rw [h]
    by_cases hi : i = Fin.last r
    · subst i; simp only [nec_next_last,ite_true,f]; ring
    · have hh : i.val < r := by simp only [Fin.ext_iff, Fin.val_last] at hi; omega
      simp [necNext,hh,hi,f]
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq']
  simp [f]
end
end Rigidity
