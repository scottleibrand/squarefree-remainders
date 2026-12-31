import BendRun

/-! The finite gap integral. The last-coordinate factorization retains the
centering of every partial sum, including the last arrival. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace AiryODE.Bend
variable {n : ℕ} {s q : ℕ → ℝ} {z : ℝ} {f : ℝ → ℝ}
abbrev Times (n : ℕ) := Fin n → ℝ

def gaps (x : Times n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0
def walk (s : ℕ → ℝ) (x : Times n) (k : ℕ) :=
  ∑ i ∈ range k, (gaps x i - s i)
def legal (s : ℕ → ℝ) (z : ℝ) (n : ℕ) : Set (Times n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i ≤ n, 0 ≤ z + walk s x i}
def density (s q : ℕ → ℝ) (z : ℝ) (x : Times n) :=
  (∏ i ∈ range n, (s i)⁻¹ * exp (-(gaps x i / s i))) *
    exp (∑ i ∈ range n, -q i * (z + walk s x (i+1)))
def pay (s q : ℕ → ℝ) (z : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  (legal s z n).indicator (fun x => density s q z x * f (z + walk s x n))
def before (x : Times (n+1)) : Times n := fun i => x i.castSucc

@[fun_prop] theorem gaps_cont (n i : ℕ) : Continuous (fun x : Times n => gaps x i) := by
  by_cases e : i < n <;> simp [gaps,e] <;> fun_prop

@[fun_prop] theorem walk_cont (s : ℕ → ℝ) (n k : ℕ) :
    Continuous (fun x : Times n => walk s x k) := by
  unfold walk
  fun_prop

theorem legal_meas (s : ℕ → ℝ) (z : ℝ) (n : ℕ) : MeasurableSet (legal s z n) := by
  unfold legal
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (by fun_prop))

theorem pay_meas (s q : ℕ → ℝ) (z : ℝ) (n : ℕ) (mf : Measurable f) :
    Measurable (pay s q z n f) := by
  refine Measurable.indicator ?_ (legal_meas _ _ _)
  have a : Continuous (fun x : Times n => density s q z x) := by unfold density;fun_prop
  exact a.measurable.mul (mf.comp (by fun_prop))

theorem pay_nn (hs : ∀ i < n, 0 < s i) (hf : Reward f) (q : ℕ → ℝ) (z : ℝ)
    (x : Times n) : 0 ≤ pay s q z n f x := by
  apply indicator_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (prod_nonneg fun i hi =>
    mul_nonneg (inv_nonneg.mpr (hs i (mem_range.mp hi)).le) (exp_pos _).le)
    (exp_pos _).le) (hf.nn _)

theorem gaps_prev (x : Times (n+1)) {i : ℕ} (h : i < n) :
    gaps x i = gaps (before x) i := by
  rw [gaps,gaps,dite_eq_left (Nat.lt_succ_of_lt h),dite_eq_left h]
  rfl

theorem walk_prev (s : ℕ → ℝ) (x : Times (n+1)) {i : ℕ} (h : i ≤ n) :
    walk s x i = walk s (before x) i := by
  apply sum_congr rfl
  intro j hj
  rw [gaps_prev x ((mem_range.mp hj).trans_le h)]

theorem walk_last (s : ℕ → ℝ) (x : Times (n+1)) :
    walk s x (n+1) = walk s (before x) n + (x (Fin.last n)-s n) := by
  rw [walk,sum_range_succ,← walk_prev s x le_rfl,walk]
  rw [show gaps x n = x (Fin.last n) from by rw [gaps,dite_eq_left (Nat.lt_succ_self _)];rfl]

theorem density_last (s q : ℕ → ℝ) (z : ℝ) (x : Times (n+1)) :
    density s q z x = density s q z (before x) * pdf (s n) (x (Fin.last n)) *
      exp (-q n * (z+walk s x (n+1))) := by
  rw [density,density,prod_range_succ,sum_range_succ,exp_add,pdf]
  have p : (∏ i ∈ range n, (s i)⁻¹ * exp (-(gaps x i / s i))) =
      ∏ i ∈ range n, (s i)⁻¹ * exp (-(gaps (before x) i / s i)) :=
    prod_congr rfl (fun i hi => by rw [gaps_prev x (mem_range.mp hi)])
  have b : (∑ i ∈ range n, -q i * (z+walk s x (i+1))) =
      ∑ i ∈ range n, -q i * (z+walk s (before x) (i+1)) :=
    sum_congr rfl (fun i hi => by rw [walk_prev s x (show i+1 ≤ n from mem_range.mp hi)])
  have e : gaps x n = x (Fin.last n) := by rw [gaps,dite_eq_left (Nat.lt_succ_self _)];rfl
  rw [p,b,e,div_eq_inv_mul]
  ring

theorem legal_last (s : ℕ → ℝ) (z : ℝ) (x : Times (n+1)) :
    x ∈ legal s z (n+1) ↔ before x ∈ legal s z n ∧ 0 ≤ x (Fin.last n) ∧
      0 ≤ z+walk s x (n+1) := by
  constructor
  · intro h
    exact ⟨⟨fun i => h.1 _, fun i hi => (walk_prev s x hi) ▸ h.2 i (by omega)⟩,
      h.1 _,h.2 _ le_rfl⟩
  rintro ⟨a,b,c⟩
  constructor
  · exact Fin.lastCases b (fun i => a.1 i)
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact c
  · rw [walk_prev s x (Nat.le_of_lt_succ lt)]
    exact a.2 _ (Nat.le_of_lt_succ lt)

#print axioms pay_meas
#print axioms density_last
#print axioms legal_last
end AiryODE.Bend

namespace AiryODE.Bend
variable {n : ℕ} {s q : ℕ → ℝ} {z : ℝ} {f : ℝ → ℝ}

def splitLast (n : ℕ) : Times (n+1) ≃ᵐ (ℝ × Times n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)

theorem splitLast_vol (n : ℕ) :
    MeasurePreserving (splitLast n) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)

theorem splitLast_symm (t : ℝ) (x : Times n) :
    (splitLast n).symm (t,x) (Fin.last n) = t ∧ before ((splitLast n).symm (t,x)) = x := by
  have h (w : Times (n+1)) : splitLast n w = (w (Fin.last n),before w) := by
    change (w (Fin.last n),fun i : Fin n => w ((Fin.last n).succAbove i)) = _
    simp; rfl
  have e := (splitLast n).apply_symm_apply (t,x)
  rw [h,Prod.mk.injEq] at e
  exact e

theorem pay_last (s q : ℕ → ℝ) (z : ℝ) (f : ℝ → ℝ) (t : ℝ) (x : Times n) :
    pay s q z (n+1) f ((splitLast n).symm (t,x)) =
      (legal s z n).indicator (density s q z) x *
      (Ici (0:ℝ)).indicator (fun u =>
        pdf (s n) u * arrival (q n) f (z+walk s x n+(u-s n))) t := by
  obtain ⟨a,b⟩ := splitLast_symm t x
  have v : z+walk s ((splitLast n).symm (t,x)) (n+1) =
      z+walk s x n+(t-s n) := by rw [walk_last,b,a,add_assoc]
  classical
  rw [pay,indicator_apply,legal_last,b,a,v,density_last,b,a,v]
  by_cases l : x ∈ legal s z n
  · rw [indicator_of_mem l]
    by_cases h : 0 ≤ t
    · rw [indicator_of_mem (Set.mem_Ici.mpr h)]
      by_cases k : 0 ≤ z+walk s x n+(t-s n)
      · rw [ite_eq_left ⟨l,h,k⟩,arrival,cut_right k]
        ring
      · simp [k,arrival,lt_of_not_ge k]
    · simp [h]
  · simp [l]

#print axioms splitLast_vol
#print axioms pay_last
end AiryODE.Bend

namespace AiryODE.Bend
variable {n : ℕ} {s q : ℕ → ℝ} {f : ℝ → ℝ}

theorem pdf_mass {a : ℝ} (ha : 0 < a) : (∫ t in Ici 0, pdf a t) = 1 := by
  let := gap_prob ha
  simpa using (gap_integral ha (fun _ => 1)).symm

theorem pay_last_integral (hs : 0 < s n) (hq : 0 ≤ q n) (hf : Reward f) (z : ℝ)
    (x : Times n) :
    Integrable (fun t => pay s q z (n+1) f ((splitLast n).symm (t,x))) volume ∧
    (∫ t, pay s q z (n+1) f ((splitLast n).symm (t,x))) =
      pay s q z n (step (s n) (q n) f) x := by
  simp_rw [pay_last]
  constructor
  · apply Integrable.const_mul
    rw [integrable_indicator_iff measurableSet_Ici]
    exact (integrable_of_integral_eq_one (pdf_mass hs)).mul_bdd
      ((hf.pay hq).meas.comp (show Measurable (fun u => z+walk s x n+(u-s n))
        by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (hf.pay hq).bound _)
  · rw [integral_const_mul,integral_indicator measurableSet_Ici,pay]
    by_cases l : x ∈ legal s z n
    · rw [indicator_of_mem l,indicator_of_mem l,step_eq hs hf.meas (l.2 n le_rfl)]
    · simp [l]

#print axioms pay_last_integral
end AiryODE.Bend
