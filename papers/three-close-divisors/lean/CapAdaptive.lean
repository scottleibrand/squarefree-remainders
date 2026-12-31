import CapWords
import CapEnergy

/-! Quotient out the potential from the event. The remaining integrand
depends on the seed only by finitely many measurable membership tests. -/
namespace CapHistory
open MeasureTheory Real StefGeom Set PowerGate AiryClock
noncomputable section

def mark (u y : ℝ) := (Icc (-exp u) (exp u)).indicator (density (exp u)) y

theorem markMeas : Measurable (Function.uncurry mark) := by
  have m : Measurable (fun p : ℝ × ℝ => density (exp p.1) p.2) := by unfold density; fun_prop
  exact m.indicator ((measurableSet_le measurable_fst.exp.neg measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.exp))

theorem markNN (u y : ℝ) : 0 ≤ mark u y := by
  by_cases h : y ∈ Icc (-exp u) (exp u)
  · rw [mark,indicator_of_mem h]; exact dnn (exp_pos _) h
  rw [mark,indicator_of_notMem h]

theorem markInt (u : ℝ) : Integrable (mark u) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (ContinuousOn.integrableOn_Icc (by unfold density; fun_prop))

theorem markMass (u : ℝ) : (∫ y, mark u y) = 1 := by
  unfold mark
  rw [integral_indicator measurableSet_Icc,full (exp_pos _)]

lemma pushMeas : Measurable (fun p : ℝ × Hist => push p.1 p.2) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma dotMeas (w : Word) : Measurable (dot w) := by
  induction w with
  | nil => exact measurable_const
  | cons a w ih =>
    have r : Measurable (fun h : Hist => fun i : ℕ => h (i+1)) :=
      Measurable.of_eval fun i => measurable_pi_apply (i+1)
    exact (measurable_const.mul (measurable_pi_apply 0)).add (ih.comp r)

namespace Model
variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

theorem originalM (i : ℕ) :
    Measurable (fun p : ℝ × ℝ => P.original i p.1 p.2) := by
  have g : Measurable (gap v) := by unfold gap; fun_prop
  have m := (P.hardLaw i).mono.measurable
  unfold Plan.original
  exact ((g.comp measurable_snd).mul (m.comp (measurable_fst.add measurable_snd))).mul
    (by fun_prop)

theorem normM (e i : ℕ) : Measurable (P.norm e i) := by
  induction e generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := (originalM P i).mul ((ih (i+1)).comp (measurable_fst.add measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0))).measurable

variable {A : Type*} [MeasurableSpace A]

theorem movingGraph (F : A → Model)
    (seed : MeasurableSet {p : A × ℝ | p.2 ∈ (F p.1).seed})
    (n k : ℕ) : MeasurableSet {p : (A × Hist) × ℝ | p.2 ∈ (F p.1.1).build n p.1.2 k} := by
  simp_rw [window]
  simp_rw [ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro w
  apply MeasurableSet.inter
  · by_cases h : w ∈ words n k <;> simp [h]
  exact seed.preimage (measurable_fst.fst.prodMk
    (measurable_snd.sub ((dotMeas w).comp measurable_fst.snd)))

/-- j old marks in reverse order. Only the first n future arrivals are
tested, then e further gaps receive the original time scores. -/
def live (M : Model) (T : ℝ) (e : ℕ) : ℕ → ℕ → ℕ → ℝ → Hist → ℝ
  | 0,i,_,t,_ => P.norm e i t
  | n+1,i,j,t,h => ∫ s in Ioi 0, if T-t < s then 0 else
      P.original i t s * ∫ y, mark (t+s) y *
        (M.build j h M.K)ᶜ.indicator
          (fun z => live M T e n (i+1) (j+1) (t+s) (push z h)) y

theorem liveM (F : A → Model)
    (seed : MeasurableSet {p : A × ℝ | p.2 ∈ (F p.1).seed})
    (k : ℕ) (cap : ∀ a, (F a).K = k) (T : ℝ) (e n i j : ℕ) :
    Measurable (fun p : A × ℝ × Hist => live P (F p.1) T e n i j p.2.1 p.2.2) := by
  induction n generalizing i j with
  | zero => exact (normM P e i).comp measurable_snd.fst
  | succ n ih =>
    let X := A × ℝ × Hist
    let r := fun p : (X × ℝ) × ℝ => p.1.1.2.1 + p.1.2
    have mr : Measurable r := measurable_fst.fst.snd.fst.add measurable_fst.snd
    have a : MeasurableSet {p : (X × ℝ) × ℝ |
        p.2 ∈ ((F p.1.1.1).build j p.1.1.2.2 (F p.1.1.1).K)ᶜ} := by
      simp_rw [cap]
      exact ((movingGraph F seed j k).preimage
        ((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.snd).prodMk measurable_snd)).compl
    have z := (markMeas.comp (mr.prodMk measurable_snd)).mul
      (((ih (i+1) (j+1)).comp (measurable_fst.fst.fst.prodMk
        (mr.prodMk (pushMeas.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))))).indicator a)
    have m := (originalM P i).comp
      (show Measurable (fun p : X × ℝ => (p.1.2.1,p.2)) from measurable_fst.snd.fst.prodMk measurable_snd)
    have K : Measurable (fun p : X × ℝ => if T-p.1.2.1 < p.2 then 0 else
        P.original i p.1.2.1 p.2 * ∫ y, mark (p.1.2.1+p.2) y *
        ((F p.1.1).build j p.1.2.2 (F p.1.1).K)ᶜ.indicator
          (fun z => live P (F p.1.1) T e n (i+1) (j+1) (p.1.2.1+p.2) (push z p.1.2.2)) y) :=
      Measurable.ite (measurableSet_lt (measurable_const (a:=T) |>.sub
      (show Measurable (fun p : X × ℝ => p.1.2.1) from measurable_fst.snd.fst)) measurable_snd)
      (measurable_const (a:=(0:ℝ))) (m.mul (z.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable)
    exact (K.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0))).measurable

theorem live_eq (M : Model) (T : ℝ) (e n i : ℕ) (t : ℝ) (x : State)
    (sync : x.2.2.1 = t) (room : x.1+n ≤ M.horizon)
    (last : (G (i+(e+n))).rate = v) :
    M.originalEvent G T P e n i t x = M.live P T e n i x.1 t x.2.1 := by
  induction n generalizing i t x with
  | zero => rfl
  | succ n ih =>
    rw [originalEvent,live]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only
    split
    · rfl
    congr 1
    have r : (G (i+1+(e+n))).rate = v := by
      rw [show i+1+(e+n)=i+(e+(n+1)) by omega]; exact last
    have hm : Measurable (M.originalEvent G T P e n (i+1) (t+s)) := by
      change Measurable (fun z => M.originalEvent G T P e n (i+1) (t+s) z)
      simp_rw [fun z => M.originalEq G T P e n (i+1) (t+s) z r]
      exact measurable_const.mul ((M.surviveMeas G T e n (i+1)).comp measurable_prodMk_left)
    rw [show M.search.mark x s = M.rule.kernel x s from rfl,M.rule.eval x s hm]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp only [rule]
    rw [ih (i+1) (t+s) (M.step x s y) (by simp [step,sync]) (by simp only [step]; omega) r]
    change M.weight x s y * M.live P T e n (i+1) (x.1+1) (t+s) (push y x.2.1) = _
    have a : x.1 < M.horizon := by omega
    by_cases h : y ∈ M.build x.1 x.2.1 M.K <;>
      by_cases h' : -exp (t+s) ≤ y ∧ y ≤ exp (t+s) <;>
        simp [weight,allowed,zone,clock,sync,mark,Z,a,indicator,h,h']
lemma rawBounds (i : ℕ) (t s : ℝ) : 0 ≤ P.original i t s ∧ P.original i t s ≤ gap v s := by
  unfold Plan.original
  have a := mul_nonneg (nn P.pos s) ((P.hardLaw i).pos (t+s))
  refine ⟨mul_nonneg a (exp_pos _).le,?_⟩
  apply (mul_le_of_le_one_right a (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (P.falling i))) (abs_nonneg _)))).trans
  exact mul_le_of_le_one_right (nn P.pos s) ((P.hardLaw i).bound _)

lemma normBounds (n i : ℕ) (t : ℝ) : 0 ≤ P.norm n i t ∧ P.norm n i t ≤ 1 := by
  induction n generalizing i t with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [Plan.norm]
    have h (s : ℝ) := mul_nonneg (rawBounds P i t s).1 (ih (i+1) (t+s)).1
    refine ⟨integral_nonneg h,?_⟩
    rw [← gap_mass P.pos]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall h) (integ P.pos 0)
      (Filter.Eventually.of_forall fun s =>
        (mul_le_of_le_one_right (rawBounds P i t s).1 (ih (i+1) (t+s)).2).trans (rawBounds P i t s).2)

theorem eventBounds (M : Model) (T : ℝ) (e n i : ℕ) (t : ℝ) (x : State)
    (last : (G (i+(e+n))).rate = v) :
    0 ≤ M.originalEvent G T P e n i t x ∧ M.originalEvent G T P e n i t x ≤ 1 := by
  induction n generalizing i t x with
  | zero => exact normBounds P e i t
  | succ n ih =>
    have r : (G (i+1+(e+n))).rate = v := by
      rw [show i+1+(e+n)=i+(e+(n+1)) by omega]; exact last
    let f := fun s => M.originalEvent G T P e n (i+1) (t+s)
    have mf (s) : Measurable (f s) := by
      change Measurable (fun z => M.originalEvent G T P e n (i+1) (t+s) z)
      simp_rw [fun z => M.originalEq G T P e n (i+1) (t+s) z r]
      exact measurable_const.mul ((M.surviveMeas G T e n (i+1)).comp measurable_prodMk_left)
    let a := fun s => if T-t < s then 0 else P.original i t s * ∫ y, f s y ∂M.search.mark x s
    have q (s) : 0 ≤ a s ∧ a s ≤ gap v s := by
      unfold a
      split
      · exact ⟨le_rfl,nn P.pos _⟩
      have z (y) := ih (i+1) (t+s) y r
      exact ⟨mul_nonneg (rawBounds P i t s).1 (integral_nonneg fun y => (z y).1),
        (mul_le_of_le_one_right (rawBounds P i t s).1 (M.subprob x s (mf s) z).2).trans
          (rawBounds P i t s).2⟩
    rw [originalEvent]
    refine ⟨integral_nonneg (f:=a) (fun s => (q s).1),?_⟩
    rw [← gap_mass P.pos]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => (q s).1) (integ P.pos 0)
      (Filter.Eventually.of_forall fun s => (q s).2)

/-- The restart time, seed and previously observed history can all depend on
the prefix, without any independence condition between them. -/
theorem adaptive (F : A → Model)
    (seed : MeasurableSet {p : A × ℝ | p.2 ∈ (F p.1).seed})
    (k : ℕ) (cap : ∀ a, (F a).K = k) (T : ℝ) (e n i j : ℕ)
    (t : A → ℝ) (x : A → State) (mt : Measurable t) (mx : Measurable x)
    (sync : ∀ a, (x a).2.2.1 = t a) (age : ∀ a, (x a).1 = j)
    (room : ∀ a, j+n ≤ (F a).horizon) (last : (G (i+(e+n))).rate = v) :
    Measurable (fun a => (F a).originalEvent G T P e n i (t a) (x a)) ∧
    ∀ μ : Measure A, IsFiniteMeasure μ →
      Integrable (fun a => (F a).originalEvent G T P e n i (t a) (x a)) μ := by
  have m : Measurable (fun a => (F a).originalEvent G T P e n i (t a) (x a)) := by
    have eq (a) := (F a).live_eq P T e n i (t a) (x a) (sync a)
      (by rw [age];exact room a) last
    simp_rw [eq,age]
    exact (liveM P F seed k cap T e n i j).comp
      (measurable_id.prodMk (mt.prodMk mx.snd.fst))
  refine ⟨m,fun μ _ => (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_⟩
  filter_upwards with a
  have q := (F a).eventBounds P T e n i (t a) (x a) last
  exact (Real.norm_of_nonneg q.1).trans_le q.2
end Model
end
end CapHistory
#print axioms CapHistory.Model.live_eq
#print axioms CapHistory.Model.eventBounds
#print axioms CapHistory.Model.adaptive
