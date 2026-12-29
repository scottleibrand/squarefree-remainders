import Rigidity.Entropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Reverse revelation in branching.tex §§2, 4–5. The probability space may
include zero-mass points. Histories are equivalence relations, not just
a count of fixed bits. The latter suffices to evaluate a local entropy,
but it need not determine the signs of the possible differences. -/

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω]

private theorem restrict_sum (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → ℝ)
    (hz : ∀ x, p x = 0 → g x = 0) :
    (∑ x : {u : Ω // 0 < p u}, g x.val) = ∑ x, g x := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < p x) g
  have hzero : (∑ x : {u : Ω // ¬ 0 < p u}, g x.val) = 0 := by
    apply sum_eq_zero
    intro x _
    exact hz _ (le_antisymm (le_of_not_gt x.property) (hp x.val))
  rwa [hzero,add_zero] at h

private def onSupport (p : Ω → ℝ) (Q : Ω → Ω → Prop)
    (x y : {u : Ω // 0 < p u}) := Q x.val y.val

omit [Fintype Ω] in
private theorem support_equiv (p : Ω → ℝ) {Q : Ω → Ω → Prop} (hq : Equivalence Q) :
    Equivalence (onSupport p Q) :=
  ⟨fun x => hq.refl x.val, fun h => hq.symm h, fun a b => hq.trans a b⟩

theorem entropy_on_support (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (Q : Ω → Ω → Prop) :
    partitionEntropy (fun x : {u : Ω // 0 < p u} => p x.val)
      (fun x y => Q x.val y.val) = partitionEntropy p Q := by
  have mass (x : {u : Ω // 0 < p u}) : blockMass
      (fun y : {u : Ω // 0 < p u} => p y.val) (fun y z => Q y.val z.val) x =
        blockMass p Q x.val := by
    exact restrict_sum p hp (fun y => if Q x.val y then p y else 0) (by
      intro y hy; simp [hy])
  unfold partitionEntropy
  simp_rw [mass]
  congr 1
  exact restrict_sum p hp (fun y => p y * log (blockMass p Q y)) (by
    intro y hy; simp [hy])

theorem conditioning_nonnegative_law (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (Q R S : Ω → Ω → Prop) (hq : Equivalence Q) (hr : Equivalence R)
    (hs : Equivalence S) (href : ∀ x y, S x y → R x y) :
    partitionEntropy p (joint Q S) - partitionEntropy p S ≤
      partitionEntropy p (joint Q R) - partitionEntropy p R := by
  rw [← entropy_on_support p hp (joint Q S), ← entropy_on_support p hp S,
      ← entropy_on_support p hp (joint Q R), ← entropy_on_support p hp R]
  exact entropyConditioning (fun x : {u : Ω // 0 < p u} => p x.val)
    (onSupport p Q) (onSupport p R) (onSupport p S) (fun x => x.property)
    (support_equiv p hq) (support_equiv p hr) (support_equiv p hs)
    (fun x y => href x.val y.val)

theorem quotientChain_nonnegative_law (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (Q : Ω → Ω → Prop) (hq : Equivalence Q)
    (n : ℕ) (A : ℕ → Ω → Ω → Prop) (ha : ∀ i, Equivalence (A i))
    (h0 : ∀ x y, A 0 x y) (hn : ∀ x y, A n x y → Q x y)
    (refineA : ∀ i x y, A (i+1) x y → A i x y)
    (missing : ℕ → Prop) [DecidablePred missing]
    (reveal : ∀ i, missing i → ∀ x y, Q x y → A i x y → A (i+1) x y) :
    (∑ i ∈ range n, if missing i then
      partitionEntropy p (A (i+1)) - partitionEntropy p (A i) else 0) ≤
      partitionEntropy p Q := by
  let B := fun i => onSupport p (A i)
  have h := quotientChain (fun x : {u : Ω // 0 < p u} => p x.val)
    (onSupport p Q) (fun x => x.property)
    ((restrict_sum p hp p (fun _ h => h)).trans hp1)
    (support_equiv p hq) n B (fun i => support_equiv p (ha i))
    (fun x y => h0 x.val y.val) (fun x y => hn x.val y.val)
    (fun i x y => refineA i x.val y.val) missing
    (fun i hi x y => reveal i hi x.val y.val)
  have he (i : ℕ) : partitionEntropy (fun x : {u : Ω // 0 < p u} => p x.val) (B i)
      = partitionEntropy p (A i) := entropy_on_support p hp (A i)
  simp_rw [he] at h
  exact h.trans_eq (entropy_on_support p hp Q)

/-- Relative mass of outcome a in the history class of x. -/
def reverseAtom {ι : Type*} (p : Ω → ℝ) (R : Ω → Ω → Prop)
    (o : Ω → ι) (x : Ω) (a : ι) : ℝ :=
  (∑ y, if R x y ∧ o y = a then p y else 0) / blockMass p R x

private theorem mass_pos_at (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (R : Ω → Ω → Prop) (hr : Equivalence R) (x : Ω) (hx : 0 < p x) :
    0 < blockMass p R x := by
  apply sum_pos'
  · exact fun y _ => by split <;> simp [hp y]
  exact ⟨x,mem_univ _,by simp [hr.refl x,hx]⟩

private theorem class_average (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (R : Ω → Ω → Prop) (hr : Equivalence R) (f : Ω → ℝ) :
    (∑ x, p x * f x) =
      ∑ x, p x * ∑ y, if R x y then p y / blockMass p R x * f y else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have hc : (∑ x, p x * (if R x y then p y / blockMass p R x * f y else 0)) =
      blockMass p R y * (p y / blockMass p R y * f y) := by
    conv_rhs => lhs; unfold blockMass
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases h : R x y
    · rw [ite_eq_left h,ite_eq_left (hr.symm h),blockMassEq p R hr h]
    · simp [h,show ¬ R y x from fun e => h (hr.symm e)]
  rw [hc]
  rcases (hp y).eq_or_lt with h|h
  · simp [←h]
  rw [← mul_assoc,mul_div_cancel₀ _ (mass_pos_at p hp R hr y h).ne']

def sameOutcome {ι : Type*} (o : Ω → ι) (x y : Ω) := o x = o y

omit [Fintype Ω] in
private theorem sameOutcome_equiv {ι : Type*} (o : Ω → ι) : Equivalence (sameOutcome o) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h e => Eq.trans h e⟩

def reverseEntropy {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  -∑ a, q a * log (q a)

/-- The average of the actual conditional laws, also for laws with zero entries. -/
theorem reverseEntropy_identity {ι : Type*} [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (R : Ω → Ω → Prop) (hr : Equivalence R) (o : Ω → ι) :
    partitionEntropy p (joint (sameOutcome o) R) - partitionEntropy p R =
    ∑ x, p x * reverseEntropy (reverseAtom p R o x) := by
  let T := joint (sameOutcome o) R
  have ht := jointEquiv _ _ (sameOutcome_equiv o) hr
  let f := fun y => log (blockMass p R y) - log (blockMass p T y)
  have e : partitionEntropy p (joint (sameOutcome o) R) - partitionEntropy p R =
      ∑ y, p y * f y := by
    unfold partitionEntropy f T
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    ring
  rw [e,class_average p hp R hr f]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold reverseEntropy
  conv_rhs =>
    arg 1
    arg 2
    ext a
    lhs
    unfold reverseAtom
    rw [div_eq_mul_inv, sum_mul]
    simp only [← div_eq_mul_inv]
  simp_rw [sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun (a : ι) (y : Ω) =>
    (if R x y ∧ o y = a then p y else 0) / blockMass p R x *
      log (reverseAtom p R o x a)), ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : R x y
  · rcases (hp y).eq_or_lt with h0|h0
    · simp [←h0]
    rw [ite_eq_left h]
    have eo : reverseAtom p R o x (o y) = blockMass p T y / blockMass p R y := by
      unfold reverseAtom
      rw [blockMassEq p R hr h]
      congr 1
      unfold blockMass
      apply sum_congr rfl
      intro z _
      have eq : R x z ↔ R y z :=
        ⟨fun m => hr.trans (hr.symm h) m,fun m => hr.trans h m⟩
      simp [T,joint,sameOutcome,eq,and_comm,eq_comm]
    rw [sum_eq_single (o y)]
    · rw [ite_eq_left (show R x y ∧ o y = o y from ⟨h,rfl⟩),eo,blockMassEq p R hr h,
        log_div (mass_pos_at p hp T ht y h0).ne' (mass_pos_at p hp R hr y h0).ne']
      unfold f
      ring
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [h]

/-- Outcomes may be relabelled within a history. The two-free case
records the zero difference first, then the two opposite signs. -/
inductive ReverseStep where
  | forced
  | fair
  | bothFree (P : ℝ)

def stepProb : ReverseStep → Fin 3 → ℝ
  | .forced => fun i => if i = 0 then 1 else 0
  | .fair => fun i => if i = 2 then 0 else 1/2
  | .bothFree P => fun i => if i = 0 then P else (1-P)/2

def stepCredit : ReverseStep → ℝ
  | .forced => 0
  | .fair => log 2
  | .bothFree P => -P * log P - (1-P) * log ((1-P)/2)

theorem step_entropy (s : ReverseStep) : reverseEntropy (stepProb s) = stepCredit s := by
  unfold reverseEntropy
  rw [Fin.sum_univ_three]
  cases s with
  | forced => norm_num [stepProb,stepCredit]
  | fair =>
    have hl : log (1/2) = -log 2 := by rw [one_div, log_inv]
    norm_num [stepProb,stepCredit,hl,log_inv]
    ring
  | bothFree P =>
    norm_num [stepProb,stepCredit]
    ring

/-- Finite transition data. The prescribed probabilities are checked only
on the positive support. Outcome names can depend on the history. -/
structure ReverseObservation (p : Ω → ℝ) (d : Ω → ℕ → ℚ) (i : ℕ) where
  R : Ω → Ω → Prop
  history : Equivalence R
  later : ∀ x y, R x y → ∀ j, i < j → d x j = d y j
  outcome : Ω → Fin 3
  code : ∀ x y, 0 < p x → 0 < p y → R x y → (outcome x = outcome y ↔ d x i = d y i)
  law : Ω → ReverseStep
  atoms : ∀ x, 0 < p x → ∀ a, reverseAtom p R outcome x a = stepProb (law x) a

def sameSuffix (d : Ω → ℕ → ℚ) (i : ℕ) (x y : Ω) : Prop :=
  ∀ j, i < j → d x j = d y j

omit [Fintype Ω] in
private theorem suffix_equiv (d : Ω → ℕ → ℚ) (i : ℕ) : Equivalence (sameSuffix d i) :=
  ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
    fun h e j hj => (h j hj).trans (e j hj)⟩

/-- Older coordinates need no sampler and can receive credit zero. -/
def admitsCredit (p : Ω → ℝ) (d : Ω → ℕ → ℚ) (i : ℕ) (c : ℝ) : Prop :=
  c ≤ 0 ∨ ∃ s : ReverseObservation p d i, c ≤ ∑ x, p x * stepCredit (s.law x)

theorem reverseStep_exact (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Ω → ℕ → ℚ) (i : ℕ) (s : ReverseObservation p d i) :
    partitionEntropy p (joint (sameOutcome (fun x => d x i)) s.R) -
      partitionEntropy p s.R = ∑ x, p x * stepCredit (s.law x) := by
  have he : partitionEntropy p (joint (sameOutcome (fun x => d x i)) s.R) =
      partitionEntropy p (joint (sameOutcome s.outcome) s.R) := by
    rw [← entropy_on_support p hp _, ← entropy_on_support p hp _]
    congr 1
    funext x y
    exact propext ⟨fun h => ⟨(s.code _ _ x.property y.property h.2).mpr h.1,h.2⟩,
      fun h => ⟨(s.code _ _ x.property y.property h.2).mp h.1,h.2⟩⟩
  rw [he,reverseEntropy_identity p hp _ s.history]
  apply sum_congr rfl
  intro x _
  rcases (hp x).eq_or_lt with zero|pos
  · simp [← zero]
  rw [show reverseAtom p s.R s.outcome x = stepProb (s.law x) from
    funext (s.atoms x pos),step_entropy]

theorem reverseStep_lower (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Ω → ℕ → ℚ) (i : ℕ) {c : ℝ} (hc : admitsCredit p d i c) :
    c ≤ partitionEntropy p (joint (sameOutcome (fun x => d x i)) (sameSuffix d i)) -
      partitionEntropy p (sameSuffix d i) := by
  rcases hc with hc|⟨s,h⟩
  · have h := conditioning_nonnegative_law p hp _ _ Eq
      (sameOutcome_equiv (fun x => d x i)) (suffix_equiv d i)
      (⟨fun _ => rfl, Eq.symm, Eq.trans⟩) (by
        intro x y e
        subst y
        exact (suffix_equiv d i).refl x)
    have eq : joint (sameOutcome (fun x => d x i)) Eq = Eq := by
      funext x y
      apply propext
      exact ⟨fun e => e.2, fun e => ⟨congrArg (fun z => d z i) e,e⟩⟩
    rw [eq,sub_self] at h
    exact hc.trans h
  · rw [← reverseStep_exact p hp d i s] at h
    exact h.trans (conditioning_nonnegative_law p hp _ _ _
      (sameOutcome_equiv (fun x => d x i)) (suffix_equiv d i) s.history s.later)

def lacksPivot (U : Submodule ℚ (ℕ → ℚ)) (i : ℕ) : Prop :=
  ¬ ∃ v ∈ U, v i ≠ 0 ∧ ∀ j, i < j → v j = 0

def reverseHistory (d : Ω → ℕ → ℚ) (n k : ℕ) (x y : Ω) : Prop :=
  ∀ j, n ≤ j+k → d x j = d y j

omit [Fintype Ω] in
private theorem history_equiv (d : Ω → ℕ → ℚ) (n k : ℕ) :
    Equivalence (reverseHistory d n k) :=
  ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
    fun h e j hj => (h j hj).trans (e j hj)⟩

omit [Fintype Ω] in
private theorem history_step (d : Ω → ℕ → ℚ) {n k : ℕ} (hk : k < n) :
    reverseHistory d n (k+1) =
      joint (sameOutcome (fun x => d x (n-1-k))) (sameSuffix d (n-1-k)) := by
  funext x y
  apply propext
  constructor
  · exact fun h => ⟨h _ (by omega),fun j hj => h j (by omega)⟩
  · intro h j hj
    by_cases e : j = n-1-k
    · subst j
      exact h.1
    exact h.2 j (by omega)

/-- The missing-pivot inequality of branching.tex §2, using measured
ternary transitions rather than assuming an entropy inequality. Coordinates
are indexed from zero and padded by zero after the last active coordinate. -/
theorem reverseEntropy_bound (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (d : Ω → ℕ → ℚ) (n : ℕ)
    (pad : ∀ x j, n ≤ j → d x j = 0)
    (U : Submodule ℚ (ℕ → ℚ)) (credit : ℕ → ℝ)
    (hc : ∀ i < n, admitsCredit p d i (credit i)) :
    (∑ i ∈ range n, if lacksPivot U i then credit i else 0) ≤
      partitionEntropy p (fun x y => d x - d y ∈ U) := by
  let Q := fun x y => d x - d y ∈ U
  have hq : Equivalence Q := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp [Q]
    · intro x y h
      simpa [Q] using U.neg_mem h
    · intro x y z h e
      simpa [Q] using U.add_mem h e
  let A := reverseHistory d n
  let m := fun k => k < n ∧ lacksPivot U (n-1-k)
  have h0 : ∀ x y, A 0 x y := by
    intro x y j hj
    rw [pad x j (by omega),pad y j (by omega)]
  have hn : ∀ x y, A n x y → Q x y := by
    intro x y h
    have e : d x = d y := funext (fun j => h j (by omega))
    simp [Q,e]
  have refineA : ∀ i x y, A (i+1) x y → A i x y :=
    fun i x y h j hj => h j (by omega)
  have reveal : ∀ i, m i → ∀ x y, Q x y → A i x y → A (i+1) x y := by
    intro i hi x y eq h
    have he := missingReveals (n-1-i) d U hi.2 (u := x) (v := y) eq
      (fun j hj => h j (by omega))
    rw [show A (i+1) = _ from history_step d hi.1]
    exact ⟨he,fun j hj => h j (by omega)⟩
  have key := quotientChain_nonnegative_law p hp hp1 Q hq n A
    (history_equiv d n) h0 hn refineA m reveal
  refine le_trans ?_ key
  rw [← sum_range_reflect (fun i => if lacksPivot U i then credit i else 0) n]
  apply sum_le_sum
  intro k hk
  have hkn := mem_range.mp hk
  have e : A k = sameSuffix d (n-1-k) := by
    funext x y
    exact propext ⟨fun h j hj => h j (by omega),fun h j hj => h j (by omega)⟩
  rw [e,show A (k+1) = _ from history_step d hkn]
  simp only [m,hkn,true_and]
  split
  · exact reverseStep_lower p hp d _ (hc _ (by omega))
  · exact le_rfl


/-- A full sampling step includes the actual bits of fixed children. -/
inductive ReverseChildren where
  | fixed (left right : Bool)
  | freeLeft (right : Bool)
  | freeRight (left : Bool)
  | freePair (P : ℝ) (lo : 0 ≤ P) (hi : P ≤ 1)

def childStep : ReverseChildren → ReverseStep
  | .fixed _ _ => .forced
  | .freeLeft _ | .freeRight _ => .fair
  | .freePair P _ _ => .bothFree P

/-- A free parent is represented by none. In the two-free case, label one
means the right bit is one and the left bit is zero. -/
def nextRepresentative : ReverseChildren → Fin 3 → Option Bool
  | .fixed x _ | .freeRight x => fun _ => some x
  | .freeLeft _ => fun a => some (decide (a ≠ 0))
  | .freePair _ _ _ => fun a => if a = 0 then none else some (decide (a = 2))

def chosenDifference : ReverseChildren → Fin 3 → ℚ
  | .fixed x y => fun _ => (if y then 1 else 0) - (if x then 1 else 0)
  | .freeLeft y => fun a => (if y then 1 else 0) - (if a = 0 then 0 else 1)
  | .freeRight x => fun a => (if a = 0 then 0 else 1) - (if x then 1 else 0)
  | .freePair _ _ _ => fun a => if a = 0 then 0 else if a = 1 then 1 else -1

theorem childStep_nonneg (s : ReverseChildren) (a : Fin 3) :
    0 ≤ stepProb (childStep s) a := by
  cases s with
  | freePair P lo hi =>
    simp only [childStep,stepProb]
    split
    · exact lo
    · exact div_nonneg (sub_nonneg.mpr hi) (by norm_num)
  | _ => simp only [childStep,stepProb]; split <;> norm_num

theorem childStep_sum (s : ReverseChildren) : ∑ a, stepProb (childStep s) a = 1 := by
  rw [Fin.sum_univ_three]
  cases s <;> norm_num [childStep,stepProb]; ring

theorem chosenDifference_injective (s : ReverseChildren) (a b : Fin 3)
    (ha : 0 < stepProb (childStep s) a) (hb : 0 < stepProb (childStep s) b) :
    a = b ↔ chosenDifference s a = chosenDifference s b := by
  cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [childStep,stepProb,chosenDifference] at * <;> linarith


/-- The probability update for one more reverse step. All null branches are
retained, so this has a uniform product type even for a forced difference. -/
def reverseLift (p : Ω → ℝ) (s : Ω → ReverseChildren) (z : Ω × Fin 3) : ℝ :=
  p z.1 * stepProb (childStep (s z.1)) z.2

omit [Fintype Ω] in
theorem lift_nonnegative (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (s : Ω → ReverseChildren)
    (z : Ω × Fin 3) : 0 ≤ reverseLift p s z :=
  mul_nonneg (hp _) (childStep_nonneg _ _)

omit [Fintype Ω] in
private theorem lift_pos (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (s : Ω → ReverseChildren)
    {z : Ω × Fin 3} (h : 0 < reverseLift p s z) :
    0 < p z.1 ∧ 0 < stepProb (childStep (s z.1)) z.2 := by
  exact ⟨pos_of_mul_pos_left h (childStep_nonneg _ _), pos_of_mul_pos_right h (hp _)⟩

theorem reverseLift_sum (p : Ω → ℝ) (s : Ω → ReverseChildren) (f : Ω → ℝ) :
    (∑ z, reverseLift p s z * f z.1) = ∑ x, p x * f x := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [reverseLift,← sum_mul,← mul_sum,childStep_sum,mul_one]

theorem reverseLift_total (p : Ω → ℝ) (s : Ω → ReverseChildren) :
    (∑ z, reverseLift p s z) = ∑ x, p x := by
  simpa using reverseLift_sum p s (fun _ => 1)

private theorem lift_history_mass (p : Ω → ℝ) (s : Ω → ReverseChildren)
    (R : Ω → Ω → Prop) (z : Ω × Fin 3) :
    blockMass (reverseLift p s) (fun x y => R x.1 y.1) z = blockMass p R z.1 := by
  simpa [blockMass,mul_ite] using reverseLift_sum p s (fun x => if R z.1 x then 1 else 0)

private theorem lift_history_atom (p : Ω → ℝ) (s : Ω → ReverseChildren)
    (R : Ω → Ω → Prop) (o : Ω → Fin 3) (z : Ω × Fin 3) (a : Fin 3) :
    reverseAtom (reverseLift p s) (fun x y => R x.1 y.1) (fun y => o y.1) z a =
      reverseAtom p R o z.1 a := by
  unfold reverseAtom
  rw [lift_history_mass]
  congr 1
  have aux := reverseLift_sum p s (fun x => if R z.1 x ∧ o x = a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at aux
  apply Eq.trans _ (Eq.trans aux _)
  all_goals
    apply sum_congr rfl
    intro x _
    split <;> simp_all only

theorem reverseLift_atom (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (s : Ω → ReverseChildren)
    (z : Ω × Fin 3) (h : 0 < reverseLift p s z) (a : Fin 3) :
    reverseAtom (reverseLift p s) (sameOutcome Prod.fst) Prod.snd z a =
      stepProb (childStep (s z.1)) a := by
  have hx := (lift_pos p hp s h).1
  have he : blockMass (reverseLift p s) (sameOutcome Prod.fst) z = p z.1 := by
    apply Eq.trans (lift_history_mass p s Eq z)
    simp [blockMass]
  unfold reverseAtom
  rw [he,Fintype.sum_prod_type]
  have he2 : (∑ x, ∑ b, if z.1 = x ∧ b = a then reverseLift p s (x,b) else 0) =
      reverseLift p s (z.1,a) := by
    simp [ite_and]
  refine Eq.trans ?_ (mul_div_cancel_left₀ _ hx.ne')
  congr 1
  refine Eq.trans ?_ he2
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro b _
  by_cases h : z.1 = x ∧ b = a <;> simp [sameOutcome,h]


def prependCoord (d : Ω → ℕ → ℚ) (s : Ω → ReverseChildren)
    (z : Ω × Fin 3) : ℕ → ℚ
  | 0 => chosenDifference (s z.1) z.2
  | i+1 => d z.1 i

/-- This step earns its expected entropy, conditional on the entire past
of the reverse sampler, which may include more than the visible suffix. -/
theorem admitsCredit_now (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Ω → ℕ → ℚ) (s : Ω → ReverseChildren) :
    admitsCredit (reverseLift p s) (prependCoord d s) 0
      (∑ x, p x * stepCredit (childStep (s x))) := by
  right
  refine ⟨⟨sameOutcome Prod.fst, sameOutcome_equiv _, ?_, Prod.snd, ?_,
    fun z => childStep (s z.1), reverseLift_atom p hp s⟩, ?_⟩
  · intro x y h j hj
    change x.1 = y.1 at h
    cases j with
    | zero => omega
    | succ j => simp [prependCoord,h]
  · intro x y hx hy h
    change x.1 = y.1 at h
    have px := (lift_pos p hp s hx).2
    rw [h] at px
    simp only [prependCoord,h]
    exact chosenDifference_injective _ _ _ px (lift_pos p hp s hy).2
  · exact (reverseLift_sum p s (fun x => stepCredit (childStep (s x)))).symm.le

/-- Further sampling to the left preserves every already earned credit. -/
theorem admitsCredit_lift (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Ω → ℕ → ℚ) (s : Ω → ReverseChildren) (i : ℕ) (c : ℝ)
    (hc : admitsCredit p d i c) :
    admitsCredit (reverseLift p s) (prependCoord d s) (i+1) c := by
  rcases hc with h|⟨u,hu⟩
  · exact Or.inl h
  right
  refine ⟨⟨fun x y => u.R x.1 y.1,
    ⟨fun _ => u.history.refl _, fun h => u.history.symm h, fun h e => u.history.trans h e⟩,
    ?_, fun x => u.outcome x.1, ?_, fun x => u.law x.1, ?_⟩, ?_⟩
  · intro x y h j hj
    cases j with
    | zero => omega
    | succ j => exact u.later _ _ h j (by omega)
  · intro x y hx hy h
    exact u.code _ _ (lift_pos p hp s hx).1 (lift_pos p hp s hy).1 h
  · intro x hx a
    exact (lift_history_atom p s u.R u.outcome x a).trans
      (u.atoms _ (lift_pos p hp s hx).1 a)
  · exact hu.trans_eq (reverseLift_sum p s (fun x => stepCredit (u.law x))).symm


/-- A history-dependent reverse program. The state may store all fixed
representatives, the prescribed threshold and auxiliary latent labels. -/
structure ReverseAction (S : Type*) where
  children : S → ReverseChildren
  update : S → Option Bool → S

structure ReverseProcess (S : Type*) where
  sample : Type
  finite : Fintype sample
  p : sample → ℝ
  state : sample → S
  d : sample → ℕ → ℚ
  length : ℕ
  pad : ∀ x j, length ≤ j → d x j = 0
  credit : ℕ → ℝ
  nonneg : ∀ x, 0 ≤ p x
  normalized : letI := finite; ∑ x, p x = 1
  earned : letI := finite; ∀ i < length, admitsCredit p d i (credit i)

attribute [instance] ReverseProcess.finite

variable {S : Type*}

def reverseStart (s : S) : ReverseProcess S where
  sample := Unit
  finite := inferInstance
  p := fun _ => 1
  state := fun _ => s
  d := fun _ _ => 0
  length := 0
  pad := by intros; rfl
  credit := fun _ => 0
  nonneg := fun _ => zero_le_one
  normalized := by simp
  earned := by simp

def reverseAdvance (r : ReverseProcess S) (a : ReverseAction S) : ReverseProcess S where
  sample := r.sample × Fin 3
  finite := inferInstance
  p := reverseLift r.p (a.children ∘ r.state)
  state := fun z => a.update (r.state z.1)
    (nextRepresentative (a.children (r.state z.1)) z.2)
  d := prependCoord r.d (a.children ∘ r.state)
  length := r.length + 1
  pad := by
    intro x j hj
    cases j with
    | zero => omega
    | succ j => exact r.pad x.1 j (by omega)
  credit := fun
    | 0 => ∑ x, r.p x * stepCredit (childStep (a.children (r.state x)))
    | i+1 => r.credit i
  nonneg := lift_nonnegative _ r.nonneg _
  normalized := (reverseLift_total _ _).trans r.normalized
  earned := by
    intro i hi
    cases i with
    | zero => exact admitsCredit_now r.p r.nonneg r.d (a.children ∘ r.state)
    | succ i =>
      exact admitsCredit_lift r.p r.nonneg r.d (a.children ∘ r.state) i _
        (r.earned i (by omega))

def reverseRun (s : S) (actions : List (ReverseAction S)) : ReverseProcess S :=
  actions.foldl reverseAdvance (reverseStart s)

theorem reverseRun_length (s : S) (actions : List (ReverseAction S)) :
    (reverseRun s actions).length = actions.length := by
  suffices h : ∀ r : ReverseProcess S,
      (actions.foldl reverseAdvance r).length = r.length + actions.length by
    simpa [reverseRun,reverseStart] using h (reverseStart s)
  induction actions with
  | nil => simp
  | cons a actions ih =>
    intro r
    rw [List.foldl_cons,ih,List.length_cons]
    change r.length + 1 + actions.length = _
    omega

/-- The entire generated law satisfies the quotient bound simultaneously
for every subspace, with no hypothesis about its conditional probabilities. -/
theorem sampled_quotient_bound (r : ReverseProcess S) (U : Submodule ℚ (ℕ → ℚ)) :
    (∑ i ∈ range r.length, if lacksPivot U i then r.credit i else 0) ≤
      partitionEntropy r.p (fun x y => r.d x - r.d y ∈ U) :=
  reverseEntropy_bound _ r.nonneg r.normalized _ _ r.pad U _ r.earned


/-- Reveal a subsequence of the sampled differences in their original
order. Any earlier coordinates may be reconstructed from the final bits.
This covers omitted ancestors and active coordinates above old blocks. -/
theorem admitsCredit_projection (p : Ω → ℝ) (d v : Ω → ℕ → ℚ) (n : ℕ)
    (pad : ∀ x j, n ≤ j → v x j = 0) (i k : ℕ)
    (here : ∀ x, v x i = d x k)
    (later : ∀ j, i < j → j < n → ∃ l, k < l ∧ ∀ x, v x j = d x l)
    {c : ℝ} (h : admitsCredit p d k c) :
    admitsCredit p v i c := by
  rcases h with h|⟨s,h⟩
  · exact Or.inl h
  right
  refine ⟨⟨s.R,s.history,?_,s.outcome,?_,s.law,s.atoms⟩,h⟩
  · intro x y r j hj
    rcases lt_or_ge j n with hjn|hjn
    · obtain ⟨l,hl,e⟩ := later j hj hjn
      rw [e,e,s.later x y r l hl]
    · rw [pad x j hjn,pad y j hjn]
  · intro x y hx hy e
    rw [here,here]
    exact s.code x y hx hy e

/-- For a sampled recent coordinate, every later visible coordinate must
come from a later sampled coordinate. One may always assign zero credit. -/
def projectsCredit (r : ReverseProcess S) (v : r.sample → ℕ → ℚ) (n i : ℕ) (c : ℝ) :=
  c ≤ 0 ∨ ∃ k < r.length, c ≤ r.credit k ∧ (∀ x, v x i = r.d x k) ∧
    ∀ j, i < j → j < n → ∃ l, k < l ∧ ∀ x, v x j = r.d x l

theorem projected_quotient_bound (r : ReverseProcess S) (v : r.sample → ℕ → ℚ)
    (n : ℕ) (pad : ∀ x j, n ≤ j → v x j = 0)
    (U : Submodule ℚ (ℕ → ℚ)) (credit : ℕ → ℝ)
    (hc : ∀ i < n, projectsCredit r v n i (credit i)) :
    (∑ i ∈ range n, if lacksPivot U i then credit i else 0) ≤
      partitionEntropy r.p (fun x y => v x - v y ∈ U) := by
  apply reverseEntropy_bound _ r.nonneg r.normalized _ _ pad
  intro i hi
  rcases hc i hi with h|⟨k,hk,hc,here,later⟩
  · exact Or.inl h
  apply admitsCredit_projection r.p r.d v n pad i k here later
  rcases r.earned k hk with h|⟨u,h⟩
  · exact Or.inl (hc.trans h)
  · exact Or.inr ⟨u,hc.trans h⟩

/-- Only the two-free transition can leave the representative free.
This identity permits forgetting the actual signs in the state recursion. -/
def nextFreeProb : ReverseStep → ℝ
  | .forced | .fair => 0
  | .bothFree P => P

theorem forget_sign (s : ReverseChildren) (f : Bool → ℝ) :
    (∑ a, stepProb (childStep s) a * f (nextRepresentative s a).isSome) =
      nextFreeProb (childStep s) * f false + (1 - nextFreeProb (childStep s)) * f true := by
  rw [Fin.sum_univ_three]
  cases s <;> norm_num [childStep, stepProb, nextRepresentative, nextFreeProb] <;> ring

/-- The exact update of the expectation of any statistic which depends
only on the set of fixed representatives after the merge. -/
theorem reverse_fixed_update (r : ReverseProcess S) (a : ReverseAction S)
    (F : S → ℝ) (f : S → Bool → ℝ) (hf : ∀ s b, F (a.update s b) = f s b.isSome) :
    (∑ z, (reverseAdvance r a).p z * F ((reverseAdvance r a).state z)) =
    ∑ x, r.p x * (let P := nextFreeProb (childStep (a.children (r.state x)))
      P * f (r.state x) false + (1-P) * f (r.state x) true) := by
  change (∑ z : r.sample × Fin 3, reverseLift r.p (a.children ∘ r.state) z *
    F (a.update (r.state z.1) (nextRepresentative (a.children (r.state z.1)) z.2))) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [reverseLift,Function.comp_apply,hf,mul_assoc,← mul_sum,forget_sign]

end
end Rigidity
