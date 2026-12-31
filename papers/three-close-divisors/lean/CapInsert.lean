import CapVisits
namespace CapHistory
open Real MeasureTheory Set PowerGate AiryClock PDF
noncomputable section
variable {v δ : ℝ} (D : Two v δ)

def insertGate (a : ℕ) (ha : a ≤ D.J) : Two v δ := {D with j:=a,mark:=ha}

def extra (a : ℕ) (t : ℝ) := exp (-δ*|t-D.wall a|)

def bonus (a i : ℕ) (p : Trace) :=
  if i<a then extra D a (p.1 (D.N-a)) else 1

lemma bonusPay (a i : ℕ) : Pay (bonus D a i) := by
  unfold bonus
  by_cases z : i < a
  · simp only [z,ite_true]
    apply Pay.unit
    · unfold extra; fun_prop
    · intro p
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.hd) (abs_nonneg _))⟩
  simp only [z,ite_false]
  exact Pay.const zero_le_one

lemma splitScore (base : D.j = 0) (a : ℕ) (ha : a ≤ D.J) (i : ℕ) (t : ℝ) :
    scoreAt (insertGate D a ha).plan i t =
      scoreAt D.plan i t * (if i+1 = a then extra D a t else 1) := by
  have e (E : Two v δ) : scoreAt E.plan i t = E.hard i t *
      exp (-(if i+1=E.N ∨ i+1=E.j then δ else 0)*|t-E.center i|) := by
    simp only [scoreAt,Two.plan,Two.gates,Two.drop]
  rw [e,e]
  change D.hard i t * exp (-(if i+1=D.N ∨ i+1=a then δ else 0)*|t-D.center i|) = _
  by_cases z : i+1=a
  · subst a
    have q : i+1 ≠ D.N := ne_of_lt (ha.trans_lt D.early)
    simp [Two.center,base,q,extra]
  simp [base,z]

lemma bonusStep (a i n : ℕ) (last : i+(n+1)=D.N) (q : Trace) :
    bonus D a i q = (if i+1=a then extra D a (q.1 n) else 1) * bonus D a (i+1) q := by
  unfold bonus
  by_cases z : i+1=a
  · subst a
    simp [show D.N-(i+1)=n by omega]
  by_cases y : i<a
  · simp [z,y,show i+1<a by omega]
  simp [z,y,show ¬i+1<a by omega]

/-- The inserted mark is integrated over all scored gaps, not only
over the portion ending at the marked slot. -/
theorem insertIdentity (base : D.j=0) (a : ℕ) (ha : a ≤ D.J)
    (n i : ℕ) (last : i+n = D.N) (p : Trace) {f : Trace → ℝ} (hf : Pay f) :
    paths (insertGate D a ha).plan n i p f =
    paths D.plan n i p (fun q => bonus D a i q * f q) := by
  induction n generalizing i p with
  | zero =>
    have h := D.early
    simp [paths,bonus,show ¬i<a by omega]
  | succ n ih =>
    rw [paths,paths]
    change (∫ s, _ ∂(delay D.plan.pos).law) = _
    apply integral_congr_ae
    filter_upwards with s
    rw [splitScore D base]
    let c := if i+1=a then extra D a (p.1 0+s) else 1
    have nn : 0 ≤ c := by unfold c extra;split <;> positivity
    have eq (y) : paths D.plan n (i+1) (advanceBy p s y) (fun q => bonus D a i q*f q) =
        c * paths (insertGate D a ha).plan n (i+1) (advanceBy p s y) f := by
      rw [ih (i+1) (by omega),←pathsMul]
      have z (q) (t : back n q = advanceBy p s y) :
          bonus D a i q*f q = c*(bonus D a (i+1) q*f q) := by
        have r : q.1 n = p.1 0+s := by
          simpa [back,dropH,advanceBy,nextTime,push] using congrFun (congrArg Prod.fst t) 0
        rw [bonusStep D a i n last q,r,mul_assoc]
      have b := (bonusPay D a i).mul hf
      have d := (Pay.const nn).mul ((bonusPay D a (i+1)).mul hf)
      exact le_antisymm (pathsMono D.plan _ _ _ b d (fun q t _ _ => (z q t).le))
        (pathsMono D.plan _ _ _ d b (fun q t _ _ => (z q t).ge))
    simp_rw [eq,integral_const_mul]
    exact mul_assoc ..

theorem insertBound (base : D.j=0) (a : ℕ) (ha : a ≤ D.J) (pos : 0 < a)
    (p : Trace) {f : Trace → ℝ} (hf : Pay f)
    (nearWall : ∀ q, 0 < f q → |q.1 (D.N-a)-D.wall a| ≤ 1) :
    paths D.plan D.N 0 p f ≤ exp δ * paths (insertGate D a ha).plan D.N 0 p f := by
  rw [insertIdentity D base a ha _ _ (zero_add _) _ hf,←pathsMul]
  apply pathsMono D.plan _ _ _ hf ((Pay.const (exp_pos _).le).mul ((bonusPay D a 0).mul hf))
  intro q _ _ _
  by_cases h : 0 < f q
  · rw [←mul_assoc,bonus,ite_eq_left_iff.mpr (fun h => (h pos).elim),extra,←exp_add]
    apply le_mul_of_one_le_left h.le
    apply one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left (nearWall q h) D.hd]
  rw [le_antisymm (not_lt.mp h) (hf.nn q)]
  simp
end
end CapHistory
#print axioms CapHistory.insertIdentity
#print axioms CapHistory.insertBound
