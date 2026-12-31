import CapInsert
namespace CapHistory
open Real MeasureTheory Set PowerGate AiryClock PDF StefGeom
noncomputable section

def baseModel (w : ℝ) (hw : 0 < w) (k n : ℕ) : Model where
  seed := Icc (-w) w
  compact := isCompact_Icc
  positive := by unfold length;rw [volume_real_Icc];exact lt_max_of_lt_left (by linarith)
  K := k
  horizon := n

lemma opposite {s : Word} {n k : ℕ} (h : s ∈ words n k) :
    s.map Neg.neg ∈ words n k := by
  rw [exactly] at h ⊢
  induction s generalizing n k with
  | nil => exact h
  | cons a s ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.map_cons,valid]
      rcases h with ⟨rfl,h⟩|⟨q,b,h⟩
      · exact Or.inl ⟨neg_zero,ih h⟩
      exact Or.inr ⟨by rcases q with rfl|rfl <;> simp,b,ih h⟩

lemma oppositeDot (s : Word) (h : Hist) : dot (s.map Neg.neg) h = -dot s h := by
  induction s generalizing h with
  | nil => simp [dot]
  | cons a s ih => simp [dot,ih,neg_add_rev,add_comm]

theorem baseHit (w : ℝ) (hw : 0 < w) (k n j : ℕ) (p : Trace) :
    p.2 0 ∈ (baseModel w hw k n).build j (dropH 1 p.2) k ↔ hitAt w k j p.2 := by
  rw [window]
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨_,opposite hs,?_⟩
    rw [oppositeDot,←sub_eq_add_neg,abs_le]
    exact h
  rintro ⟨s,hs,h⟩
  refine ⟨_,opposite hs,?_⟩
  rw [oppositeDot,sub_neg_eq_add]
  exact abs_le.mp h

def silent (w : ℝ) (k j : ℕ) (p : Trace) :=
  ∀ l r, l+1+r=j → ¬hitAt w k l (dropH r p.2)

theorem silence (w : ℝ) (hw : 0 < w) (k j : ℕ) (p : Trace) (h : silent w k j p) :
    (baseModel w hw k j).clear 0 j p.2 := by
  intro a r z
  have t := mt (baseHit w hw k j a (back r p)).mp (h a r z)
  change dropH r p.2 0 ∉ (baseModel w hw k j).build a (dropH 1 (dropH r p.2)) k at t
  rw [dropDrop,Nat.add_comm 1 r] at t
  simpa [baseModel,dropH] using t

def deadline (k j : ℕ) (m : ℝ) := log (count j k)-m

def miss (w m : ℝ) (k j N : ℕ) (q : Trace) :=
  silent w k j (back (N-j) q) ∧
    q.1 (N-j) ∈ Icc (deadline k j m-1) (deadline k j m)

def missCost (w t m : ℝ) :=
  30*(1+63/50*((2*w^3/3)/(exp t)^3)) * exp ((-m-log (2*w))/8)

lemma missCostNN {w : ℝ} (hw : 0 < w) (t m : ℝ) : 0 ≤ missCost w t m := by
  unfold missCost; positivity

variable {v δ : ℝ} (D : Two v δ)

lemma silentBound (rate : v+2*δ ≤ 9867/10000) (w m : ℝ) (hw : 0 < w) (k j : ℕ)
    (cut : j ≤ D.N) (p : Trace)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (support : ∀ q, 0 < f q → miss w m k j D.N q) :
    paths D.plan D.N 0 p f ≤ D.plan.norm D.N 0 (p.1 0) * missCost w (p.1 0) m := by
  let M := baseModel w hw k j
  let L := deadline k j m
  let e := D.N-j
  have tot : j+e = D.N := Nat.add_sub_of_le cut
  have last : (D.gates (0+(e+j))).rate = v := by
    simp [show e+j=D.N by omega,Two.gates,Two.rate,not_lt.mpr (D.mark.trans D.early.le)]
  let F := fun a => paths D.plan e j a f
  have pay := pathFn D.plan e j hf
  have lim (a : Trace) : F a ≤ D.plan.norm e (0+j) (a.1 0) := by
    have r := pathsMono D.plan e j a hf (Pay.const zero_le_one) (fun q _ _ _ => unit q)
    simpa [pathsConst,F] using r
  have yes (a : Trace) (z : 0 < F a) : a.1 0 ≤ L ∧ M.clear 0 j a.2 := by
    by_contra bad
    apply (not_le.mpr z)
    apply pathsZero D.plan e j a hf
    intro q old _ _ v
    obtain ⟨s,t⟩ := support q v
    have h : back (D.N-j) q = a := old
    rw [h] at s
    apply bad
    refine ⟨?_,silence w hw k j a s⟩
    rw [← h]
    simpa [back,dropH,L] using t.2
  have eq : paths D.plan D.N 0 p f = paths D.plan j 0 p F := by
    simpa only [tot,zero_add] using tower D.plan j e 0 p f
  rw [eq]
  by_cases ht : p.1 0 ≤ L
  · apply (M.liveDom D.plan L e j 0 0 p (Nat.zero_add j).le last pay lim
      (fun q _ _ _ h => yes q h)).trans
    have r := M.firstPhase D rate (p.1 0) m ht e (by show e+j=D.N;omega)
    rw [M.live_eq D.plan _ e M.horizon 0 (p.1 0) (initial (p.1 0)) rfl (Nat.zero_add j).le last] at r
    have a : M.pass D.plan L e j 0 0 p =
        M.live D.plan L e M.horizon 0 0 (p.1 0) (initial (p.1 0)).2.1 :=
      livePad D.plan M L e j 0 0 (p.1 0) p.2 _ (fun _ h => (Nat.not_lt_zero _ h).elim)
    rw [a]
    apply r.trans
    have width : length M.seed = 2*w := by
      change volume.real (Icc (-w) w) = _
      rw [volume_real_Icc,max_eq_left (by linarith)];ring
    have momentEq : moment M.seed = 2*w^3/3 := centered w hw.le
    rw [Model.startCost,momentEq,width,missCost,mul_assoc]
  apply (pathsZero D.plan j 0 p pay (fun q _ h _ u => ht (h.trans (yes q u).1))).trans
  exact mul_nonneg (Model.normBounds D.plan ..).1 (missCostNN hw ..)

theorem missBound (base : D.j=0) (rate : v+2*δ ≤ 9867/10000)
    (w m : ℝ) (hw : 0 < w) (k j : ℕ) (wall : exactWall D k m)
    (pos : 0 < j) (cut : j ≤ D.J) (p : Trace)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (support : ∀ q, 0 < f q → miss w m k j D.N q) :
    paths D.plan D.N 0 p f ≤ exp δ *
      ((insertGate D j cut).plan.norm D.N 0 (p.1 0) * missCost w (p.1 0) m) := by
  have eq : D.wall j = deadline k j m - 1 := by
    simpa only [Nat.sub_add_cancel pos,deadline] using wall (j-1) (by omega)
  apply (insertBound D base j cut pos p hf (fun q h => ?_)).trans
  · exact mul_le_mul_of_nonneg_left
      (silentBound (insertGate D j cut) rate w m hw k j (cut.trans D.early.le) p hf unit support)
      (exp_pos _).le
  · have z := (support q h).2
    rw [eq,abs_le]
    constructor <;> linarith [z.1,z.2]
end
end CapHistory
#print axioms CapHistory.missBound
