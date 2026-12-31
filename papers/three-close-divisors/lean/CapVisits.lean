import CapHitPaths
namespace CapHistory
open Real MeasureTheory PowerGate AiryClock PDF
noncomputable section
variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

def scored (n i : ℕ) (u : Hist) :=
  ∀ j, j < n → 0 < scoreAt P (i+j) (u (n-1-j))

theorem timesMono (n i : ℕ) (u : Hist) {f g : Hist → ℝ} (hf : Pay f) (hg : Pay g)
    (ok : ∀ z, dropH n z = u → scored P n i z → f z ≤ g z) :
    times P n i u f ≤ times P n i u g := by
  induction n generalizing i u with
  | zero => exact ok u (dropZero _) (by intro j h;omega)
  | succ n ih =>
    have A (r : Hist → ℝ) (hr : Pay r) : Pay (fun s : ℝ =>
        scoreAt P i (u 0+s) * times P n (i+1) (nextTime u s) r) :=
      ((scorePay P i).comp (measurable_const.add measurable_id)).mul
        ((timeFn P n (i+1) hr).comp (nextTimeM.comp (measurable_const.prodMk measurable_id)))
    rw [times,times]
    apply integral_mono ((A f hf).int _) ((A g hg).int _)
    intro s
    by_cases z : scoreAt P i (u 0+s) = 0
    · simp [z]
    have hz := lt_of_le_of_ne ((scorePay P i).nn (u 0+s)) (Ne.symm z)
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply ih
    intro a eq h
    apply ok
    · rw [Nat.add_comm n 1,←dropDrop,eq,nextOld]
    rintro (_|j) w
    · have e : a n = u 0+s := by simpa [dropH,nextTime,push] using congrFun eq 0
      simpa [e] using hz
    · have r := h j (by omega)
      rw [show i+(j+1)=i+1+j by omega,show n+1-1-(j+1)=n-1-j by omega]
      exact r

lemma timesMul (n i : ℕ) (u : Hist) (r : ℝ) (f : Hist → ℝ) :
    times P n i u (fun z => r*f z) = r * times P n i u f := by
  induction n generalizing i u with
  | zero => rfl
  | succ n ih =>
    rw [times,times]
    simp_rw [ih]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_left_comm ..)

def clipped (k : ℕ) (m : ℝ) : ℕ → Hist → ℝ
  | 0,_ => 0
  | n+1,u => clipped k m n (dropH 1 u) +
      min 1 (exp (log (count (n+1) k)-m-1-u 0))

theorem clippedPay (k : ℕ) (m : ℝ) (n : ℕ) : Pay (clipped k m n) := by
  induction n with
  | zero => exact Pay.const le_rfl
  | succ n ih =>
    apply (ih.comp (dropMeas 1)).add
    apply Pay.unit
    · exact measurable_const.min ((measurable_const.sub (measurable_pi_apply 0)).exp)
    · exact fun h => ⟨le_min zero_le_one (exp_pos _).le,min_le_left _ _⟩

theorem clippedEq (k : ℕ) (m : ℝ) (n : ℕ) (u : Hist)
    (h : ∀ r, r < n → log (count (r+1) k)-m-1 ≤ u (n-1-r)) :
    clipped k m n u = wallVisits k m n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have v := h n (by omega)
    rw [show n+1-1-n=0 by omega] at v
    rw [clipped,wallVisits,min_eq_right (exp_le_one_iff.mpr (sub_nonpos.mpr v))]
    rw [ih]
    intro r hr
    unfold dropH
    rw [show n-1-r+1=n+1-1-r by omega]
    exact h r (by omega)

variable {δ : ℝ} (D : Two v δ)
def exactWall (k : ℕ) (m : ℝ) :=
  ∀ r, r < D.J → D.wall (r+1) = log (count (r+1) k)-m-1

def visits (k : ℕ) (m : ℝ) (u : Hist) := clipped k m D.J (dropH (D.N-D.J) u)

lemma visitsPay (k : ℕ) (m : ℝ) : Pay (visits D k m) :=
  (clippedPay k m _).comp (dropMeas _)

lemma visitsEq (k : ℕ) (m : ℝ) (wall : exactWall D k m)
    (u : Hist) (h : scored D.plan D.N 0 u) :
    visits D k m u = wallVisits k m D.J (dropH (D.N-D.J) u) := by
  apply clippedEq
  intro r hr
  have z := h r (hr.trans D.early)
  rw [←wall r hr]
  unfold dropH
  have a := D.early
  rw [show D.J-1-r+(D.N-D.J)=D.N-1-r by omega]
  by_contra bad
  simp [scoreAt,Two.plan,Two.hard,hr,bad] at z

def visitPrice (k : ℕ) (w m : ℝ) (u : Hist) :=
  let O := visits D k m u
  1+3 * exp (-m) * coeff w * O + 3/2 * ((coeff w * O)*(coeff w * O))

lemma visitPay (k : ℕ) (w m : ℝ) (hw : 0 < w) : Pay (visitPrice D k w m) := by
  have c : 0 ≤ coeff w := by unfold coeff; positivity
  have p := visitsPay D k m
  have p' := (Pay.const c).mul p
  exact ((Pay.const zero_le_one).add
    ((Pay.const (show 0 ≤ 3 * exp (-m) * coeff w by positivity)).mul p)).add
      ((Pay.const (by norm_num : (0:ℝ) ≤ 3/2)).mul (p'.mul p'))

theorem hitBound (rate : v+2*δ ≤ 9867/10000) (T W w R m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hr : 0 ≤ R) (k : ℕ)
    (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (span : 6*(D.J-1) ≤ 11*k) (wall : exactWall D k m) (p : Trace)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (support : ∀ q, 0 < f q → ends W T D.N q)
    (occurs : ∀ q, 0 < f q → ∃ a ≤ D.J, cheap w R k a (back (D.N-a) q)) :
    paths D.plan D.N 0 p f ≤
      scale R B w m * times D.plan D.N 0 p.1 (visitPrice D k w m) := by
  apply (firstCheap D rate T W w R m B hw small hr k 0 D.N (zero_add _) budget p hf unit support
    (by
      intro q _ z
      obtain ⟨a,b,h⟩ := occurs q z
      exact ⟨a,Nat.zero_le _,b,h⟩)).trans
  have A := allPricePay hw hr m B k D.J D.N
  rw [timesThenMarks D.plan _ _ _ A,←timesMul]
  apply timesMono _ _ _ _
    (avgPay _ measurable_id measurable_const (f:=fun u h => allPrice w R m B k D.J D.N (u,h)) A)
    ((Pay.const (scaleNN hr B w m)).mul (visitPay D k w m hw))
  intro u _ z
  unfold allPrice visitPrice
  rw [avgMul]
  apply mul_le_mul_of_nonneg_left _ (scaleNN hr ..)
  have r := taxBound hw m k D.J D.N D.early.le span u p.2
  simp only [visitsEq D k m wall u z,hitTax,sq,id_eq] at r ⊢
  exact r
end
end CapHistory
#print axioms CapHistory.hitBound
