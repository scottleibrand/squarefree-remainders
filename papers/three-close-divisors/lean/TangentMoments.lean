import TangentScan
namespace Tangent
open Real MeasureTheory Set Finset
noncomputable section
variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}

/-- Number of arrivals, including the empty suffix. -/
def mass (b : Wall) (V : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => V
  | n+1 => after (b 0) (suffix b V n 0)

lemma futureDrop (b : Wall) (V : ℝ → ℝ) (k n i : ℕ) :
    future (slide b k) V n i = future b V n (k+i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [future,future,ih]
    rfl

lemma suffixMass (b : Wall) (V : ℝ → ℝ) (n i : ℕ) :
    mass (slide b (i+1)) V (n-i) = suffix b V n i := by
  unfold suffix
  generalize n-i=j
  cases j with
  | zero => rfl
  | succ j =>
    rw [mass,suffix,Nat.sub_zero,futureDrop,future]
    rfl

lemma massEq (h : EndLaw v η V) (b : Wall) (n : ℕ) (t : ℝ) :
    mass b V (n+1) t = Z b t V n := by
  rw [mass,baseInt,zAt b t h n 0 (Nat.zero_le _)]

lemma massEnv' (h : EndLaw v η V) (b : Wall) (n : ℕ) :
    Envelope (-(v-η)) (mass b V n) := by
  cases n with
  | zero => exact h.env
  | succ n => exact (suffixEnv b h n 0).right h.down _

def stamp (b : Wall) (d : ℝ) (i : ℕ) (y : ℝ) := weight d (max 0 (y-b i))

lemma stampEq (b : Wall) (d : ℝ) (i : ℕ) {x : ℝ} (hx : b i ≤ x) :
    stamp b d i x = weight d (x-b i) := by rw [stamp,max_eq_right (sub_nonneg.mpr hx)]

lemma stampLe (b : Wall) {d : ℝ} (hd : 0 ≤ d) (i : ℕ) (x : ℝ) :
    stamp b d i x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (le_max_left ..))

lemma stampEnv {s d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ} (e : Envelope s f) (b : Wall) (i : ℕ) :
    Envelope s (fun y => stamp b d i y * f y) :=
  e.lower ((show Measurable (stamp b d i) by unfold stamp weight;fun_prop).mul e.meas)
    (fun _ => mul_nonneg (exp_pos _).le (e.nn _))
    (fun x => mul_le_of_le_one_left (e.nn x) (stampLe b hd _ _))

def singleReward (b : Wall) (V : ℝ → ℝ) (d : ℝ) (n : ℕ) : Reward :=
  fun i y => stamp b d i y * mass (slide b (i+1)) V (n-(i+1)) y

def single (b : Wall) (V : ℝ → ℝ) (d : ℝ) (n : ℕ) :=
  scan b (singleReward b V d n) n 0

theorem singleEnv (h : EndLaw v η V) (b : Wall) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    Envelope (-(v-η)) (single b V d n) :=
  scanEnv h.down (A:=singleReward b V d n) (fun i => stampEnv hd (massEnv' h _ _) b i) b n 0

theorem singleEq (h : EndLaw v η V) (b : Wall) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (t : ℝ) :
    single b V d (n+1) t = first b t V d n := by
  rw [single,scanSum (A:=singleReward b V d (n+1)) h.down (fun i => stampEnv hd (massEnv' h _ _) b i)]
  refine sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  dsimp only [singleReward,massAt]
  rw [Nat.add_sub_add_right,suffixMass,stampEq b d i (le_of_lt hy)]
  ring

theorem singleBound (h : EndLaw v η V) (a : Barrier v η b) (n : ℕ) (t : ℝ) :
    single b V (4*η) n t ≤ firstLoss η * (1+max 0 (t-b 0)) * mass b V n t := by
  cases n with
  | zero =>
    exact mul_nonneg (mul_nonneg (firstPos a.small).le
      (add_nonneg zero_le_one (le_max_left ..))) (h.nn t)
  | succ n =>
    rw [singleEq h b (mul_nonneg (by norm_num) h.pos),massEq h]
    exact firstBound h a t n

def pairReward (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) : Reward :=
  fun i y => stamp b (8*η) i y * single (slide b (i+1)) V (4*η) (n-(i+1)) y

def pairs (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) :=
  scan b (pairReward b V η n) n 0

theorem pairEnv (h : EndLaw v η V) (b : Wall) (n : ℕ) (i : ℕ) :
    Envelope (-(v-η)) (pairReward b V η n i) :=
  stampEnv (mul_nonneg (by norm_num) h.pos)
    (singleEnv h _ (mul_nonneg (by norm_num) h.pos) _) b i

theorem pairsEnv (h : EndLaw v η V) (b : Wall) (n : ℕ) :
    Envelope (-(v-η)) (pairs b V η n) :=
  scanEnv h.down (pairEnv h b n) b n 0
end
end Tangent
#print axioms Tangent.singleBound
