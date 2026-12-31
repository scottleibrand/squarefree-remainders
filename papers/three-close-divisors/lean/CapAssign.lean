import CapProduct
namespace CapHistory
open MeasureTheory Real Set PDF PowerGate AiryClock
noncomputable section

lemma scoreOne (j : ℕ) (u : ℝ) : scoreAt unscored.plan j u = 1 := by
  simp [scoreAt,Two.plan,Two.gates,unscored,Two.hard,Two.rate]

lemma savedMark (n j : ℕ) (p : Trace) (s y : ℝ) {g : ℝ → ℝ} (hg : Pay g)
    {f : Trace → ℝ} (hf : Pay f) :
    paths unscored.plan n j (advanceBy p s y) (fun q => g (q.2 n)*f q) =
      g y * paths unscored.plan n j (advanceBy p s y) f := by
  rw [← pathsMul]
  have pg := (hg.comp ((measurable_pi_apply n).comp
    (measurable_snd (α:=Hist)))).mul hf
  have py := (Pay.const (hg.nn y)).mul hf
  have h (q : Trace) (e : back n q = advanceBy p s y) : q.2 n = y := by
    simpa [back,dropH,advanceBy,push] using congrArg (fun a : Trace => a.2 0) e
  apply le_antisymm
  · exact pathsMono _ _ _ _ pg py (fun q e _ _ => by rw [h q e])
  exact pathsMono _ _ _ _ py pg (fun q e _ _ => by rw [h q e])

variable (a b : ℕ → ℝ)

/-- Number of ways to put the n newest marks into the boxes of S,
using each once when S has n elements. Read the oldest of them first. -/
def assign : ℕ → Finset ℕ → Trace → ℝ
  | 0,_,_ => 1
  | n+1,S,q => ∑ i ∈ S, inLabel (a i) (b i) (q.2 n) * assign n (S.erase i) q

lemma usePay (i n : ℕ) : Pay (fun q : Trace => inLabel (a i) (b i) (q.2 n)) :=
  (inPay ..).comp ((measurable_pi_apply n).comp measurable_snd)

lemma assignPay (n : ℕ) (S : Finset ℕ) : Pay (assign a b n S) := by
  induction n generalizing S with
  | zero => exact Pay.const zero_le_one
  | succ n ih =>
    simp only [show assign a b (n+1) S = fun q =>
        ∑ i ∈ S, inLabel (a i) (b i) (q.2 n) * assign a b n (S.erase i) q by funext; rw [assign]]
    exact Pay.sum S (fun i _ => (usePay a b i n).mul (ih _))

def branch (T : ℝ) (n : ℕ) (S : Finset ℕ) (q : Trace) :=
  terminal T q * assign a b n S q

lemma branchPay (T : ℝ) (n : ℕ) (S : Finset ℕ) : Pay (branch a b T n S) :=
  (terminalPay T).mul (assignPay a b n S)

lemma assignStep (T : ℝ) (n j : ℕ) (S : Finset ℕ) (p : Trace) (s y : ℝ) :
    paths unscored.plan n j (advanceBy p s y) (branch a b T (n+1) S) =
      ∑ i ∈ S, inLabel (a i) (b i) y *
        paths unscored.plan n j (advanceBy p s y) (branch a b T n (S.erase i)) := by
  let f := fun i (q : Trace) => inLabel (a i) (b i) (q.2 n) * branch a b T n (S.erase i) q
  have z : branch a b T (n+1) S = fun q => ∑ i ∈ S, f i q := by
    funext q
    unfold f branch
    rw [assign,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have m (i) (_ : i ∈ S) : Pay (f i) :=
    (usePay a b i n).mul (branchPay a b T n (S.erase i))
  rw [z,pathsSum _ _ _ _ _ m]
  exact Finset.sum_congr rfl fun i _ => savedMark n j p s y
    (inPay (a i) (b i)) (branchPay a b T n (S.erase i))

end
end CapHistory
#print axioms CapHistory.assignStep
