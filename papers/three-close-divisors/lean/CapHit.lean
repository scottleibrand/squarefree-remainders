import CapLivePaths
namespace CapHistory
open Real Finset PowerGate PowerBoxes
noncomputable section

def hitAt (w : ℝ) (k n : ℕ) (h : Hist) :=
  ∃ s ∈ words n k, |h 0+dot s (dropH 1 h)| ≤ w

def spread (n : ℕ) (p : Trace) := ∑ j ∈ range n, |p.2 (j+1)|
def cheap (w R : ℝ) (k : ℕ) : ℕ → Trace → Prop
  | 0,_ => False
  | n+1,p => hitAt w k n p.2 ∧ spread n p + w ≤ R * exp (p.1 0)

lemma centerBound (s r : Word) (hr : r ∈ extWords s) (h : Hist) :
    |dot r h| ≤ ∑ j ∈ range s.length, |h j| := by
  induction s generalizing r h with
  | nil =>
    simp [extWords] at hr
    simp [hr,dot]
  | cons a s ih =>
    obtain ⟨b,hb,q,hq,rfl⟩ := (extMem ..).mp hr
    have z : |(b:ℝ)| ≤ 1 := by
      have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by
        unfold Triple.digit at hb
        split_ifs at hb <;> simp at hb <;> omega
      rcases hb' with rfl|rfl|rfl <;> norm_num
    rw [List.length_cons,sum_range_succ',add_comm,dot]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) z) (ih _ hq (dropH 1 h))

lemma freeClear {n k N : ℕ} {s : Word} (hs : s ∈ words n k)
    {w W : ℝ} (hw : 0 < w) (small : w < W/2) {p q : Trace}
    (hit : |p.2 0 + dot s (dropH 1 p.2)| ≤ w)
    (old : back N q = p) (ok : Free W (range (n+1+N)) q.2) :
    (seedAt s w hw p.2 N).clear 0 N q.2 := by
  intro a r z kill
  have e : dropH a (dropH (r+1) q.2) = p.2 := by
    rw [dropDrop,show a+(r+1)=N by omega]
    exact congrArg Prod.snd old
  rw [Nat.zero_add,← e] at kill
  rw [← e] at hit
  have f := later hs hw small (dropH (r+1) q.2) hit kill
  have g : push (q.2 r) (dropH (r+1) q.2) = dropH r q.2 := by
    funext j
    cases j with
    | zero => simp [dropH,push]
    | succ j =>
      change q.2 (j+(r+1)) = q.2 (j+1+r)
      rw [show j+(r+1)=j+1+r by omega]
  rw [g] at f
  rw [show n+1+N=n+1+a+1+r by omega] at ok
  exact f (freeDrop ok)

lemma payAt {n k : ℕ} {w m : ℝ} (hw : 0 < w) (h : Hist) (s : Word)
    (hs : s ∈ words n k) (hit : |h 0+dot s (dropH 1 h)| ≤ w) :
    1+exp (-2*m)*(energy w s (dropH 1 h) * discount k (changes s)) ≤
      chargeAll w m k (n+1) h := by
  unfold chargeAll
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have a : energy w s (dropH 1 h) * discount k (changes s) =
      discount k (changes s)*work w s h := by
    simp [work,trigger,near,sub_neg_eq_add,hit,mul_comm]
  rw [a,allWork]
  apply le_trans _ (le_add_of_nonneg_left ((allPay w hw k n).nn _))
  exact single_le_sum (f:=fun s => discount k (changes s)*work w s h)
    (fun r _ => mul_nonneg (discountPos ..).le ((workPay w hw r).nn h)) hs

variable {v δ : ℝ} (D : Two v δ)

theorem endRate {i n : ℕ} (last : i+n=D.N) :
    (D.gates (i+(0+n))).rate = v := by
  simp [last,Two.gates,Two.rate,not_lt.mpr (D.mark.trans D.early.le)]

lemma dotPad {h h' : Hist} (s : Word) (e : ∀ j < s.length, h j = h' j) :
    dot s h = dot s h' := by
  induction s generalizing h h' with
  | nil => rfl
  | cons a s ih =>
    rw [dot,dot,e 0 (by simp)]
    exact congrArg (_ + ·) (ih (fun j hj => e (j+1) (by simp [hj])))

lemma livePad {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G) (M : Model) (T : ℝ)
    (e n i j : ℕ) (t : ℝ) (h h' : Hist) (q : ∀ r < j, h r = h' r) :
    M.live P T e n i j t h = M.live P T e n i j t h' := by
  induction n generalizing i j t h h' with
  | zero => rfl
  | succ n ih =>
    have z : M.build j h M.K = M.build j h' M.K := by
      ext y; rw [window,window]
      apply exists_congr
      intro s
      apply and_congr_right
      intro hs
      have a := (validInfo ((exactly ..).mp hs)).1
      rw [dotPad s (h':=h') (fun r hr => q r (by omega))]
    have step (u y : ℝ) : M.live P T e n (i+1) (j+1) u (push y h) =
        M.live P T e n (i+1) (j+1) u (push y h') := by
      apply ih
      rintro (_|l) r
      · rfl
      · exact q _ (Nat.lt_of_succ_lt_succ r)
    simp_rw [Model.live,z,step]

def ends (W T : ℝ) (N : ℕ) (q : Trace) :=
  q.1 0 ≤ T ∧ Free W (range N) q.2

/-- The actual continuation is controlled by the cost at the observed
hit. This statement includes the case of a hit at the final arrival. -/
theorem afterHit (rate : v+2*δ ≤ 9867/10000) (T W w R m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hr : 0 ≤ R) (k i n : ℕ)
    (last : i+n = D.N) (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (p : Trace) (observed : cheap w R k i p)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (support : ∀ q, 0 < f q → ends W T D.N q) :
    paths D.plan n i p f ≤ D.plan.norm n i (p.1 0) * scale R B w m *
      chargeAll w m k i p.2 := by
  have hn := (Model.normBounds D.plan n i (p.1 0)).1
  have hS := scaleNN hr B w m
  by_cases t : p.1 0 ≤ T
  case neg =>
    apply (pathsZero D.plan n i p hf (fun q _ h _ hq => t (h.trans (support q hq).1))).trans
    exact mul_nonneg (mul_nonneg hn hS) ((chargePay w m hw k i).nn _)
  cases i with
  | zero => contradiction
  | succ j =>
    obtain ⟨⟨s,hs,hit⟩,radius⟩ := observed
    let M := seedAt s w hw p.2 n
    have z := M.liveDom D.plan T 0 n (j+1) 0 p (Nat.zero_add n).le (endRate D last)
      hf (by simpa [Plan.norm] using unit)
      (fun q a _ _ u => ⟨(support q u).1,freeClear hs hw small hit a
        (by rw [last];exact (support q u).2)⟩)
    have r := M.live_eq D.plan T 0 n (j+1) (p.1 0) (initial (p.1 0)) rfl
      (Nat.zero_add n).le (endRate D last)
    have b : M.pass D.plan T 0 n (j+1) 0 p ≤ M.originalEvent D.gates T D.plan 0 n
        (j+1) (p.1 0) (initial (p.1 0)) := by
      rw [r]
      exact livePad D.plan M T 0 n (j+1) 0 (p.1 0) p.2 (initial (p.1 0)).2.1
        (fun _ h => (Nat.not_lt_zero _ h).elim) |>.le
    have l := (validInfo ((exactly ..).mp hs)).1
    have a := charge D rate T (p.1 0) t (j+1) n last (extWords s) (extNe s) w hw
      (fun d => dot d (dropH 1 p.2)) R hr (fun d hd => by
        have b' := centerBound s d hd (dropH 1 p.2)
        rw [l] at b'
        exact (add_le_add b' le_rfl).trans radius)
      k (changes s) toll m B (by rw [last];exact budget)
      (by rw [extExact,l,Nat.cast_add,Nat.cast_one,add_sub_cancel_right])
    apply ((z.trans b).trans a).trans
    exact mul_le_mul_of_nonneg_left (payAt hw p.2 s hs hit) (mul_nonneg hn hS)
end
end CapHistory
#print axioms CapHistory.freeClear
#print axioms CapHistory.afterHit
