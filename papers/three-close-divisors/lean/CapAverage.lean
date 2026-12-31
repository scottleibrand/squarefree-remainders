import CapLaw

/-! Freeze the arrival times. Histories are newest first. Integrate the
latest mark on the inside, leaving the law of the older marks unchanged. -/
namespace CapHistory
open MeasureTheory Real Set PDF
noncomputable section

def dropH (n : ℕ) (h : Hist) : Hist := fun j => h (j+n)

theorem dropMeas (n : ℕ) : Measurable (dropH n) :=
  Measurable.of_eval fun j => measurable_pi_apply (j+n)

@[simp] lemma dropZero (h : Hist) : dropH 0 h = h := by funext j; simp [dropH]
@[simp] lemma dropPush (n : ℕ) (y : ℝ) (h : Hist) :
    dropH (n+1) (push y h) = dropH n h := by
  funext j; simp [dropH,push]

lemma dropDrop (n m : ℕ) (h : Hist) : dropH n (dropH m h) = dropH (n+m) h := by
  funext j; simp [dropH,Nat.add_assoc]

def innerMark (u : ℝ) (f : Hist → ℝ) (h : Hist) :=
  ∫ y, f (push y h) ∂(marks u).law

theorem innerPay {f : Hist → ℝ} (hf : Pay f) (u : ℝ) : Pay (innerMark u f) :=
  Pay.mean (u:=fun h y => f (push y h))
    (hf.comp (pushMeas.comp (measurable_snd.prodMk measurable_fst))) _

def avg : ℕ → Hist → Hist → (Hist → ℝ) → ℝ
  | 0,_,h,f => f h
  | n+1,u,h,f => avg n (dropH 1 u) h (innerMark (u 0) f)

theorem avgPay {A : Type*} [MeasurableSpace A] (n : ℕ)
    {u h : A → Hist} (mu : Measurable u) (mh : Measurable h)
    {f : A → Hist → ℝ} (hf : Pay (Function.uncurry f)) :
    Pay (fun a => avg n (u a) (h a) (f a)) := by
  induction n generalizing u f with
  | zero => exact hf.comp (measurable_id.prodMk mh)
  | succ n ih =>
    have p : Pay (Function.uncurry (fun a y => innerMark (u a 0) (f a) y)) :=
      markedPay (g:=fun a y => f a.1 (push y a.2))
        (((measurable_pi_apply 0).comp mu).comp measurable_fst)
        (hf.comp (measurable_fst.fst.prodMk
          (pushMeas.comp (measurable_snd.prodMk measurable_fst.snd))))
    exact ih ((dropMeas 1).comp mu) p

theorem avgConst (n : ℕ) (u h : Hist) (b : ℝ) : avg n u h (fun _ => b) = b := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [avg]
    have e : innerMark (u 0) (fun _ => b) = fun _ => b := by funext; simp [innerMark]
    rw [e,ih]

theorem avgMono (n : ℕ) (u h : Hist) {f g : Hist → ℝ} (hf : Pay f) (hg : Pay g)
    (e : ∀ z, f z ≤ g z) : avg n u h f ≤ avg n u h g := by
  induction n generalizing u f g with
  | zero => exact e h
  | succ n ih =>
    rw [avg,avg]
    refine ih _ (innerPay hf _) (innerPay hg _) (fun z => ?_)
    have m : Measurable (fun y => push y z) := pushMeas.comp (measurable_id.prodMk measurable_const)
    exact integral_mono ((hf.comp m).int _) ((hg.comp m).int _) (fun y => e (push y z))

theorem avgAdd (n : ℕ) (u h : Hist) {f g : Hist → ℝ} (hf : Pay f) (hg : Pay g) :
    avg n u h (fun z => f z + g z) = avg n u h f + avg n u h g := by
  induction n generalizing u f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,avg]
    have e : innerMark (u 0) (fun z => f z + g z) =
        (fun z => innerMark (u 0) f z + innerMark (u 0) g z) := by
      funext z
      have m : Measurable (fun y => push y z) := pushMeas.comp (measurable_id.prodMk measurable_const)
      exact integral_add ((hf.comp m).int _) ((hg.comp m).int _)
    rw [e,ih _ (innerPay hf _) (innerPay hg _)]

theorem avgMul (n : ℕ) (u h : Hist) (b : ℝ) (f : Hist → ℝ) :
    avg n u h (fun z => b * f z) = b * avg n u h f := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg]
    have e : innerMark (u 0) (fun z => b*f z) = fun z => b*innerMark (u 0) f z := by
      funext z; simp only [innerMark,integral_const_mul]
    rw [e,ih]

theorem avgSum {ι : Type*} (n : ℕ) (u h : Hist) (S : Finset ι)
    {f : ι → Hist → ℝ} (hf : ∀ i ∈ S, Pay (f i)) :
    avg n u h (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, avg n u h (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avgConst]
  | @insert i S hi ih =>
    have p := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [avgAdd n u h (hf _ (Finset.mem_insert_self ..)) (Pay.sum S p),ih p]

theorem avgDrop (n r : ℕ) (u h : Hist) (f : Hist → ℝ) :
    avg (n+r) u h (fun z => f (dropH r z)) = avg n (dropH r u) h f := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,avg]
    have a : innerMark (u 0) (fun z => f (dropH (r+1) z)) = fun z => f (dropH r z) := by
      funext z; simp [innerMark]
    rw [a,ih,dropDrop]

end
end CapHistory
#print axioms CapHistory.avgPay
#print axioms CapHistory.avgDrop
