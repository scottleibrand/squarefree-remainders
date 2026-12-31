import CapMiss
namespace CapHistory
open Real MeasureTheory Set PowerGate AiryClock
noncomputable section
variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

lemma pathsSum {ι : Type*} (n i : ℕ) (p : Trace) (S : Finset ι) {f : ι → Trace → ℝ}
    (hf : ∀ a ∈ S, Pay (f a)) :
    paths P n i p (fun q => ∑ a ∈ S, f a q) = ∑ a ∈ S, paths P n i p (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pathsConst]
  | @insert a S ha ih =>
    have m := fun i h => hf i (Finset.mem_insert_of_mem h)
    simp_rw [Finset.sum_insert ha]
    rw [pathsAdd P n i p (hf _ (Finset.mem_insert_self ..)) (Pay.sum S m),ih m]

def test (A : Set Trace) : Trace → ℝ := A.indicator (fun _ => 1)

theorem testPay {A : Set Trace} (m : MeasurableSet A) : Pay (test A) :=
  (Pay.const zero_le_one).ind m

lemma testUnit (A : Set Trace) (q : Trace) : test A q ≤ 1 := by
  by_cases h : q ∈ A <;> simp [test,h]

lemma testPos {A : Set Trace} {q : Trace} : 0 < test A q ↔ q ∈ A := by
  by_cases h : q ∈ A <;> simp [test,h]

theorem hitAtM (w : ℝ) (k n : ℕ) : MeasurableSet {h | hitAt w k n h} := by
  simp only [hitAt,ofPred_exists,ofPred_and]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.inter
  · by_cases h : s ∈ words n k <;> simp [h]
  exact measurableSet_le (continuous_abs.measurable.comp
    ((measurable_pi_apply 0).add ((dotMeas s).comp (dropMeas 1)))) measurable_const

theorem missM (w m : ℝ) (k j N : ℕ) :
    MeasurableSet {q | miss w m k j N q} := by
  unfold miss
  rw [ofPred_and]
  apply MeasurableSet.inter
  · simp only [silent,ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro r
    apply MeasurableSet.iInter
    intro _
    exact ((hitAtM w k a).preimage
      ((dropMeas r).comp (backM (N-j)).snd)).compl
  exact measurableSet_Icc.preimage ((measurable_pi_apply (N-j)).comp measurable_fst)

variable {δ : ℝ} (D : Two v δ)

/-- A bounded-radius cell. No reference to hits or their observation
times occurs in the event. D's hard walls are included in its law. -/
def reaches (m : ℝ) (k : ℕ) (u : Hist) :=
  ∃ j : Fin D.J, u (D.N-(j.val+1)) ∈ Icc (deadline k (j.val+1) m-1) (deadline k (j.val+1) m)

def radii (w R : ℝ) (q : Trace) :=
  ∀ j : Fin D.J, let p := back (D.N-(j.val+1)) q; spread j.val p + w ≤ R * exp (p.1 0)

def cellSet (T W w R m : ℝ) (k : ℕ) : Set Trace :=
  {q | ends W T D.N q ∧ reaches D m k q.1 ∧ radii D w R q}

lemma spreadM (n : ℕ) : Measurable (spread n) :=
  Finset.measurable_fun_sum _ fun j _ =>
    continuous_abs.measurable.comp ((measurable_pi_apply (j+1)).comp measurable_snd)

lemma reachesM (m : ℝ) (k : ℕ) : MeasurableSet {q : Trace | reaches D m k q.1} := by
  simp only [reaches,ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_Icc.preimage ((measurable_pi_apply _).comp measurable_fst)

lemma radiiM (w R : ℝ) : MeasurableSet {q | radii D w R q} := by
  simp only [radii,ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have z := backM (D.N-(j.val+1))
  exact measurableSet_le (((spreadM j.val).comp z).add_const w)
    (measurable_const.mul (((measurable_pi_apply 0).comp z.fst).exp))

lemma endsM (W T : ℝ) (N : ℕ) : MeasurableSet {q | ends W T N q} :=
  (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
    ((freeMeas N W).preimage measurable_snd)

theorem cellM (T W w R m : ℝ) (k : ℕ) : MeasurableSet (cellSet D T W w R m k) :=
  (endsM ..).inter ((reachesM D m k).inter (radiiM D w R))

def misses (w m : ℝ) (k : ℕ) (j : Fin D.J) :=
  {q | miss w m k (j.val+1) D.N q}

lemma divide {T W w R m : ℝ} {k : ℕ} {q : Trace} (h : q ∈ cellSet D T W w R m k)
    (a : q ∉ ⋃ j, misses D w m k j) :
    ∃ i ≤ D.J, cheap w R k i (back (D.N-i) q) := by
  obtain ⟨j,hj⟩ := h.2.1
  have b : ¬silent w k (j.val+1) (back (D.N-(j.val+1)) q) :=
    fun z => a (mem_iUnion.mpr ⟨j,z,hj⟩)
  unfold silent at b
  push Not at b
  obtain ⟨l,r,c,hit⟩ := b
  have d := j.isLt
  have e := D.early
  refine ⟨l+1,by omega,?_,h.2.2 ⟨l,by omega⟩⟩
  change hitAt w k l (dropH r (dropH (D.N-(j.val+1)) q.2)) at hit
  rw [dropDrop,show r+(D.N-(j.val+1))=D.N-(l+1) by omega] at hit
  exact hit

def missPrice (w m t : ℝ) (a : Fin D.J) :=
  exp δ * ((insertGate D (a.val+1) a.isLt).plan.norm D.N 0 t * missCost w t m)

def cellPrice (w R m B : ℝ) (k : ℕ) (u : Hist) :=
  scale R B w m * times D.plan D.N 0 u (visitPrice D k w m) +
    ∑ j : Fin D.J, missPrice D w m (u 0) j

/-- Combined finite upper bound under the actual weighted exponential
clock. The only remaining integrals on the right are over times. -/
theorem cellBound (base : D.j=0) (rate : v+2*δ ≤ 9867/10000) (T W w R m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hr : 0 ≤ R) (k : ℕ)
    (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (span : 6*(D.J-1) ≤ 11*k) (wall : exactWall D k m) (p : Trace) :
    paths D.plan D.N 0 p (test (cellSet D T W w R m k)) ≤ cellPrice D w R m B k p.1 := by
  let C := cellSet D T W w R m k
  let F := misses D w m k
  let A := C \ ⋃ j, F j
  have mc : MeasurableSet C := cellM ..
  have mf (j) : MeasurableSet (F j) := missM ..
  have ma : MeasurableSet A := mc.diff (MeasurableSet.iUnion mf)
  let g := fun j => test (F j)
  have pg (j) : Pay (g j) := testPay (mf j)
  apply (pathsMono D.plan D.N 0 p (testPay mc)
    ((testPay ma).add (Pay.sum Finset.univ (fun j _ => pg j))) ?_).trans
  · rw [pathsAdd _ _ _ _ (testPay ma) (Pay.sum Finset.univ (fun j _ => pg j)),
      pathsSum _ _ _ _ _ (fun j _ => pg j)]
    apply add_le_add
    · apply hitBound D rate T W w R m B hw small hr k budget span wall p
        (testPay ma) (testUnit A)
      · exact fun q z => (testPos.mp z).1.1
      · exact fun q z => divide D (testPos.mp z).1 (testPos.mp z).2
    · exact Finset.sum_le_sum fun j _ => missBound D base rate w m hw k (j.val+1) wall
        (Nat.succ_pos _) j.isLt p (pg j) (testUnit _) (fun _ z => testPos.mp z)
  intro q _ _ _
  have nn := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => (pg j).nn q)
  by_cases hc : q ∈ C
  · by_cases b : q ∈ ⋃ j, F j
    · obtain ⟨j,e⟩ := mem_iUnion.mp b
      apply (testUnit C q).trans
      apply le_trans _ (le_add_of_nonneg_left ((testPay ma).nn q))
      have eq : g j q = 1 := indicator_of_mem e _
      exact eq.symm.trans_le (Finset.single_le_sum (f:=fun i => g i q)
        (fun i _ => (pg i).nn q) (Finset.mem_univ j))
    have r : test A q = 1 := indicator_of_mem (show q ∈ A from ⟨hc,b⟩) _
    rw [r]
    exact (testUnit C q).trans (le_add_of_nonneg_right nn)
  rw [show test C q = 0 from indicator_of_notMem hc _]
  exact add_nonneg ((testPay ma).nn q) nn
end
end CapHistory
#print axioms CapHistory.cellBound
