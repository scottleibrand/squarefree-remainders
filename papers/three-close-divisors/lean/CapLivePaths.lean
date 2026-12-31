import CapOrder
import CapPair
namespace CapHistory
open Real Set MeasureTheory PowerGate AiryClock PDF
noncomputable section
namespace Model
variable (M : Model) {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

def screen (T : ℝ) (j : ℕ) : Set Trace :=
  {z | z.1 0 ≤ T ∧ z.2 0 ∉ M.build j (dropH 1 z.2) M.K}

lemma screenM (T : ℝ) (j : ℕ) : MeasurableSet (M.screen T j) :=
  (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
    (M.graphAux j _ ((dropMeas 1).comp measurable_snd)
      _ ((measurable_pi_apply 0).comp measurable_snd) M.K).compl

def pass (T : ℝ) (e n i j : ℕ) (p : Trace) :=
  M.live P T e n i j (p.1 0) p.2

theorem passPay (T : ℝ) (e n i j : ℕ) (room : j+n ≤ M.horizon)
    (last : (G (i+(e+n))).rate = v) : Pay (M.pass P T e n i j) := by
  have m : MeasurableSet {p : Trace × ℝ | p.2 ∈ M.seed} :=
    M.compact.measurableSet.preimage measurable_snd
  apply Pay.unit
  · exact (liveM P (fun _ : Trace => M) m M.K (fun _ => rfl) T e n i j).comp
      (measurable_id.prodMk ((((measurable_pi_apply 0).comp measurable_fst)).prodMk measurable_snd))
  intro p
  let x : State := (j,p.2,p.1 0,0)
  have h := M.eventBounds P T e n i (p.1 0) x last
  rw [M.live_eq P _ _ _ _ _ x rfl room last] at h
  exact h

lemma passStep (T : ℝ) (e n i j : ℕ) (p : Trace) :
    M.pass P T e (n+1) i j p = paths P 1 i p
      ((M.screen T j).indicator (M.pass P T e n (i+1) (j+1))) := by
  rw [pass,live,paths,scoreEval]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [PDF.eval]
  by_cases a : T-p.1 0 < s
  · have z (y) : advanceBy p s y ∉ M.screen T j := by
      intro h
      have e : p.1 0+s ≤ T := h.1
      linarith
    simp only [a,ite_true,paths,indicator_of_notMem (z _),mul_zero,integral_zero]
  rw [ite_eq_right_iff.mpr (fun h => (a h).elim)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have z : advanceBy p s y ∈ M.screen T j ↔ y ∉ M.build j p.2 M.K := by
    change p.1 0+s ≤ T ∧ y ∉ M.build j (dropH 1 (push y p.2)) M.K ↔ _
    rw [dropPush 0,dropZero,and_iff_right (by linarith)]
  by_cases u : y ∈ M.build j p.2 M.K
  · rw [paths,indicator_of_notMem (show advanceBy p s y ∉ M.screen T j from
        fun e => z.mp e u),indicator_of_notMem (not_not.mpr u)]
    rfl
  rw [paths,indicator_of_mem (z.mpr u),indicator_of_mem u]
  rfl

/-- Every one of the n future marks avoids the zone built from all
marks that precede it. The state already contains j marks. -/
def clear (j n : ℕ) (h : Hist) : Prop :=
  ∀ a r : ℕ, a+1+r = n → h r ∉ M.build (j+a) (dropH (r+1) h) M.K

theorem liveDom (T : ℝ) (e n i j : ℕ) (p : Trace)
    (room : j+n ≤ M.horizon) (last : (G (i+(e+n))).rate = v)
    {f : Trace → ℝ} (hf : Pay f)
    (limit : ∀ q, f q ≤ P.norm e (i+n) (q.1 0))
    (test : ∀ q, back n q = p → p.1 0 ≤ q.1 0 → (Legal p → Legal q) →
      0 < f q → q.1 0 ≤ T ∧ M.clear j n q.2) :
    paths P n i p f ≤ M.pass P T e n i j p := by
  induction n generalizing i j p with
  | zero => exact limit p
  | succ n ih =>
    have room' : j+1+n ≤ M.horizon := by omega
    have last' : (G (i+1+(e+n))).rate = v := by
      rw [show i+1+(e+n)=i+(e+(n+1)) by omega]; exact last
    rw [peel,M.passStep]
    refine stepMono P i p (pathFn P n (i+1) hf)
      ((M.passPay P T e n (i+1) (j+1) room' last').ind (M.screenM ..)) ?_
    intro s hs y hy
    let z := advanceBy p s y
    have prior (q : Trace) (bq : back n q = z) (tq : z.1 0 ≤ q.1 0)
        (lq : Legal z → Legal q) (pq : 0 < f q) :
        z ∈ M.screen T j ∧ q.1 0 ≤ T ∧ M.clear (j+1) n q.2 := by
      have hq : back (n+1) q = p := by
        rw [Nat.add_comm n 1,←backBack,bq,backAdvance]
      obtain ⟨t,h⟩ := test q hq ((le_add_of_nonneg_right hs.le).trans tq)
        (fun l => lq (legalStep l hs hy)) pq
      refine ⟨⟨tq.trans t,?_⟩,t,?_⟩
      · rw [←bq]
        change dropH n q.2 0 ∉ M.build j (dropH 1 (dropH n q.2)) M.K
        rw [dropDrop,Nat.add_comm 1 n]
        simpa [dropH] using h 0 n (by omega)
      · intro a r w
        rw [show j+1+a=j+(a+1) by omega]
        exact h (a+1) r (by omega)
    by_cases live : z ∈ M.screen T j
    · rw [indicator_of_mem live]
      apply ih _ _ _ room' last'
      · rw [show i+1+n=i+(n+1) by omega]; exact limit
      exact fun q b t l f => (prior q b t l f).2
    rw [indicator_of_notMem live]
    exact pathsZero P n (i+1) z hf (fun q b t l f => live (prior q b t l f).1)

end Model
end
end CapHistory
#print axioms CapHistory.Model.liveDom
