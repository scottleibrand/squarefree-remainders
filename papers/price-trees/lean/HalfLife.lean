import Support

/-! A bound that still applies to prices vanishing off one branch.
Every event in a branch halves all earlier coefficients on the path. -/
namespace Ties
open Real Finset
noncomputable section

structure Capped (p : Word → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  b : ∀ i, 0 ≤ bonus p i ∧ bonus p i ≤ 2/5*p i*log 2

def mask (r : Word) (p : Word → ℝ) (i : Word) := if r <+: i then p i else 0

variable {p f : Word → ℝ} {C : State} {j r a : Word} {l : List Word}

lemma mask_on (p) (h : r <+: a) : mask r p a = p a := ite_eq_left h
lemma masked (H : Growth p) (r) : OnBranch r (mask r p) :=
  ⟨fun _ h => by rw [mask_on _ h]; exact H.pos _,fun _ h => ite_eq_right h⟩

lemma masked_bonus (p) (e : earlier r j) : bonus (mask r p) j = bonus p j := by
  have g : r <+: j.dropLast := depth_order e.1 (List.dropLast_prefix j)
    (by rw [List.length_dropLast]; have := e.2; omega)
  unfold bonus; rw [mask_on p g]

theorem Growth.capped (H : Growth p) : Capped p :=
  ⟨fun _ => (H.pos _).le,H.bonus_limits⟩

theorem Capped.masked (H : Growth p) (r) : Capped (mask r p) := by
  constructor
  · intro i
    unfold mask
    split
    · exact (H.pos _).le
    · exact le_rfl
  intro i
  by_cases g : r <+: i
  · rw [mask_on _ g]
    rcases eq_or_ne r i with rfl|h
    · have a : bonus (mask r p) r = 0 := by
        cases r using List.reverseRecOn with
        | nil => simp [bonus]
        | append_singleton r b =>
          have h : ¬ r++[b] <+: r := by intro h; simpa using h.length_le
          rw [bonus_child,mask,ite_eq_right h,mul_zero]
      rw [a]
      exact ⟨le_rfl,(H.bonus_limits _).1.trans (H.bonus_limits _).2⟩
    rw [masked_bonus _ (earlier_iff.mpr ⟨g,h⟩)]
    exact H.bonus_limits _
  rw [(Ties.masked H r).no_bonus g,(Ties.masked H r).2 _ g]
  simp

lemma birth_thin {t x : ℝ} (ht : 0 ≤ t) (h : 0 ≤ x) (u : x ≤ 2/5*t*log 2) :
    -(3/10)*t ≤ soft t x - 2*log 2*t ∧ soft t x - 2*log 2*t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|e
  · simp [soft]
  have g : log 3 ≤ log (2+exp (x/t)) := by
    apply log_le_log (by norm_num)
    linarith [one_le_exp_iff.mpr (div_nonneg h e.le)]
  refine ⟨?_,(birth_bounds e u).2.trans (by linarith)⟩
  unfold soft
  have d : 2*log 2 - 3/10 ≤ log (2+exp (x/t)) := by linarith [log_two_lt_d9,log_three_gt_d9]
  linarith [mul_le_mul_of_nonneg_left d e.le]

lemma half_shrink {t x c : ℝ} (ht : 0 ≤ t) (hx : x ≤ 2/5*t*log 2) (hc : c ≤ 0) :
    c/2 ≤ soft t (x+c) - soft t x ∧ soft t (x+c) - soft t x ≤ 0 := by
  rcases ht.eq_or_lt with rfl|g
  · simp [soft]; linarith
  rcases hc.eq_or_lt with rfl|ne
  · simp
  have e : x+c < x := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (soft t) (fun z => gate (z/t))
    e (fun z _ => (soft_hasDerivAt g z).continuousAt.continuousWithinAt)
    (fun z _ => soft_hasDerivAt g z)
  have a : u/t ≤ log 2 := (div_le_iff₀ g).mpr (by
    nlinarith [hu.2,mul_pos g (log_pos (by norm_num : (1:ℝ)<2))])
  have b := (gate_mono a).trans (gate_limits (x:=log 2) ⟨by linarith [log_two_gt_d9],le_rfl⟩).2
  change gate (u/t) = _ at he
  have z := (eq_div_iff (by linarith : x-(x+c) ≠ 0)).mp he
  exact ⟨by nlinarith,sub_nonpos.mpr ((soft_mono g).monotone e.le)⟩

lemma Capped.halves (h : Capped p) (f : Word → ℝ) (neg : ∀ i, (C i).1 ≤ 0)
    (a : earlier r j) :
    (C r).1/2 ≤ (addSplit p f C j r).1 ∧ (addSplit p f C j r).1 ≤ 0 := by
  rw [at_ancestor p f C a,evalPath,evalPath,input_step _ _ _ a]
  simp only [Prod.fst_sub,pushSoft,Prod.fst_add]
  apply half_shrink (h.nn j) _ (neg r)
  have z : (part C j (r.length+1) j.length).1 ≤ 0 := by
    rw [part,Prod.fst_sum]
    exact sum_nonpos fun _ _ => neg _
  exact (add_le_of_nonpos_right z).trans (h.b j).2

#print axioms Capped.halves
end
end Ties
