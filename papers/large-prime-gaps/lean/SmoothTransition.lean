import SmoothRelease

namespace Protected.Plant
open Finset Real Moment Filter
open scoped Topology Classical
noncomputable section

def extreme (β : ℝ) (y : ℕ) := sSup {v | attained β y v}

lemma cap_one (β : ℝ) (y : ℕ) : (1:ℝ) ∈ upperBounds {v | attained β y v} := by
  rintro _ ⟨F,d,a,H,pos,_,_,_,rfl⟩
  have le : leftOver d a F y H ≤ H := (card_filter_le ..).trans_eq (card_range _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < H),one_mul]
  exact Nat.cast_le.mpr le

variable {β c : ℝ}

theorem repeat_lower (b0 : 0 ≤ β) (b1 : β < 1) (cl : (1-β)/log 2 < c) :
    ∀ᶠ y : ℕ in atTop, ∃ v, attained β y v ∧ exp (-(c*log (log y)) * log y) ≤ v := by
  obtain ⟨D,dl,dc⟩ := exists_between cl
  have l2 : 0 < log 2 := by linarith [two_log]
  have pd := (div_pos (sub_pos.mpr b1) l2).trans dl
  filter_upwards [choose b0 pd (by linarith [(div_lt_iff₀ l2).mp dl]) dc] with y h
  obtain ⟨k,q,hq,gt,free',room,b⟩ := h
  obtain ⟨v,ok,vb⟩ := wrap_repeat b0 hq gt.le room free'
  refine ⟨v,ok,le_trans ?_ vb⟩
  have t := Real.exp_le_exp.mpr (neg_le_neg b)
  rw [exp_neg (log _),exp_log (Nat.cast_pos.mpr (base_pos k)),←neg_mul] at t
  exact t

lemma repeat_upper (b0 : 0 ≤ β) (b1 : β < 1) (pc : 0 < c) (cl : c < (1-β)/log 2) :
    ∀ᶠ y : ℕ in atTop, 0 < extreme β y ∧ extreme β y ≤ exp (-(c*log (log y)) * log y) := by
  have l2 : 0 < log 2 := by linarith [two_log]
  filter_upwards [repeat_lower b0 b1 (show (1-β)/log 2 < (1-β)/log 2+1 by linarith),
    repeated (β := β) pc (by linarith [(lt_div_iff₀ l2).mp cl])] with y h u
  obtain ⟨v,ok,pos⟩ := h
  refine ⟨lt_of_lt_of_le ((exp_pos _).trans_le pos) (le_csSup ⟨1,cap_one β y⟩ ok),
    csSup_le ⟨v,ok⟩ ?_⟩
  rintro _ ⟨F,d,a,H,hH,sz,cap,per,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hH),mul_comm]
  exact u H d a F (fun _ hi => (sz _ hi).1) (fun _ hi => (sz _ hi).2)
    (fun q _ _ => ⟨_,cap q,Nat.floor_le (exp_pos _).le⟩) per

theorem transition (b0 : 0 ≤ β) (b1 : β < 1) :
    Tendsto (fun y : ℕ => -log (extreme β y) / (log (log y) * log y))
      atTop (𝓝 ((1-β)/log 2)) := by
  have l2 : 0 < log 2 := by linarith [two_log]
  have pos := div_pos (sub_pos.mpr b1) l2
  apply tendsto_order.mpr
  constructor
  · intro b lb
    obtain ⟨c,bc,cl⟩ := exists_between (max_lt lb pos)
    obtain ⟨lt,cp⟩ := max_lt_iff.mp bc
    filter_upwards [repeat_upper b0 b1 cp cl,ll.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 2] with y h l y2
    have g := log_pos (Nat.one_lt_cast.mpr y2 : (1:ℝ)<y)
    have cmp := log_le_log h.1 h.2
    rw [log_exp] at cmp
    refine lt.trans_le ((le_div_iff₀ (mul_pos l g)).mpr ?_)
    linarith
  intro b lb
  obtain ⟨c,cl,bc⟩ := exists_between lb
  filter_upwards [repeat_lower b0 b1 cl,ll.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 2] with y h l y2
  obtain ⟨v,ok,lo⟩ := h
  have g := log_pos (Nat.one_lt_cast.mpr y2 : (1:ℝ)<y)
  have cmp := log_le_log (exp_pos _) (lo.trans (le_csSup ⟨1,cap_one β y⟩ ok))
  rw [log_exp] at cmp
  refine lt_of_le_of_lt ((div_le_iff₀ (mul_pos l g)).mpr ?_) bc
  unfold extreme
  linarith

theorem saturation (b : 1 ≤ β) (y : ℕ) : extreme β y = 1 := by
  obtain ⟨q,big,p⟩ := Nat.exists_infinite_primes y
  have cap : q ≤ 2^0 * limCopies β q := by
    rw [pow_zero,one_mul]
    apply Nat.le_floor
    rw [←Real.log_le_log_iff (Nat.cast_pos.mpr p.pos) (exp_pos _),log_exp]
    exact le_mul_of_one_le_left (log_natCast_nonneg _) b
  obtain ⟨v,hv,u⟩ := wrap_repeat (by linarith : 0 ≤ β) p big cap (by simp)
  have t : 1 ≤ v := by simpa [base] using u
  exact le_antisymm (csSup_le ⟨v,hv⟩ (cap_one β y))
    (t.trans (le_csSup ⟨1,cap_one β y⟩ hv))

#print axioms transition
#print axioms saturation
end
end Protected.Plant
