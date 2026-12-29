import Rigidity.LowerOrderExchange
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

theorem lowerSeries_bound (hk : 2 ≤ k) (hc : canonicalRows L)
    {w : Fin k → ℝ} {b : ℝ} (hw : splitProgram L w b)
    (hp : LowerSeries L 1 p) : b * ∑ v, p v ≤ 5/4 := by
  obtain ⟨t,ht,htp⟩ := hp.cone.normal hk
  let r (v) := t * p v
  have hr : t * ∑ v, p v = 1 := (mul_sum ..).trans htp.1.2
  have ht' (i : Fin k) : netPressure L i.val r ≤ t * (5/4) := by
    have ha : initialSplits i = lowerPrefix 1 i.val := rfl
    have hh : netPressure L i.val r = lowerSurplus L (lowerPrefix 1 i.val) r := by
      rw [←ha,lowerSurplus,lowerPress_initial hc,netPressure,initialSplits,sum_filter]
    have he : lowerSurplus L (lowerPrefix 1 i.val) r =
        t * lowerSurplus L (lowerPrefix 1 i.val) p := by
      rw [lowerSurplus,lowerSurplus,lowerPress_scale (p:=p) ht.le (fun _ => rfl),mul_sub,mul_sum]
    rw [hh,he,hp.stage _ (by omega)]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rcases Nat.eq_zero_or_pos i.val with he|he
    · norm_num [he,lowerGoal]
    exact (lowerGoal_bounds he i.isLt.le).2
  have hb := (splitProgram_net hw r htp).trans
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ht' i) (hw.2.2.1 i)))
  rw [← sum_mul,hw.2.2.2.1] at hb
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_left_comm,hr,mul_one]
  nlinarith [mul_nonneg hw.1 ht.le]

theorem LowerTable.mass (D : LowerTable L τ π p) {a : Prices k} (ha : lowerEquation D.M a)
    (ha' : ∀ i, 0 ≤ a i) : ∑ i, a i ≤ ∑ v, p v := by
  rw [←ha.eval p]
  refine sum_le_sum fun i _ => ?_
  rw [D.eval]
  exact le_mul_of_one_le_right (ha' i)
    (lowerGoal_bounds (Nat.zero_lt_succ _) (by omega : i.val+1 ≤ k)).1.le

theorem lowerTable_bounded (hm : lowerSubmod) (hk : 2 ≤ k) :
    ∃ (L : SplitRows k) (τ π : Equiv.Perm (Slot k)) (p : Prices k)
      (D : LowerTable L τ π p) (a : Prices k),
      canonicalRows L ∧ lowerEquation D.M a ∧ (∀ i, 0 ≤ a i) ∧ beta k * ∑ i, a i ≤ 5/2 := by
  have hb := (beta_regular hk).1
  obtain ⟨L,w,hc,hw⟩ := program_of_lt_beta hk (pressureUpper_proof hk)
    (show 0 < beta k/2 by linarith) (by linarith)
  obtain ⟨τ,p,hp,hmin⟩ := lowerSeries_minimum hk hc
  obtain ⟨π,hπ⟩ := hp.cone.sorted
  obtain ⟨D⟩ := lowerTable_exists hk hc hp hπ
  obtain ⟨a,ha⟩ := D.triangular.solve
  have ha' := D.nonnegative hk hc hm hmin ha
  refine ⟨L,τ,π,p,D,a,hc,ha,ha',?_⟩
  obtain ⟨r,hr⟩ := lowerSeries_exists hk hc (show lowerOrder L 1 from fun _ _ h => h.1)
  have hh := lowerSeries_bound hk hc hw hr
  have hh' := mul_le_mul_of_nonneg_left ((D.mass ha ha').trans (hmin _ _ hr)) hb.le
  linarith


end
end Rigidity
