import ScreenBasics

/-! Count large prime squares even when another prime already spoiled
the remainder. In the subtraction direction, the fixed suffix may be
treated on one short window with a negligible set of bad translates. -/
namespace Screen
open ScreenStatement Finset Spread Representation Filter Real
open PowerCounts (domain)
open scoped Classical
noncomputable section
variable {B n L j m r R : ℕ} {δ ε : ℝ}

def down (B n : ℕ) (w : List ℕ) :=
  w.Nodup ∧ shift w < n ∧ hitAbove B (n-shift w)

def unusual (B m : ℕ) (δ : ℝ) (n : ℕ) :=
  ∃ w ∈ tuples (Nat.log 2 n) m, notice B δ n w

lemma sparse (dp : 0 < δ) (B m : ℕ) (mp : 0 < m) : negligible (unusual B m δ) := by
  intro ε ep
  let α := (423:ℝ)/709+ε/2
  obtain ⟨A,ap,bound⟩ := PlusRow.absorb (show 0 < ε/2 by positivity) m mp
  obtain ⟨C,cp,small⟩ := row_count dp B (show 0 < ε/2 by positivity)
  refine ⟨A*C,by positivity,fun X xp => ?_⟩
  let S := domain X (unusual B m δ)
  let h := Nat.log 2 X
  have up : ∀ n ∈ S, n ≤ X := fun n hn => (mem_Ioc.mp (mem_filter.mp hn).1).2
  have le (n) (hn : n ∈ S) : 1 ≤ ∑ w ∈ tuples h m, flag (notice B δ n w) := by
    obtain ⟨v,hv,bad⟩ := (mem_filter.mp hn).2
    rw [flag_sum,size]
    exact_mod_cast card_pos.mpr (show ((tuples h m).filter (notice B δ n)).Nonempty from
      ⟨v,mem_filter.mpr ⟨tuples_mono (Nat.log_mono_right (up n hn)) _ hv,bad⟩⟩)
  have c := sum_le_sum le
  rw [sum_size,sum_comm] at c
  have d := c.trans (sum_le_sum (fun w _ => translate_notice (small X xp) up w))
  rw [sum_scale,tuples_size] at d
  have t : (h:ℝ)^m ≤ A*(X:ℝ)^(ε/2) :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (bound X xp)
  refine d.trans ((mul_le_mul_of_nonneg_right t (by positivity)).trans_eq ?_)
  rw [show (423:ℝ)/709+ε=ε/2+α by unfold α;ring,Real.rpow_add
    (by positivity : 0 < (X:ℝ)) (ε/2) α]
  unfold α
  ring

lemma down_rows (b : 2 ≤ B) (L m n : ℕ) :
    total L (m+1) (down B n) ≤ lostRows B L m n := by
  unfold total lostRows hitsAbove
  rw [tuples_sum,sum_comm (s:=tuples L m) (t:=range L)]
  refine sum_le_sum fun i _ => sum_le_sum fun w _ => ?_
  by_cases ok : down B n ((1+i)::w)
  · rw [yes ok]
    obtain ⟨_,lt,p,gt,pr,d⟩ := ok
    have hit : struck B (n-shift w) i := by
      refine ⟨p,⟨pr,by omega⟩,gt,?_⟩
      rw [shift_cons] at lt d
      exact (Nat.modEq_iff_dvd' (by omega : 2^(1+i) ≤ n-shift w)).mpr
        (by rwa [Nat.sub_sub,add_comm])
    rw [yes hit]
  rw [no ok]
  exact nn _

lemma gain (t : Tail r B δ) (b : 2 ≤ B) (rp : 0 < R) (sm : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (np : 0 < n) (prep : Ready r 1 R (Nat.log 2 n) δ)
    (good : ¬unusual B r δ n) :
    total (Nat.log 2 n) (r+1) (down B n) ≤ 11*δ*(Nat.log 2 n:ℝ)^(r+1) := by
  let h := Nat.log 2 n
  let L := cutLength r 1 h
  have low : L ≤ h := cut_small ..
  have win := room_for_all np prep
  have bd : bills B L r n δ ≤ δ*(L:ℝ)^r := by
    have z : (∑ w ∈ tuples h r, flag (notice B δ n w)) = 0 :=
      sum_eq_zero fun w hw => no fun e => good ⟨w,hw,e⟩
    exact (bill_up low win).trans (z.le.trans (by positivity))
  have c := (down_rows b L r n).trans (costs t le_rfl rp sm dp prep.big win bd)
  have d := (total_gap low (r+1) (down B n)).2
  have trim := cutoff_cost (by have := prep.high;omega : 0 < Nat.log 2 n) prep.trim
  have g := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show (L:ℝ) ≤ h by exact_mod_cast low) (r+1))
    (show 0 ≤ 10*δ by positivity)
  change (h:ℝ)^(r+1) - (L:ℝ)^(r+1) ≤ δ*(h:ℝ)^(r+1) at trim
  change total h (r+1) (down B n) ≤ 11*δ*(h:ℝ)^(r+1)
  linarith only [c,d,trim,g]

#print axioms sparse
#print axioms gain
end
end Screen
