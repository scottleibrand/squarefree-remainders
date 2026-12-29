import Rigidity.WholeData

/-! Integer labels of a whole exponential cell. Both endpoints are
handled exactly, and the harmonic lower bound follows by telescoping
logarithms rather than an asymptotic remainder. -/

namespace Rigidity
open Finset Real
noncomputable section

def bandGrade (x : ℕ) := ⌈Real.log (x:ℝ)⌉₊

theorem bandGrade_iff {x g : ℕ} (hx : 0 < x) (hg : 0 < g) :
    bandGrade x = g ↔ Real.exp ((g:ℝ)-1) < x ∧ (x:ℝ) ≤ Real.exp g := by
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  rw [bandGrade,Nat.ceil_eq_iff hg.ne',Nat.cast_sub hg,Nat.cast_one,
    lt_log_iff_exp_lt hp,log_le_iff_le_exp hp]

private theorem band_telescoping {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log (b:ℝ) - log (a:ℝ) ≤ ∑ x ∈ Ico a b, (1:ℝ)/x := by
  rw [← sum_Ico_sub (fun n => log (n:ℝ)) hab]
  refine sum_le_sum fun n hn => ?_
  have hp : (0:ℝ) < n := by exact_mod_cast ha.trans_le (mem_Ico.mp hn).1
  rw [Nat.cast_add,Nat.cast_one,← log_div (by positivity) hp.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem band_cell_log {g a b : ℕ} {τ : ℝ} (ht : 0 < τ)
    (ha : 0 < a) (hl : (a:ℝ) ≤ exp ((g:ℝ)-1)+1)
    (hr : exp (g:ℝ) < b)
    (hu : 2/τ ≤ exp ((g:ℝ)-1)) :
    1-τ/2 ≤ log (b:ℝ) - log (a:ℝ) := by
  let l := exp ((g:ℝ)-1)
  have hp : 0 < l := exp_pos _
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (1:ℝ)/l ≤ τ/2 := by
    rw [div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
    exact (div_le_iff₀ ht).mp hu
  have h2 : log (a:ℝ) - ((g:ℝ)-1) ≤ 1/l := by
    rw [← log_exp ((g:ℝ)-1),← log_div ha'.ne' hp.ne']
    refine (log_le_sub_one_of_pos (div_pos ha' hp)).trans ?_
    change (a:ℝ) / l - 1 ≤ 1 / l
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    exact hl.trans_eq (add_comm l 1)
  have h3 : (g:ℝ) ≤ log (b:ℝ) := by
    simpa only [Real.log_exp] using log_le_log (exp_pos _) hr.le
  linarith

theorem band_cell {k : ℕ} (hk : 2 ≤ k) {W τ : ℝ} (hw : 0 < W) (ht : 0 < τ)
    (hu : τ < 1) {g : ℕ} (hg : 2 ≤ g)
    (hb : 16 * (W + (k:ℝ) + 1 + 1/τ) ≤ Real.exp g)
    {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hfull : ∀ x : ℕ, 0 < x → bandGrade x = g → x ∈ S) :
    (∀ i ∈ S, bandGrade i = g → ∀ j ∈ S, bandGrade j = g →
      (i:ℝ)-1 ≤ 10*((j:ℝ)-1)) ∧
    W + ((k-1 : ℕ)+1:ℝ)*(Real.exp g/(4*((k:ℝ)+1))+1) ≤
      ((S.filter fun z => bandGrade z = g).card:ℝ) ∧
    1-τ/2 ≤ ∑ x ∈ S.filter (fun x => bandGrade x = g), (1:ℝ)/x := by
  let l := exp ((g:ℝ)-1)
  let u := exp (g:ℝ)
  have hp : 0 < l := exp_pos _
  have hq : 0 < u := exp_pos _
  have he : u = l * exp 1 := by
    unfold l u
    rw [← exp_add,sub_add_cancel]
  have h2 : 2*l < u := by
    rw [he,mul_comm 2]
    exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) hp
  have h3 : u < 3*l := by
    rw [he,mul_comm 3]
    exact mul_lt_mul_of_pos_left Real.exp_one_lt_three hp
  have hg' : 0 < g := by omega
  have ht' : (1:ℝ) ≤ 1/τ := (le_div_iff₀ ht).mpr (by linarith)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  change 16 * (W + (k:ℝ) + 1 + 1/τ) ≤ u at hb
  constructor
  · intro i hi hgi j hj hgj
    have h₁ : (i:ℝ) ≤ u := ((bandGrade_iff (hpos i hi) hg').mp hgi).2
    have h₂ : l < (j:ℝ) := ((bandGrade_iff (hpos j hj) hg').mp hgj).1
    linarith
  let a := ⌊l⌋₊ + 1
  let b := ⌊u⌋₊ + 1
  have ha : 0 < a := Nat.succ_pos _
  have hab : a ≤ b := Nat.succ_le_succ (Nat.floor_mono (by linarith : l ≤ u))
  have hl : (a:ℝ) ≤ l + 1 := by
    simpa only [a,Nat.cast_add,Nat.cast_one] using add_le_add_left (Nat.floor_le hp.le) 1
  have hr : u < (b:ℝ) := by simpa only [b,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one u
  have hsub : Ico a b ⊆ S.filter (fun z => bandGrade z = g) := by
    intro x hx
    obtain ⟨hax,hxb⟩ := mem_Ico.mp hx
    have hx' : 0 < x := ha.trans_le hax
    have hgrade := (bandGrade_iff hx' hg').mpr
      ⟨(Nat.floor_lt hp.le).mp hax,
       le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ hxb)) (Nat.floor_le hq.le)⟩
    exact mem_filter.mpr ⟨hfull x hx' hgrade,hgrade⟩
  constructor
  · refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
    rw [Nat.card_Ico,Nat.cast_sub hab,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
      sub_add_cancel,mul_add,mul_one]
    have hfrac : (k:ℝ) * (u/(4*((k:ℝ)+1))) ≤ u/4 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    change W + ((k:ℝ) * (u/(4*((k:ℝ)+1))) + k) ≤ (b:ℝ) - a
    linarith
  · have hlow : 2/τ ≤ l := by
      rw [show (2:ℝ) / τ = 2 * (1/τ) by ring]
      linarith
    exact (band_cell_log ht ha hl hr hlow).trans ((band_telescoping ha hab).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))

end
end Rigidity
