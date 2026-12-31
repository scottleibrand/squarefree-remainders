import StefWindows
namespace StefPrime
open StefCount Real Finset Filter
noncomputable section

def target (x : ℝ) := x / (log x)^beta / (log (log x))^((3:ℝ)/2)

def OrderReal (E : ℕ → Finset ℕ) : Prop := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
  ∀ᶠ x : ℝ in atTop, l * target x ≤ (E ⌊x⌋₊).card ∧
    ((E ⌊x⌋₊).card:ℝ) ≤ u * target x

theorem beta_gt : 0 < beta := by
  have h : 0 < log 3 := zero_lt_one.trans gpos
  have b := log_lt_sub_one_of_pos h gpos.ne'
  unfold beta
  field_simp
  linarith

def floorLoss : ℝ := 2^beta * 2^((3:ℝ)/2)

theorem rounding : ∀ᶠ x : ℝ in atTop, target x ≤ 2 * shape ⌊x⌋₊ ∧
    shape ⌊x⌋₊ ≤ floorLoss * target x := by
  have f : Tendsto (fun x : ℝ => log (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  filter_upwards [f.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℝ)]
    with x hx x1
  let n : ℝ := ⌊x⌋₊
  change 2 ≤ log n at hx
  have n1 : 1 ≤ n := by
    have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using x1)
    unfold n
    exact_mod_cast h
  have n0 := zero_lt_one.trans_le n1
  have nx : n ≤ x := Nat.floor_le (zero_le_one.trans x1)
  have xn : x ≤ 2*n := by linarith only [show x < n+1 from Nat.lt_floor_add_one x,n1]
  have ln : 0 < log n := by linarith
  have lln : 0 < log (log n) := log_pos (by linarith)
  have comp (v w : ℝ) (hv : 2 ≤ v) (hw : 0 < w) (hh : w ≤ 2*v) : log w ≤ 2*log v := by
    have a := log_le_log hw hh
    rw [log_mul (by norm_num) (by linarith)] at a
    linarith only [a,log_le_log (by norm_num) hv]
  have c : log x ≤ 2 * log n := by
    have a := log_le_log (zero_lt_one.trans_le x1) xn
    rw [log_mul (by norm_num) n0.ne'] at a
    linarith only [a,hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have a := log_le_log n0 nx
  have aa := log_le_log ln a
  have cc := comp _ _ hx (ln.trans_le a) c
  have d := rpow_le_rpow ln.le a beta_gt.le
  have dd := rpow_le_rpow lln.le aa (by norm_num : (0:ℝ) ≤ (3:ℝ)/2)
  have e := rpow_le_rpow (ln.le.trans a) c beta_gt.le
  have ee := rpow_le_rpow (lln.le.trans aa) cc (by norm_num : (0:ℝ) ≤ (3:ℝ)/2)
  rw [mul_rpow (by norm_num) ln.le] at e
  rw [mul_rpow (by norm_num) lln.le] at ee
  change target x ≤ 2 * target n ∧ target n ≤ floorLoss * target x
  unfold target floorLoss
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity) xn (by positivity) d) (by positivity) dd
  · have lx := ln.trans_le a
    have llx := lln.trans_le aa
    rw [div_div,div_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ x * ((2^beta * log n ^ beta) *
            (2^((3:ℝ)/2) * log (log n)^((3:ℝ)/2))) :=
        mul_le_mul nx (mul_le_mul e ee (by positivity) (by positivity)) (by positivity)
          (zero_le_one.trans x1)
      _ = _ := by ring

theorem lift {E : ℕ → Finset ℕ} {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h : ∀ᶠ N : ℕ in atTop, l * shape N ≤ (E N).card ∧
    ((E N).card:ℝ) ≤ u * shape N) : OrderReal E := by
  refine ⟨l/2, u * floorLoss, by positivity, by unfold floorLoss;positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h,rounding] with x m q
  constructor
  · exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left q.1 hl.le]) m.1
  · exact m.2.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left q.2 hu.le)

theorem allEndpoints (main : ∀ A : ℝ, 1 < A → Matching A) :
    (∀ A : ℝ, 1 < A → OrderReal (exceptions A) ∧ OrderReal (separated A)) ∧
    (∀ d : ℝ, 0 < d → OrderReal (quiet d)) := by
  have op (A : ℝ) (ha : 1 < A) : OrderReal (exceptions A) := by
    obtain ⟨_,_,hl,hu,h⟩ := main _ ha
    exact lift hl hu h
  constructor
  · intro A ha
    have a2 : 1 < A+1 := by linarith
    obtain ⟨l,_,hl,_,h⟩ := main _ a2
    obtain ⟨_,u,_,hu,k⟩ := main _ ha
    refine ⟨op _ ha,lift hl hu ?_⟩
    filter_upwards [h,k] with N m q
    exact ⟨m.1.trans (by exact_mod_cast card_le_card (bracket A N).1),
      le_trans (by exact_mod_cast card_le_card (bracket A N).2) q.2⟩
  · intro d hd
    rw [show quiet d = exceptions (exp d) from funext (quiet_eq hd)]
    exact op _ (one_lt_exp_iff.mpr hd)

end
end StefPrime
#print axioms StefPrime.rounding
#print axioms StefPrime.allEndpoints
