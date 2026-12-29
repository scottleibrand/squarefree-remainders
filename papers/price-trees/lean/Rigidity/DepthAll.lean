import Rigidity.DepthCheck
import Rigidity.DepthSound

/-! Real-valued prefix and frozen terminal inequalities from all 64 histories. -/
namespace Rigidity
noncomputable section

theorem depthBoth {g : ℕ} (hg : g < 64) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    (z < 1 → 1-z < (depthRead z (depthPieces g)).1) ∧
    1 < (depthRead z (depthPieces g)).1 +
        (1-freezeRatio)*z*(depthRead z (depthPieces g)).2 := by
  have h := depthChecked g hg
  unfold suffixOK at h
  have he : tick depthClock = 1 := div_self clock_pos.ne'
  have ht : volume 0 = 0 := by simp [volume]
  have hs := depthRead_sound h (by simp [he,ht]) (by simp [he]) hz (by rwa [he])
  simpa only [ht,zero_add] using hs

theorem depthStart {g : ℕ} (hg : g < 64) : (depthRead 1 (depthPieces g)).1 = 0 := by
  have hh := depthChecked g hg
  unfold suffixOK at hh
  generalize depthPieces g = xs at *
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [depthOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨⟨hr,hl⟩,_⟩,_⟩,_⟩,_⟩ := hh
    have hlo : tick x.lo < 1 := (div_lt_one clock_pos).mpr (by exact_mod_cast hl.trans_eq hr)
    have hhi : tick x.hi = 1 := by rw [hr]; exact div_self clock_pos.ne'
    simp only [depthRead,hlo,ite_true,hhi,sub_self,zero_mul]

theorem frozen_terminal {g : ℕ} (hg : g < 64) {B s : ℝ} (hb : 0 < B) (hs : B ≤ s) :
    s < frozenArea g s B (freezeRatio*B) := by
  have hs' := hb.trans_le hs
  have hn := (depthBoth hg (div_pos hb hs') ((div_le_one hs').mpr hs)).2
  have hf : freezeRatio*B ≤ B := by unfold freezeRatio; linarith
  unfold frozenArea
  rw [max_eq_left hf]
  have hh := mul_lt_mul_of_pos_left hn hs'
  rw [mul_add,← mul_assoc s _ (depthRead _ _).2,
    show s*((1-freezeRatio)*(B/s)) = B-freezeRatio*B by field_simp, mul_one] at hh
  exact hh

theorem frozen_prefix {g : ℕ} (hg : g < 64) {B s t : ℝ} (hb : 0 < B) (hs : B ≤ s)
    (ht : freezeRatio*B ≤ t) (hu : t < s) : s-t < frozenArea g s B t := by
  have hs' := hb.trans_le hs
  by_cases h : B ≤ t
  · have he := (depthBoth hg (div_pos (hb.trans_le h) hs')
      ((div_le_one hs').mpr hu.le)).1 ((div_lt_one hs').mpr hu)
    have ha := mul_lt_mul_of_pos_left he hs'
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hs'.ne'] at ha
    simpa only [frozenArea,max_eq_right h,sub_self,zero_mul,add_zero] using ha
  have ht' := lt_of_not_ge h
  have hend := frozen_terminal hg hb hs
  have hf : 0 < freezeRatio*B := mul_pos (by norm_num [freezeRatio]) hb
  simp only [frozenArea,max_eq_left ht'.le,max_eq_left (ht.trans ht'.le)] at hend ⊢
  by_cases he : (depthRead (B/s) (depthPieces g)).2 ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he)]
  have hi : s-B ≤ s*(depthRead (B/s) (depthPieces g)).1 := by
    rcases hs.eq_or_lt with rfl|hlt
    · simp [div_self hb.ne', depthStart hg]
    have ha := mul_lt_mul_of_pos_left ((depthBoth hg (div_pos hb hs')
      ((div_le_one hs').mpr hs)).1 ((div_lt_one hs').mpr hlt)) hs'
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hs'.ne'] at ha
    exact ha.le
  nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_not_ge he))]

end
end Rigidity
