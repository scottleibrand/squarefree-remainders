import Rigidity.DepthFields

namespace Rigidity
open Real
noncomputable section

theorem clock_pos : (0:ℝ) < depthClock := by exact_mod_cast (show 0 < depthClock by decide +kernel)
theorem creditDen_pos : (0:ℝ) < creditDen := by exact_mod_cast (show 0 < creditDen by decide +kernel)

private theorem volume_succ (t : ℕ) (x : DepthPiece) (hl : x.lo < x.hi) :
    volume (t + depthArea x) = volume t + (tick x.hi - tick x.lo) * reward x.credit := by
  have hd := clock_pos
  have hc := creditDen_pos
  unfold volume depthArea tick reward
  push_cast [Nat.cast_sub hl.le]
  field_simp

private theorem clear_left {t : ℕ} {x : DepthPiece}
    (h : depthClock * creditDen < t + depthArea x + x.lo * creditDen) :
    1 - tick x.lo < volume (t + depthArea x) := by
  have hd := clock_pos
  have hc := creditDen_pos
  have h' : (depthClock:ℝ) * creditDen < (t + depthArea x : ℕ) + (x.lo:ℝ)*creditDen := by
    exact_mod_cast h
  unfold tick volume
  field_simp
  linarith

private theorem clear_right {t : ℕ} {x : DepthPiece}
    (h : 20000 * (depthClock * creditDen) < 20000*t + 18249*x.hi*x.credit) :
    1 < volume t + (1-freezeRatio)*tick x.hi*reward x.credit := by
  have hd := clock_pos
  have hc := creditDen_pos
  have h' : 20000 * ((depthClock:ℝ) * creditDen) <
      20000*(t:ℝ)+18249*x.hi*x.credit := by exact_mod_cast h
  unfold volume tick reward freezeRatio
  field_simp
  linarith

private theorem interpolate {u l r h z : ℝ} (a : 1 - r ≤ u)
    (b : 1 - l < u + (r-l)*h) (c : l < z) (d : z < r) :
    1 - z < u + (r-z)*h := by
  rcases le_or_gt h 1 with hh|hh
  · nlinarith [mul_nonneg (sub_nonneg.mpr c.le) (sub_nonneg.mpr hh)]
  · nlinarith [mul_pos (sub_pos.mpr d) (sub_pos.mpr hh)]

theorem depthRead_sound {xs : List DepthPiece} {r t : ℕ} {z : ℝ}
    (h : depthOK xs r t = true) (h₁ : 1 - tick r ≤ volume t)
    (h₂ : tick r < 1 → 1 - tick r < volume t) (hz : 0 < z) (hr : z ≤ tick r) :
    (z < 1 → 1-z < volume t + (depthRead z xs).1) ∧
    1 < volume t + (depthRead z xs).1 + (1-freezeRatio)*z*(depthRead z xs).2 := by
  induction xs generalizing r t with
  | nil =>
    simp only [depthOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have he : 100000001 * ((depthClock:ℝ) * creditDen) < 100000000*(t:ℝ) := by
      exact_mod_cast h.2
    have hu : 1 < volume t := by
      have hp := mul_pos clock_pos creditDen_pos
      rw [volume,lt_div_iff₀ hp]
      linarith
    simp only [depthRead,mul_zero,add_zero]
    exact ⟨fun _ => by linarith,hu⟩
  | cons x xs ih =>
    simp only [depthOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl,hl⟩,hp⟩,hc⟩,hb⟩,ht⟩ := h
    have hb' := clear_left (x:=x) hb
    rw [depthRead]
    split
    next hlt =>
      have hu := clear_right (x:=x) (t:=t) hc
      constructor
      · intro hz'
        rcases hr.eq_or_lt with e | hne
        · simp only [e,sub_self,zero_mul,add_zero]
          exact h₂ (e ▸ hz')
        rw [volume_succ _ _ hl] at hb'
        exact interpolate h₁ hb' hlt hne
      · exact freezeEndpoint (div_nonneg (Nat.cast_nonneg _) creditDen_pos.le)
          (by norm_num [freezeRatio]) hr hu
    next hle =>
      have hw := ih ht hb'.le (fun _ => hb') (not_lt.mp hle)
      rw [volume_succ _ _ hl] at hw
      simpa only [add_assoc] using hw

end
end Rigidity
