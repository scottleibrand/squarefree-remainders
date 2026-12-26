import EarlyLog

/-! The limiting coefficient for fixed-window failure density α(L) is the
same θ obtained from full-period coverage and the minimum witness count.
No lower bound on θ or Wieferich-prime hypothesis is used. -/
namespace ShiftGap.Early
open Finset Real Filter
open scoped Classical Topology
noncomputable section

theorem fixed_pattern {s : Finset ℕ} (hs : Envelope.Good s) (m : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      -log (α L) ≤ (kappa*Envelope.fraction s m + 2*δ)*L*log L +
        (log (D s) + kappa*Envelope.cycle s + 1)*L := by
  filter_upwards [supply s pos,eventually_gt_atTop 0] with L h lp
  obtain ⟨B,big,cost,t,ht,dis,eq,cap,long⟩ := h _ (Envelope.count_le s m L)
  have a := log_filling hs ht dis eq cap long lp (lp.trans_le big)
  have tc : t.card = Envelope.count s m L := eq
  have le : (t.card:ℝ) ≤ L := by exact_mod_cast tc.le.trans (Envelope.count_le ..)
  have size := (Envelope.interval hs m L).2
  rw [← tc] at size
  have small := mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 2*(t.card:ℝ))
  have loss := mul_le_mul_of_nonneg_left le (by
    have := log_natCast_nonneg L
    positivity : 0 ≤ 2*δ*log L)
  have main := mul_le_mul_of_nonneg_left size (mul_nonneg kappa_pos.le (log_natCast_nonneg L))
  have extra := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg (α:=ℝ) L))
    (mul_nonneg kappa_pos.le (Nat.cast_nonneg (α:=ℝ) (Envelope.cycle s)))
  have a1 := mul_le_mul_of_nonneg_left (show 1 ≤ (L:ℝ) by exact_mod_cast lp)
    (log_natCast_nonneg (D s))
  linarith

theorem loss_upper {γ : ℝ} (h : Envelope.θ < γ) :
    ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, -log (α L) ≤ γ*L*log L + C*L := by
  have diff : Envelope.θ < γ/kappa := (lt_div_iff₀ kappa_pos).mpr (by rw [mul_comm,kappa_mul];exact h)
  obtain ⟨s,m,hs,lt⟩ := Envelope.choose diff
  rw [lt_div_iff₀ kappa_pos,mul_comm] at lt
  let δ := (γ-kappa*Envelope.fraction s m)/2
  have pos : 0 < δ := by unfold δ;linarith
  have eq : kappa*Envelope.fraction s m + 2*δ = γ := by unfold δ;ring
  have a := fixed_pattern hs m pos
  rw [eq] at a
  exact ⟨_,a⟩

def rate (L : ℕ) : ℝ := -log (α L) / (L * log (L:ℝ))

lemma log_grows : Tendsto (fun L : ℕ => log (L:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sharp : Tendsto rate atTop (𝓝 Envelope.θ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have t := min_limit.sub (log_grows.const_div_atTop 7)
    rw [sub_zero] at t
    filter_upwards [t.eventually (lt_mem_nhds ha),eventually_gt_atTop 1] with L h big
    have lg := log_pos (show 1 < (L:ℝ) by exact_mod_cast big)
    have lp : 0 < L := by omega
    apply lt_of_lt_of_le h
    change (minimum L:ℝ)/L - 7/log L ≤ rate L
    rw [rate,le_div_iff₀ (by positivity)]
    convert loss_lower lp using 1
    field_simp
  intro b hb
  obtain ⟨γ,hg,lt⟩ := exists_between hb
  obtain ⟨C,upper⟩ := loss_upper hg
  have t := (tendsto_const_nhds (x:=γ)).add (log_grows.const_div_atTop C)
  rw [add_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds lt),upper,eventually_gt_atTop 1] with L h bd big
  have lg := log_pos (show 1 < (L:ℝ) by exact_mod_cast big)
  have lp : 0 < L := by omega
  apply lt_of_le_of_lt _ h
  change rate L ≤ γ + C/log L
  rw [rate,div_le_iff₀ (by positivity)]
  convert bd using 1
  field_simp

end
end ShiftGap.Early
