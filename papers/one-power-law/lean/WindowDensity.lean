import WindowTree
import BranchRate

/-! The upper density bound is absolute, with all integers in the denominator.
The limit exists, and is positive exactly when a finite order covering exists. -/
namespace ShiftGap.Window
open Branch Filter Finset
open scoped Topology Classical
noncomputable section
set_option exponentiation.threshold 1024

theorem freq_failures {B X : ℕ} (hB : 0 < B) (size : B^370 ≤ X) :
    rate Fails X ≤ (2:ℝ)^257 / X + 2 / (10:ℝ)^514 + 257 / (B:ℝ) := by
  have hx := (Nat.pow_pos hB).trans_le size
  let A := (Ioc 0 X).filter (oddsOnly Fails)
  have h := count_failures hB size A (fun _ hn => (mem_Ioc.mp (mem_filter.mp hn).1).2)
    (fun _ hn => (mem_filter.mp hn).2.1) (fun _ hn => (mem_filter.mp hn).2.2)
  change (A.card:ℝ) / (X:ℝ) ≤ _
  rw [div_le_iff₀ (by positivity),add_mul,add_mul,div_mul_cancel₀ _ (by positivity)]
  apply h.trans_eq
  rw [div_mul_eq_mul_div,mul_comm (257 / (B:ℝ))]

theorem density_cap {d : ℝ} (lim : Tendsto (rate Fails) atTop (𝓝 d)) :
    d ≤ 2 / (10:ℝ)^514 := by
  have allB (B : ℕ) (hb : 0 < B) : d ≤ 2 / (10:ℝ)^514 + 257 / (B:ℝ) := by
    have z : Tendsto (fun X : ℕ => (2:ℝ)^257/X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (z.add (tendsto_const_nhds (x:=2 / (10:ℝ)^514))).add
      (tendsto_const_nhds (x:=257 / (B:ℝ)))
    rw [zero_add] at h
    apply le_of_tendsto_of_tendsto lim h
    filter_upwards [eventually_ge_atTop (B^370)] with X hx
    exact freq_failures hb hx
  have z : Tendsto (fun B : ℕ => (257:ℝ)/B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:=2 / (10:ℝ)^514)).add z
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (1:ℕ)] with B hb
  exact allB B hb

theorem density_sign {d : ℝ} (lim : Tendsto (rate Obstruction) atTop (𝓝 d)) :
    0 < d ↔ OrderCover := by
  rw [order_criterion]
  constructor
  · intro pos no
    have z : ∀ X, rate Obstruction X = 0 := by
      intro X
      exact (freq_congr (X:=X) (F:=oddsOnly Obstruction)
        (fun n _ => ⟨fun h => no n h.2,False.elim⟩)).trans (freq_false X)
    have eq : d = 0 := tendsto_nhds_unique lim (Tendsto.congr (fun x => (z x).symm)
      tendsto_const_nhds)
    exact pos.ne eq.symm
  intro cov
  obtain ⟨D,a,hd,_,ap⟩ := transfer36 (by decide : Nat.Coprime 7 36) cov
  have low : 1/(2*(D:ℝ)) ≤ d := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (2*D)] with X hx
    have x : 0 < X := by omega
    have rep (n : ℕ) : n ≡ a [MOD D] → oddsOnly Obstruction n := by
      intro h
      obtain ⟨h7,ob⟩ := ap n h
      have h2 := h7.of_dvd (by decide : 2 ∣ 36)
      exact ⟨Nat.odd_iff.mpr (Eq.trans h2 (by decide)),ob⟩
    apply le_trans _ (freq_mono (F:=fun n => n ≡ a [MOD D]) (X:=X)
      (G:=oddsOnly Obstruction) (fun n _ => rep n))
    have m : count X (fun n => n ≡ a [MOD D]) = (WeightedGap.ap 1 X D a).card := by
      rw [count_eq,WeightedGap.ap]
      apply congrArg Finset.card
      congr 1
    rw [freq,m,le_div_iff₀ (by positivity)]
    apply le_trans _ (WeightedGap.apBounds 1 X D a hd).1
    have h : 2*(D:ℝ) ≤ X := by exact_mod_cast hx
    field_simp
    linarith
  exact lt_of_lt_of_le (by positivity) low

/-- Quantitative density, unconditional cap, and the obstruction alternative. -/
theorem main_result : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2/(10:ℝ)^514 ∧ (0 < d ↔ OrderCover) ∧
    ∀ F, Family F True → Tendsto (rate F) atTop (𝓝 d) ∧
      ∀ X, 2^32 ≤ depth X → |rate F X - d| ≤ 4/(2:ℝ)^saving (depth X) := by
  obtain ⟨d,h⟩ := density_rate
  have lim := (h _ family_obstruction).1
  exact ⟨d,ge_of_tendsto lim (Eventually.of_forall (fun _ => freq_nn ..)),
    density_cap (h _ family_pos).1,density_sign lim,h⟩

end
end ShiftGap.Window
