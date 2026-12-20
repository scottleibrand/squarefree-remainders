import PairMargin

/-! A positive margin on the first j tests gives a stronger exponent for
rare failures, with a smaller success quota than in the two-thirds result. -/
namespace ShiftGap.Rankin
open Finset Real PairBound Filter Branch
open scoped Classical
noncomputable section

variable {k : ℕ} {γ ε α : ℝ} {G : Family} {P₀ : ℕ → Prop}

lemma powers_inj (j : ℕ) : Set.InjOn powers ↑(range j) := by
  intro i _ m _ e
  have := (Nat.pow_right_injective (by decide : 2 ≤ 2)) e
  omega

lemma quota_count (kp : 2 ≤ k) (gp : 0 < γ) (ok : margin G P₀ γ)
    (ap : 0 ≤ α) (rate : ((18*k+23:ℕ):ℝ) ≤ ((30*k:ℕ):ℝ)*α) :
    globalCount (fun n => P₀ n ∧
      ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*quota k γ) α := by
  obtain ⟨D,dp,bd⟩ := window_cost kp (by positivity : 0 < γ/2)
  apply sum_blocks kp dp _ ap rate
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (((6*k:ℕ):ℝ)/(γ/2/2)))
  filter_upwards [margin_demand kp gp ok,bd,lim] with j need count big
  intro A blk prop
  have cap (i : ℕ) (hi : i < j) : powers i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) (by omega : 1+i ≤ j)
  exact count powers G A j cap (powers_inj j)
    ((div_lt_iff₀ (by positivity)).mp big) blk
    (fun n h => need n (blk n h) (prop n h).1 (prop n h).2)

lemma choose_power (he : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ((18*k+23:ℕ):ℝ) ≤ ((30*k:ℕ):ℝ)*(3/5+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2+1/ε)
  have le : (2:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 2 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < k)
  refine ⟨k,kp.le,?_⟩
  push_cast
  linarith

theorem margin_count (he : 0 < ε) (gp : 0 < γ) (ok : margin G P₀ γ) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fun n => P₀ n ∧
      ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*η) (3/5+ε) := by
  obtain ⟨k,kp,rate⟩ := choose_power he
  exact ⟨quota k γ,by unfold quota;positivity,quota_count kp gp ok (by positivity) rate⟩

theorem local_margin (G : Family) (ρ : ℝ) :
    margin G (fun n => localBound G (length n) n n ρ) (1-ρ) := by
  apply Eventually.of_forall
  intro j n le load s hs sel low
  have short : localBound G j n n ρ := by
    intro t ht m
    apply load t _ m
    intro q hq
    obtain ⟨pr,gq,i,hi⟩ := ht q hq
    obtain ⟨rng,hit⟩ := mem_filter.mp hi
    exact ⟨pr,gq,i,mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp rng).trans_le le),hit⟩⟩
  exact remain short hs sel low

theorem envelope_margin (lt : γ < Envelope.θ) :
    margin Orders.allPrimes (fun _ => True) γ := by
  filter_upwards [Envelope.uniform lt] with j bd
  exact fun n _ _ s hs _ _ => bd s hs n

end
end ShiftGap.Rankin

namespace PairBound
lemma globalCount.mono {P Q : ℕ → Prop} {α : ℝ} (c : globalCount P α)
    (sub : ∀ n, Q n → P n) : globalCount Q α := by
  obtain ⟨C,cp,h⟩ := c
  exact ⟨C,cp,fun X xp S up e => h X xp S up (fun n hn => sub n (e n hn))⟩
end PairBound
