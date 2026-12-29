import Rigidity.SpectralCut
import Rigidity.SpectralCritical
import Rigidity.SpectralWords
import Rigidity.PriceCut

/-! The cumulative transfer power equals the weight of all vertices
through level n. Grouping these by geometric price shells gives a
linear bound even for this cumulative quantity. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {n m : ℕ} {d z R : ℝ}

def spectralWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => spectralJoin (spectralWords n) (spectralWords n)

theorem spectralWords_mem (w : List Bool) (n : ℕ) :
    w ∈ spectralWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [spectralWords]
  | succ n ih =>
    cases w with
    | nil => simp [spectralWords,spectralJoin]
    | cons b w => simp [spectralWords,spectralJoin_mem,ih]

theorem spectralWords_sum (g : List Bool → ℝ) (n : ℕ) :
    ∑ w ∈ spectralWords (n+1), g w =
      g [] + ∑ b : Bool, ∑ w ∈ spectralWords n, g (b :: w) := by
  let S := spectralWords n
  have hd : Disjoint (S.image (List.cons false)) (S.image (List.cons true)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    simp at h
  rw [spectralWords,spectralJoin,sum_insert (by simp),sum_union hd,
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2),Fintype.sum_bool,add_comm
      (∑ w ∈ spectralWords n, g (false :: w))]

theorem price_cumulative (x : PriceSpace) (d : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), spectralPower priceChild priceRatio d j x =
      ∑ w ∈ spectralWords n, (priceAt x.val w)^(-d) := by
  induction n generalizing x with
  | zero => simp [spectralPower,spectralWords,priceAt]
  | succ n ih =>
    rw [sum_range_succ',spectralWords_sum,add_comm]
    simp only [spectralPower,spectralStep,priceAt,one_rpow]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [←mul_sum,ih,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_rpow (by linarith [(x.val [] b).2.1]) (priceAt_pos _ _).le]
    rfl

theorem spectralWord_bound (hz : limitingExponent z) (hz' : z < 1)
    (x : PriceSpace) (hR : 1 ≤ R) (n : ℕ) :
    (((spectralWords n).filter fun w => priceAt x.val w ≤ R).card:ℝ) ≤ (12*R)^(z/(1-z)) := by
  let S := (spectralWords n).filter fun w => priceAt x.val w ≤ R
  obtain ⟨W,hin,hmem,ho⟩ := price_enumerate S
  have hw (i) : W i ∈ S := (hmem _).mpr ⟨i,rfl⟩
  have hcl (i) (u) (hu : u <+: W i) : ∃ j, W j = u := by
    obtain ⟨he,h⟩ := mem_filter.mp (hw i)
    exact (hmem u).mp (mem_filter.mpr ⟨(spectralWords_mem _ _).mpr
      (hu.length_le.trans ((spectralWords_mem _ _).mp he)),(priceAt_mono _ hu).trans h⟩)
  obtain ⟨L,hL⟩ := spectralLabels_exists W hin hcl ho
  have hs : 0 < S.card := card_pos.mpr ⟨[],mem_filter.mpr
    ⟨(spectralWords_mem _ _).mpr (Nat.zero_le _),hR⟩⟩
  have h := priceAt_budget hz (by omega) x hL hR (fun i => (mem_filter.mp (hw i)).2)
  apply le_trans _ (price_card_rate hz hz' (by positivity) hR h)
  exact_mod_cast Nat.le_succ S.card


theorem spectralWord_band (x : PriceSpace) {w : List Bool} (h : w ∈ spectralWords n) :
    ∃ m ∈ range (n+1), (5:ℝ)^m ≤ priceAt x.val w ∧ priceAt x.val w ≤ 5^(m+1) := by
  have hi (y : PriceBox) (t : List Bool) : priceAt y t ≤ 5^t.length := by
    induction t generalizing y with
    | nil => simp [priceAt]
    | cons b t ih =>
      rw [priceAt,List.length_cons,pow_succ,mul_comm]
      exact mul_le_mul (ih _) (y [] b).2.2
        (le_trans (by norm_num) (y [] b).2.1) (by positivity)
  have hl := (hi x.val w).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5)
    ((spectralWords_mem _ _).mp h))
  clear h
  induction n with
  | zero =>
    exact ⟨0,by simp,by simpa using priceAt_min x.val w,
      hl.trans (by norm_num)⟩
  | succ n ih =>
    rcases le_total (priceAt x.val w) (5^n) with e|e
    · obtain ⟨m,hm,a,b⟩ := ih e
      exact ⟨m,mem_range.mpr ((mem_range.mp hm).trans (Nat.lt_succ_self _)),a,b⟩
    exact ⟨n,mem_range.mpr (by omega),e,hl⟩

theorem spectral_layer (hz : limitingExponent z) (hz' : z < 1)
    (x : PriceSpace) (n m : ℕ) :
    ∑ w ∈ spectralWords n,
      (if priceAt x.val w ≤ 5^(m+1) then ((5:ℝ)^m)^(-(z/(1-z))) else 0) ≤
        60^(z/(1-z)) := by
  let d := z/(1-z)
  have hp : 0 < (5:ℝ)^m := by positivity
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (spectralWord_bound hz hz' x (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n:=m+1)) n)
    (rpow_nonneg hp.le _))
  change (12*(5:ℝ)^(m+1))^d * ((5:ℝ)^m)^(-d) ≤ 60^d
  rw [show 12*(5:ℝ)^(m+1) = 60 * 5^m by rw [pow_succ];ring,
    mul_rpow (by norm_num) hp.le,rpow_neg hp.le,mul_assoc,
    mul_inv_cancel₀ (rpow_pos_of_pos hp d).ne',mul_one]

theorem price_cumulative_bound (hz : limitingExponent z) (hz' : z < 1)
    (n : ℕ) (x : PriceSpace) :
    ∑ j ∈ range (n+1), spectralPower priceChild priceRatio (z/(1-z)) j x ≤
      60^(z/(1-z))*((n:ℝ)+1) := by
  let d := z/(1-z)
  have hd : 0 < d := div_pos hz.1 (sub_pos.mpr hz')
  have he := sum_le_sum (s:=range (n+1)) fun m _ => spectral_layer hz hz' x n m
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] at he
  rw [price_cumulative]
  refine le_trans ?_ he
  refine sum_le_sum fun w hw => ?_
  obtain ⟨m,hm,hl,hu⟩ := spectralWord_band x hw
  apply le_trans _ (single_le_sum (fun j _ => ite_nonneg
    (rpow_nonneg (by positivity : (0:ℝ) ≤ 5^j) (-d)) le_rfl) hm)
  rw [ite_eq_left hu]
  exact rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr hd.le)

theorem price_power_bound (hz : limitingExponent z) (hz' : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, spectralPower priceChild priceRatio (z/(1-z)) n x ≤
      C*((n:ℝ)+1) := by
  refine ⟨60^(z/(1-z)),by positivity,fun n x => ?_⟩
  apply le_trans _ (price_cumulative_bound hz hz' n x)
  exact single_le_sum (fun j _ => (spectral_power_pos priceChild (r:=priceRatio)
    (fun i x => (priceRatio_bounds i x).1) (z/(1-z)) j x).le) (mem_range.mpr (Nat.lt_succ_self n))

end
end Rigidity
