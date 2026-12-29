import Rigidity.NecRecord
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


theorem nec_counts {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (hn : 2 ≤ u*T) (hT : 0 < T)
    (hb : 0 < b) (hl : b ≤ t (Fin.last r)) (ht : Antitone t) (ht' : ∀ i,t i ≤ 1)
    (Ω : Finset (Finset ℕ)) (hΩ : Ω ⊆ (ambient (exp T)).powerset)
    (hm : exp (-(u^2*T)) ≤ ∑ a ∈ Ω, atomWeight (ambient (exp T)) a)
    (w : ∀ a : ↥Ω, NecSample v t b T a.val)
    (z : Fin (r+1) → BitColumn k → ℕ)
    (hz : ∀ a : ↥Ω, necHist (ambient (exp T)) (w a) = z)
    (i : Fin (r+1)) :
    ((∑ y, z i y : ℕ):ℝ) ≤ T*(t i-necNext t b i) + 4*u*T := by
  have hf := nec_next_bounds ht hl i
  have h0 : 0 < necNext t b i := hb.trans_le hf.1
  have hle := mul_le_mul_of_nonneg_left (show t i - necNext t b i ≤ 1 by linarith [ht' i]) hT.le
  rw [mul_one] at hle
  refine nec_count_limit (necCell t b T i) hu hu' hn hle ?_ hΩ hm ?_
  · rw [mul_sub]
    apply nec_harmonic_window (by positivity) (mul_le_mul_of_nonneg_left hf.2 hT.le)
    exact fun _ ha => (mem_filter.mp ha).2
  intro A ha
  let a : ↥Ω := ⟨A,ha⟩
  rw [← hz a]
  exact Nat.cast_le.mpr (nec_hist_bound _ (w a) _)

theorem nec_charged_bound {u : ℝ} (hT : 0 < T) (hr : r ≤ k) (hu : 0 < u)
    (hm : ∀ i, diagonalLine k ≤ W i ∧ W i ≤ necSpan v i)
    (z : Fin (r+1) → BitColumn k → ℕ)
    (hn : ∀ i, ((∑ y, z i y : ℕ):ℝ) ≤ T*(t i-necNext t b i) + 4*u*T)
    (hc : necFee k T C ≤ u^2*T)
    (he : -(u^2*T) ≤ necFee k T C + necCost z W - T * ∑ p, necCharge v W t p)
    {ε : ℝ} (heps : 2*u^2+((k:ℝ)+1)*4*u*Fintype.card (BitColumn k) ≤ ε) :
    b * ((finrank ℚ (necSpan v (Fin.last r)) - finrank ℚ (W (Fin.last r)) : ℕ):ℝ) ≤
      (∑ i, (t i - necNext t b i) *
        (partitionEntropy (necLaw (z i)) (necEq (W i)) -
          ((finrank ℚ (necSpan v i) - finrank ℚ (W i) : ℕ):ℝ))) + ε := by
  let H i := partitionEntropy (necLaw (z i)) (necEq (W i))
  let R i := ((finrank ℚ (necSpan v i) - finrank ℚ (W i) : ℕ):ℝ)
  let B := (Fintype.card (BitColumn k):ℝ)
  have hupp : necCost z W ≤ T * (∑ i, (t i-necNext t b i) * H i) + ((k:ℝ)+1)*4*u*B*T := by
    have hmm : (((r:ℝ)+1)*(4*u*T*B)) ≤ ((k:ℝ)+1)*4*u*B*T := by
      have hh : (r:ℝ) ≤ k := by exact_mod_cast hr
      have hb : 0 ≤ B := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right (add_le_add_left hh 1)
        (by positivity : 0 ≤ 4*u*T*B)).trans (le_of_eq (by ring))
    refine le_trans ?_ (add_le_add_right hmm _)
    have hcard : (∑ _i : Fin (r+1), 4*u*T*B) = ((r:ℝ)+1)*(4*u*T*B) := by simp
    rw [←hcard,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h1,h2⟩ := nec_entropy_bounds (z i) (W i)
    apply (mul_le_mul_of_nonneg_right (hn i) h1).trans
    rw [add_mul,mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _
  rw [nec_charge_sum t hm b] at he
  change -(u^2*T) ≤ necFee k T C + necCost z W -
    T * ((∑ i, (t i-necNext t b i) * R i) + b*R (Fin.last r)) at he
  apply le_of_mul_le_mul_left _ hT
  change T*(b*R (Fin.last r)) ≤ T*((∑ i, (t i-necNext t b i) * (H i-R i)) + ε)
  simp_rw [mul_sub _ (H _) (R _),sum_sub_distrib]
  change 2*u^2+((k:ℝ)+1)*4*u*B ≤ ε at heps
  linarith only [mul_le_mul_of_nonneg_left heps hT.le,hupp,hc,he]


theorem nec_from_record {N : ℕ} {u ε : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (hn : 2 ≤ u*N) (hT : 0 < (N:ℝ))
    (hb : 0 < b) (hc : necDualBound k C) (hr : r ≤ k)
    (hfee : necFee k N C ≤ u^2*N)
    (heps : 2*u^2+((k:ℝ)+1)*4*u*Fintype.card (BitColumn k) ≤ ε)
    (R : NecRecord k r N) (Ω : Finset (Finset ℕ)) (hΩ : Ω ⊆ (ambient (exp N)).powerset)
    (hf : ∀ A ∈ Ω, (A.card:ℝ) ≤ 2*N ∧ necFits b A R)
    (hm : exp (-(u^2*N)) ≤ ∑ a ∈ Ω, atomWeight (ambient (exp N)) a) :
    ∃ F : LooseFlag k r, approximateCharge F b ε := by
  have hne : Ω.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hm
    exact (exp_pos _).not_ge hm
  let t := necTimes R.2.1
  let v := R.1
  let z := necTable R
  obtain ⟨A,hA⟩ := hne
  obtain ⟨hv,ht,hl,_⟩ := (hf A hA).2
  have ht' (i : Fin (r+1)) : t i ≤ 1 := by
    rw [show t i = ((R.2.1 i).val:ℝ)/N from rfl,div_le_iff₀ hT,one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (R.2.1 i).isLt)
  have hw : ∀ a : ↥Ω, ∃ w : NecSample v t b N a.val, necHist (ambient (exp N)) w = z :=
    fun a => (hf a.val a.property).2.2.2.2
  choose w hz using hw
  let F : LooseFlag k r := {
    V := necSpan v
    aboveDiagonal := hv.above
    growing := hv.grows
    generated := hv.generated
    time := t
    timeRange := fun i => ⟨(hb.trans_le hl).trans_le (ht (Fin.le_last i)),ht' i⟩
    descending := ht
    law := fun i => necLaw (z i)
    nonneg := fun _ => nec_nonneg _
    total := fun _ => nec_total _
    supported := by
      rw [←hz ⟨A,hA⟩]
      exact nec_hist_support _ _
  }
  refine ⟨F,hl,hv.sep,?_⟩
  intro W hW hd
  have hc' := nec_counts hu hu' hn hT hb hl ht ht' Ω hΩ hm w z hz
  have hbound := nec_record_bound hc hr ht (hb.le.trans hl) hT hW
    (fun i => (hd i).1) Ω (fun a => mem_powerset.mp (hΩ a.property)) (fun a => (hf a.val a.property).1)
    w z hz
  exact nec_charged_bound hT hr hu hd z hc' hfee (exp_le_exp.mp (hm.trans hbound)) heps
end
end Rigidity
