import EarlyRate

/-! Minimum cost of a complete prime-square congruence certificate for the first L exponents. Lower bound. -/
namespace ShiftGap.Early
open Finset Real Filter Branch
open scoped Classical Topology
noncomputable section

variable {s t : Finset ℕ} {m L B X Y : ℕ} {u v δ : ℝ}

lemma factorial_bound (hs : Envelope.Good s) :
    s.card.factorial ≤ ∏ q ∈ s, q := by
  induction s using induction_on_max with
  | empty => simp
  | insert p s top ih =>
    have pp := (hs p (mem_insert_self ..)).1.pos
    have h : s ⊆ Ioo 0 p := fun q hq =>
      mem_Ioo.mpr ⟨(hs q (mem_insert_of_mem hq)).1.pos,top q hq⟩
    have sz := card_le_card h
    rw [Nat.card_Ioo] at sz
    have np : p ∉ s := fun a => (top p a).false
    rw [card_insert_of_notMem np,Nat.factorial_succ,prod_insert np]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hs q (mem_insert_of_mem hq)))

lemma modulus_cost (hs : Envelope.Good s) (h : (sample L s).Nonempty)
    (lp : 0 < L) :
    2*((minimum L:ℝ)*log L-L) ≤ log (D s) := by
  obtain ⟨n,hn⟩ := h
  have r : minimum L ≤ s.card :=
    Nat.find_min' _ ⟨s,hs,rfl,n,(mem_filter.mp hn).2.2⟩
  have f := (Nat.factorial_le r).trans (factorial_bound hs)
  have b : ((minimum L).factorial)^2 ≤ D s := by
    rw [D,modulus,prod_pow]
    exact (Nat.pow_le_pow_left f _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have p := Nat.factorial_pos (minimum L)
  have w := log_le_log (by positivity : 0 < (((minimum L).factorial:ℝ)^2))
    (by exact_mod_cast b : ((minimum L).factorial:ℝ)^2 ≤ D s)
  rw [log_pow,Nat.cast_ofNat] at w
  linarith [factorial_log lp (minimum L)]

theorem cost_floor (low : u < 2*Envelope.θ) :
    ∀ᶠ L : ℕ in atTop, ∀ s : Finset ℕ, Envelope.Good s → (sample L s).Nonempty →
      u*(L*log (L:ℝ)) ≤ log (D s) := by
  have h := (min_limit.sub (log_grows.const_div_atTop 1)).const_mul 2
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds low),eventually_gt_atTop 1] with L le big
  intro s hs c
  have lg := log_pos (show 1 < (L:ℝ) by exact_mod_cast big)
  have lp : 0 < L := by omega
  apply le_trans _ (modulus_cost hs c lp)
  have e := mul_le_mul_of_nonneg_right le.le (by positivity : 0 ≤ (L:ℝ)*log L)
  refine e.trans_eq ?_
  field_simp

end
end ShiftGap.Early
