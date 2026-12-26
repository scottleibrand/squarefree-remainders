import TripleBurst
import PairRate

/-! The stopped sieve with the improved large-witness budget. -/
namespace ShiftGap.Rankin.Three
open Finset Branch PairBound Filter Real
open scoped Classical
noncomputable section

variable {v : Shifts} {L R n k j l X : ℕ} {δ ε γ α : ℝ} {G : Family} {A F : Finset ℕ}
  {P₀ : ℕ → Prop}

lemma fresh (cap : ∀ i < L, v i ≤ R) (inj : Set.InjOn v ↑(range L)) (scale : 6*l = 137*k)
    (ok : demand v G L (R^(286*k)) n δ)
    (sparse : (marked l R n).card ≤ 298*k)
    (enough : ((298*k:ℕ):ℝ) < L*(δ/2)) (dp : 0 < δ) :
    thick v G L (R^(137*k)) (R^(286*k)) (δ/2) n := by
  rw [← scale]
  intro s hs sel small
  have e := ok s (fun q hq => (hs q hq).1) sel small
  let I := untouched v L n s
  let D := I.filter (needed v G (R^(6*l)) n)
  have a : (I.card:ℝ) ≤ (clear v G L n).card + (D.card:ℝ) + ((298*k:ℕ):ℝ) :=
    by exact_mod_cast (covered cap inj G l n s).trans (Nat.add_le_add_left sparse _)
  have lt : (L:ℝ)*(δ/2) < D.card := by
    change _ ≤ (I.card:ℝ) at e
    linarith
  have pos : 0 < D.card := by
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (L:ℝ)*(δ/2)) lt
  have le : I.card ≤ L := (card_le_card (filter_subset ..)).trans_eq (card_range L)
  exact ⟨(card_pos.mp pos).mono (filter_subset ..),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity : 0 ≤ δ/2)).trans lt.le⟩

theorem combined (s : Triple.Deck k j R) (scale : 6*l = 137*k)
    (he : 0 ≤ ε) (dp : 0 < δ) (ok : thin F (1+ε) (δ/2))
    (cap : ∀ i < L, v i ≤ R) (inj : Set.InjOn v ↑(range L))
    (enough : ((298*k:ℕ):ℝ) < L*(δ/2))
    (size : ∀ n ∈ A, R < n ∧ n ≤ R^(709*k))
    (need : ∀ n ∈ A, demand v G L (R^(286*k)) n δ) :
    (A.card:ℝ) ≤ (R:ℝ)^(423*k+37) + price (R^(709*k)) (R^(137*k)) (R^(286*k)) ε *
      cost F^F.card := by
  have rp := s.pos
  let D := A.filter (fun n => 298*k < (marked l R n).card)
  let E := A.filter (fun n => ¬298*k < (marked l R n).card)
  have d : D.card ≤ R^(423*k+37) := Triple.burst s scale
    (fun n h => size n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have e := many_tree (B:=R^(137*k)) (T:=R^(286*k)) he (by positivity) ok
    (by positivity) ∅ E (by simp [valid]) (G:=G) (by simp)
    (by rw [P,prod_empty];exact Nat.mul_pos (by positivity) (by positivity)) (by simp [Pattern])
    (fun n h => (size n (mem_filter.mp h).1).2) (v:=v) (L:=L)
    (fun n h => fresh cap inj scale (need n (mem_filter.mp h).1)
      (le_of_not_gt (mem_filter.mp h).2) enough dp)
  rw [empty] at e
  have id : A.card = D.card + E.card := (card_filter_add_card_filter_not ..).symm
  rw [id,Nat.cast_add]
  exact add_le_add (by exact_mod_cast d) e

def tax (k : ℕ) : ℝ := 1 / ((423*k:ℕ):ℝ)

lemma price_box (kp : 1 ≤ k) (rp : 0 < R) :
    price (R^(709*k)) (R^(137*k)) (R^(286*k)) (tax k) = 2*(R:ℝ)^(423*k+1) := by
  unfold price tax
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← pow_add,show 137*k+286*k=423*k by omega]
  have eq : (R:ℝ)^(709*k) / (R:ℝ)^(286*k) = (R:ℝ)^(423*k) := by
    rw [div_eq_iff (by positivity),← pow_add,show 423*k+286*k=709*k by omega]
  have ne : 423*k ≠ 0 := by omega
  rw [eq,one_div,Real.pow_rpow_inv_natCast (by positivity) ne,pow_succ]
  ring

end
end ShiftGap.Rankin.Three
