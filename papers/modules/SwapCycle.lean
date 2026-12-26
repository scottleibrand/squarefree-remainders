import SwapBound
import Mathlib.Data.ZMod.Basic

/-! A translated test on a cyclic group. A common decrement of one
turns the directed comparison into a two-sided estimate. -/
namespace SwapCounts
open Finset
open scoped Classical
noncomputable section
variable {M : ℕ} [NeZero M] {η : ℝ} {k t : ℕ}

lemma walk (v : ZMod M → ℝ) {r : ℝ} (rp : 0 ≤ r) (step : ∀ z, v (z+1) ≤ v z + r)
    (x y : ZMod M) : v x ≤ v y + M*r := by
  have incr (n : ℕ) : v (y+n) ≤ v y + n*r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,Nat.cast_succ]
      exact (step _).trans (by linarith only [ih])
  have h := incr (x-y).val
  rw [ZMod.natCast_zmod_val,add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (ZMod.val_lt (x-y)).le) rp))

lemma orbit (v : ZMod M → ℝ) {r : ℝ} (close : ∀ x y, v x ≤ v y + r) :
    |v 0 - (∑ z, v z) / (M:ℝ)| ≤ r := by
  have left := sum_le_sum (s:=univ) (fun z _ => close z 0)
  have right := sum_le_sum (s:=univ) (fun z _ => close 0 z)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at left
  rw [sum_add_distrib,sum_const,sum_const,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul] at right
  have mp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [abs_le,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ mp,
      sub_le_iff_le_add,add_comm r,← sub_le_iff_le_add,le_div_iff₀ mp]
  constructor <;> linarith only [left,right]

def select (D : Family) (v : Finset ℕ → ZMod M) (P : ZMod M → Prop) (z : ZMod M) :=
  D.filter fun s => P (v s - z)

def average (P : ZMod M → Prop) := (∑ z : ZMod M, if P z then (1:ℝ) else 0) / (M:ℝ)

lemma rotate (D : Family) (v : Finset ℕ → ZMod M) (P : ZMod M → Prop) :
    (∑ z : ZMod M, ((select D v P z).card:ℝ)) / (M:ℝ) = D.card * average P := by
  have eq (z : ZMod M) : ((select D v P z).card:ℝ) =
      ∑ s ∈ D, if P (v s-z) then (1:ℝ) else 0 := by
    rw [select,card_filter,Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [eq]
  rw [sum_comm]
  have e (s : Finset ℕ) : (∑ z : ZMod M, if P (v s - z) then (1:ℝ) else 0) =
      ∑ z : ZMod M, if P z then (1:ℝ) else 0 :=
    (Equiv.subLeft (v s)).sum_comp (fun z => if P z then (1:ℝ) else 0)
  simp_rw [e]
  rw [sum_const,nsmul_eq_mul,average,mul_div_assoc]

theorem cycle_law (M : ℕ) [NeZero M] (tp : 0 < t) (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ {U A B : Finset ℕ} {D : Family} {k : ℕ}
      (v : Finset ℕ → ZMod M) (P : ZMod M → Prop),
      A ⊆ U → B ⊆ U → U.card ≤ t*A.card → U.card ≤ t*B.card →
      K ≤ k → k+K ≤ U.card → D ⊆ powersetCard k U → sends D D A B →
      (∀ s ∈ D, ∀ a ∈ A, a ∈ s → ∀ b ∈ B, b ∉ s → v (change s a b) = v s - 1) →
      |((D.filter (fun s => P (v s))).card:ℝ) - D.card * average P| ≤
        η * (powersetCard k U).card := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨K,kp,h⟩ := threshold tp (show 0 < η / (M:ℝ) by positivity)
  refine ⟨K,kp,?_⟩
  intro U A B D k v P a b am bm lo hi sub flow move
  let w := fun z => ((select D v P z).card:ℝ)
  have e (z : ZMod M) : w (z+1) ≤ w z + η / (M:ℝ) * (powersetCard k U).card := by
    apply h a b am bm lo hi ((filter_subset ..).trans sub) ((filter_subset ..).trans sub)
    intro s hs c hc cs d hd ds
    obtain ⟨mem,p⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨flow _ mem _ hc cs _ hd ds,?_⟩
    rw [move _ mem _ hc cs _ hd ds,sub_sub,add_comm (1:ZMod M)]
    exact p
  have approx := orbit w (walk w (by positivity) e)
  unfold w at approx
  rw [rotate,← mul_assoc,mul_div_cancel₀ _ mp.ne'] at approx
  simpa only [select,sub_zero] using approx

#print axioms cycle_law
end
end SwapCounts
