import FibreFree

/-! Direct finite-interval transfer. It avoids any joint-distribution or determinant estimate. Use the same T for the largest individual prime and for the product threshold. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma cheap_low (ok : Rankin.cheap Rankin.powers L T n) :
    low L T (pool T) n := by
  obtain ⟨s,pr,lt,all⟩ := ok
  refine ⟨s,?_,lt,all⟩
  intro p hp
  have le : p ≤ P s := Nat.le_of_dvd (prod_pos (fun q hq => (pr q hq).1.pos))
    (dvd_prod_of_mem (fun x => x) hp)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr p hp⟩

theorem finite (hc : c.Coprime 36) (ep : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L T X : ℕ, 0 < T → T^2 ≤ X →
      (Law.Far.exceptions (L+6) X:ℝ) ≤
      432*X*mass c L T + (X*((L+6:ℝ)/T) + Rankin.price X T T ε*K) := by
  obtain ⟨K,kp,g⟩ := Rankin.general ep
  refine ⟨K,kp,?_⟩
  intro L T X tp lt
  let A := (Ioc (2^(L+6)) X).filter Law.Far.failure
  let U := A.filter (Rankin.cheap Rankin.powers (L+6) T)
  let V := A.filter (fun n => ¬Rankin.cheap Rankin.powers (L+6) T n)
  have top (n) (h : n ∈ A) : n ≤ X := (mem_Ioc.mp (mem_filter.mp h).1).2
  have first : (U.card:ℝ) ≤ 432*X*mass c L T := by
    apply original_aux hc (pool_good T) _
      (fun n hn => top n (mem_filter.mp hn).1) (fun n hn => cheap_low (mem_filter.mp hn).2)
    intro s hs _
    rw [mod_eq]
    exact (Nat.pow_le_pow_left (mem hs).2.2.le 2).trans lt
  have sub : V ⊆ A := filter_subset ..
  have fail (n) (hn : n ∈ V) : Rankin.failsAt Rankin.powers (L+6) n := by
    obtain ⟨r,odd,loss⟩ := mem_filter.mp (sub hn)
    exact Rankin.odd_tests odd (fun i _ => loss i) (mem_Ioc.mp r).1
  have rem := g tp tp (fun n h => top n (sub h)) fail (fun n hn => (mem_filter.mp hn).2)
  rw [Nat.cast_add,Nat.cast_ofNat] at rem
  have e : A.card = U.card+V.card := (card_filter_add_card_filter_not ..).symm
  change (A.card:ℝ) ≤ _
  rw [e,Nat.cast_add]
  exact add_le_add first rem

lemma price_bound (tp : 0 < T) (lt : T^3 ≤ 2^L) (ep : 0 < ε) :
    Rankin.price (2^(L+7)) T T ε ≤ (2*2^(L+7:ℕ)/T)*size L ε := by
  have le : T*T ≤ 2^L := (by
    rw [← sq]
    exact (Nat.pow_le_pow_right tp (by decide : 2 ≤ 3)).trans lt)
  have u : T*T*T ≤ 2^(L+7) := by
    rw [← sq,← pow_succ]
    exact ((Nat.pow_le_pow_right tp (by decide : 2+1 ≤ 3)).trans lt).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have e : (T:ℝ)*T ≤ (2:ℝ)^(L+7)/T :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast u)
  unfold Rankin.price size
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine mul_le_mul ?_ (rpow_le_rpow (by positivity) (by exact_mod_cast le) ep.le)
    (by positivity) (by positivity)
  rw [mul_div_assoc]
  linarith

end
end ShiftGap.Price.Fibre
