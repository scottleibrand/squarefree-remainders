import ProbeEdges
import ProbeTransport

/-! Both edge families have the same complete-obstruction probability.
The proof reindexes one independent residue draw at a time. -/
namespace Probe
open Finset
noncomputable section
variable {P I : Finset ℕ} {a : ℕ → ℕ} {A p W k : ℕ}

lemma translated (pp : 0 < p) (I : Finset ℕ) (a : ℕ → ℕ) (A : ℕ) :
    matched I a (fun i => A + a i) p := by
  let σ (t : ℕ) := (A+t) % (p^2)
  have step (t : ℕ) : σ t ≡ A+t [MOD p^2] := Nat.mod_modEq _ _
  refine ⟨σ,fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
  · intro t ht u hu eq
    have e : A+t ≡ A+u [MOD p^2] := eq
    exact (Nat.ModEq.add_left_cancel' A e).eq_of_lt_of_lt (mem_range.mp ht) (mem_range.mp hu)
  intro t _ i _
  exact ⟨fun h => (h.add_left A).trans (step t).symm,
    fun h => Nat.ModEq.add_left_cancel' A (h.trans (step t))⟩

lemma reflected (pp : 0 < p) (legal : ∀ i ∈ I, a i ≤ A) :
    matched I a (fun i => A - a i) p := by
  let σ (t : ℕ) := (A+p^2-t) % (p^2)
  have step (t : ℕ) (ht : t ∈ range (p^2)) : σ t + t ≡ A [MOD p^2] := by
    have lt := mem_range.mp ht
    apply ((Nat.mod_modEq (A+p^2-t) (p^2)).add_right t).trans
    rw [Nat.sub_add_cancel (by omega)]
    simp [Nat.ModEq]
  refine ⟨σ,fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
  · intro t ht u hu eq
    have e := (step t ht).trans (step u hu).symm
    rw [eq] at e
    exact (Nat.ModEq.add_left_cancel' _ e).eq_of_lt_of_lt (mem_range.mp ht) (mem_range.mp hu)
  intro t ht i hi
  have e : A - a i + a i ≡ σ t + t [MOD p^2] := by
    rw [Nat.sub_add_cancel (legal i hi)]
    exact (step t ht).symm
  exact ⟨fun h => Nat.ModEq.add_right_cancel h e,fun h => Nat.ModEq.add_left_cancel h e⟩

theorem low_risk (pr : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (W k : ℕ) :
    risk P ((Ioc 0 W).image (lowShift W k)) = risk P (powers W) :=
  (risk_aligned (fun p hp => translated (pr p hp).1.pos (Ioc 0 W)
    (fun e => 2^e) (lowBase W k))).symm

theorem high_risk (pr : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (wide : W ≤ k+1) :
    risk P ((Ioc 0 W).image (highShift k)) = risk P (powers W) :=
  (risk_aligned (fun p hp => reflected (I:=Ioc 0 W) (a:=fun e => 2^e) (A:=highBase k)
    (pr p hp).1.pos (fun _ he => high_le wide he))).symm

#print axioms translated
#print axioms reflected
#print axioms low_risk
#print axioms high_risk

end
end Probe
