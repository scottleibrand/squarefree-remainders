import AtomCompatibility

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {d u : ℕ → ℕ}

lemma per_class (pp : 0 < p) (dv : p ∣ T) (x : ℕ) :
    ∑ i ∈ range T, flag (i ≡ x [MOD p]) = ((T / p:ℕ):ℝ) := by
  have one : ∑ i ∈ range p, flag (i ≡ x [MOD p]) = 1 := by
    rw [sum_eq_single_of_mem (x%p) (mem_range.mpr (Nat.mod_lt x pp)),yes (Nat.mod_modEq ..)]
    intro i hi ne
    exact no (fun h => ne ((Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans h))
  have rep (j i : ℕ) : flag (p*j+i ≡ x [MOD p]) = flag (i ≡ x [MOD p]) := by
    have a : p*j+i ≡ i [MOD p] := by rw [add_comm];exact Nat.add_mul_mod_self_left ..
    exact congrArg flag (propext ⟨fun h => a.symm.trans h,fun h => a.trans h⟩)
  obtain ⟨k,rfl⟩ := dv
  rw [cycles_sum (fun i => flag (i ≡ x [MOD p])) rep,one,mul_one,Nat.mul_div_cancel_left _ pp]

lemma flag_intersection (S : Finset ℕ) (d u : ℕ → ℕ) (x : ℕ) :
    (∏ i ∈ S, flag (x ≡ u i [MOD d i])) = flag (∀ i ∈ S, x ≡ u i [MOD d i]) := by
  by_cases yes' : ∀ i ∈ S, x ≡ u i [MOD d i]
  · rw [yes yes']
    exact prod_eq_one fun i hi => yes (yes' i hi)
  rw [no yes']
  push Not at yes'
  obtain ⟨i,hi,h⟩ := yes'
  exact prod_eq_zero hi (no h)

theorem intersection_size (pos : ∀ i ∈ S, 0 < d i) (dv : S.lcm d ∣ T) (u : ℕ → ℕ) :
    (∑ x ∈ range T, ∏ i ∈ S, flag (x ≡ u i [MOD d i])) =
      if compatible S d u then ((T / (S.lcm d) : ℕ):ℝ) else 0 := by
  simp_rw [flag_intersection]
  split
  next ok =>
    obtain ⟨a,ha⟩ := (compatible_iff pos).mp ok
    have lp : 0 < S.lcm d := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
      (fun i hi => (pos i hi).ne'))
    rw [← per_class lp dv a]
    apply sum_congr rfl
    intro x _
    congr 1
    exact propext ⟨fun h => common_modulus fun i hi => (h i hi).trans (ha i hi).symm,
      fun h i hi => (h.of_dvd (dvd_lcm hi)).trans (ha i hi)⟩
  next bad =>
    exact sum_eq_zero fun x _ => no fun h => bad ((compatible_iff pos).mpr ⟨x,h⟩)

end
end LocalLaw
