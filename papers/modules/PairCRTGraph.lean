import PairCRTProduct
import PairSieveStatement
import PairLocalStatement

/-! The congruence part of the weight is a graph on the unit group.
Its transform has norm at most the modulus, even at powers of primes
dividing the shift. At a good prime, apply the local phase estimate. -/
namespace PairCRT
open Finset PairSieve
open scoped Classical
noncomputable section

theorem primitive {m : ℕ} {ψ : AddChar (ZMod m) ℂ} (inj : Function.Injective ψ) :
    ψ.IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  exact inj (ha.trans ψ.map_zero_eq_one.symm)

theorem mod_ne {m : ℕ} {t : ℤ} (nd : ¬m ∣ t.natAbs) : (t:ZMod m) ≠ 0 :=
  fun eq => nd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp eq))

def graph (m : ℕ) (t : ℤ) : Kernel m :=
  fun v j => if IsUnit v ∧ j*v^2+t=0 then 1 else 0

theorem graph_nat (m : ℕ) (t : ℤ) (v j : ℕ) :
    graph m t v j = if weight m t v j then 1 else 0 := by
  have eq : (IsUnit (v:ZMod m) ∧ (j:ZMod m)*v^2+t=0) ↔ weight m t v j := by
    rw [weight, ZMod.isUnit_iff_coprime, Int.natAbs_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  simp only [graph, eq]

private theorem weight_product {m n : ℕ} (co : m.Coprime n) (t v j : ℤ) :
    weight (m*n) t v j ↔ weight m t v j ∧ weight n t v j := by
  simp only [weight, Nat.coprime_mul_iff_right, Int.natCast_dvd]
  exact ⟨fun h => ⟨⟨h.1.1, dvd_trans (dvd_mul_right _ _) h.2⟩,
    ⟨h.1.2, dvd_trans (dvd_mul_left _ _) h.2⟩⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, co.mul_dvd_of_dvd_of_dvd h.1.2 h.2.2⟩⟩

theorem graph_product {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n) (t : ℤ) :
    graph (m*n) t = blend (graph m t) (graph n t) := by
  funext v j
  rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val j]
  rw [blend_cast, graph_nat, graph_nat, graph_nat]
  simp only [weight_product co]
  split_ifs <;> simp_all

theorem graph_trivial {m : ℕ} [NeZero m] (t : ℤ) (ψ : AddChar (ZMod m) ℂ) (c d : ℕ) :
    ‖transform (graph m t) ψ c d‖ ≤ m := by
  unfold transform
  refine (norm_sum_le _ _).trans ?_
  have total : (∑ _ : ZMod m, (1:ℝ)) = m := by simp [ZMod.card]
  rw [← total]
  apply sum_le_sum
  intro v _
  by_cases h : ∃ j, IsUnit v ∧ j*v^2+t=0
  · obtain ⟨j, hv, jv⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [graph, hv, jv, AddChar.norm_apply]
    · intro i _ ne
      have miss : i*v^2+t ≠ 0 :=
        fun eq => ne ((hv.pow 2).mul_right_cancel (add_right_cancel (eq.trans jv.symm)))
      simp [graph, miss]
  · push Not at h
    by_cases hv : IsUnit v
    · simp [graph, h _ hv]
    · simp [graph, hv]

theorem graph_prime (law : PairLocal.unitBound) {p : ℕ} (pr : p.Prime) (big : 2 < p)
    [NeZero p] {t : ℤ} (nd : ¬p ∣ t.natAbs) (ψ : AddChar (ZMod p) ℂ)
    (inj : Function.Injective ψ) {c d : ℕ} (freq : ¬(p ∣ c ∧ p ∣ d)) :
    ‖transform (graph p t) ψ c d‖ ≤ 3*Real.sqrt p := by
  let : Fact p.Prime := ⟨pr⟩
  have off : (c:ZMod p) ≠ 0 ∨ (d:ZMod p) ≠ 0 := by
    simp only [ne_eq, ZMod.natCast_eq_zero_iff]
    exact not_and_or.mp freq
  have eq : transform (graph p t) ψ c d = PairLocal.unitSum ψ t c d := by
    simp [transform, graph, PairLocal.unitSum, isUnit_iff_ne_zero, ite_mul]
  rw [eq]
  exact law big ψ (primitive inj) _ _ _ (mod_ne nd) off

#print axioms PairCRT.graph_prime
end
end PairCRT
