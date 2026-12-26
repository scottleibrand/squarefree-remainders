import PairCRTCore
import PairCRTAuxiliary

/-! The complete sum estimate uses only two prime-field estimates.
The CRT factors of h outside the selected prime set need no
coprimality against the shift. -/
namespace PairCRT
open PairSieve
open scoped Real

theorem result (aux : PairLocal.auxBound) (unit : PairLocal.unitBound) : estimate := by
  intro h p q _ t W hp good ap aq pq c d
  let : NeZero h := ⟨hp.ne'⟩
  let : Fact p.Prime := ⟨ap.1⟩
  let : Fact q.Prime := ⟨aq.1⟩
  have cop : h.Coprime p := (ap.1.coprime_iff_not_dvd.mpr ap.2.2.1).symm
  have coq : (h*p).Coprime q := Nat.coprime_mul_iff_left.mpr
    ⟨(aq.1.coprime_iff_not_dvd.mpr aq.2.2.1).symm, (Nat.coprime_primes ap.1 aq.1).mpr pq⟩
  obtain ⟨φ, fi, χ, ci, qeq⟩ := split_transform coq (blend (graph h t) (symbol p t))
    (symbol q t) ZMod.stdAddChar ZMod.injective_stdAddChar c.val d.val
  obtain ⟨ψ, pi, ξ, xi, peq⟩ := split_transform cop (graph h t) (symbol p t) φ fi c.val d.val
  obtain ⟨e, ew, ec, ed, graph_le⟩ := graph_estimate unit good ψ pi c.val d.val
  have p_le := symbol_estimate aux ap ξ xi c.val d.val
  have q_le := symbol_estimate aux aq χ ci c.val d.val
  refine ⟨e, ew, ec, ed, ?_⟩
  rw [blended, qeq, peq, norm_mul, norm_mul, div_mul_eq_mul_div]
  have pos := core_pos good
  apply (le_div_iff₀ (by positivity)).mpr
  have both := mul_le_mul p_le q_le (by positivity) (by positivity)
  convert mul_le_mul graph_le both (by positivity) (by positivity) using 1 <;> ring

#print axioms PairCRT.result
end PairCRT
