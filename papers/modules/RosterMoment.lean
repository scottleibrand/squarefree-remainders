import RosterStatement
import SlopeModelMoment
import Mathlib.Analysis.PSeries

/-! Charge each prime once, however many shifts land in its row.
The row is active on at most |S| of its p² draws. This makes all
positive moments of order less than one uniformly controllable. -/
namespace Roster
open Finset Real TowellStatement RosterStatement
open Slope (rate record active residues legal)
open scoped Classical
noncomputable section
variable {P S : Finset ℕ} {p : ℕ} {α M : ℝ}

lemma active_rows {f : ℕ → ℕ} (ok : legal P f) (S : Finset ℕ) :
    (record P S f).image Prod.fst = active P S f := by
  ext p
  rw [mem_image,active,mem_filter]
  constructor
  · rintro ⟨⟨q,s⟩,h,rfl⟩
    obtain ⟨r,m,hr⟩ := mem_biUnion.mp h
    simp only [row,observed,mem_filter,mem_product,mem_singleton] at hr
    obtain ⟨⟨rfl,hs⟩,eq⟩ := hr
    exact ⟨m,mem_image.mpr ⟨s,hs,Eq.trans eq (Nat.mod_eq_of_lt (ok _ m))⟩⟩
  rintro ⟨m,k⟩
  obtain ⟨s,hs,eq⟩ := mem_image.mp k
  refine ⟨(p,s),mem_biUnion.mpr ⟨p,m,?_⟩,rfl⟩
  simp only [row,observed,mem_filter,mem_product,mem_singleton]
  exact ⟨⟨trivial,hs⟩,Eq.trans eq (Nat.mod_eq_of_lt (ok _ m)).symm⟩

def charge (α : ℝ) (S : Finset ℕ) (p t : ℕ) :=
  if t ∈ residues S p then (p:ℝ)^α else 1

lemma charge_product (α : ℝ) (P S : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ P, charge α S p (f p)) = weight (active P S f) ^ α := by
  unfold charge
  rw [← prod_filter,finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (fun _ _ => Nat.cast_nonneg _) α]
  rfl

lemma charge_nn (α : ℝ) (S : Finset ℕ) (p : ℕ) : 0 ≤ rate (charge α S) p := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro t _
  unfold charge
  split <;> positivity

lemma charge_bound (α : ℝ) (S : Finset ℕ) (pp : 0 < p) :
    rate (charge α S) p ≤ exp ((p:ℝ)^(α-2) * S.card) := by
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp
  let A := (range (p^2)).filter fun t => t ∈ residues S p
  have count : A.card ≤ S.card :=
    (card_le_card (show A ⊆ residues S p from fun _ h => (mem_filter.mp h).2)).trans
      card_image_le
  apply le_trans _ (add_one_le_exp _)
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
  calc
    _ ≤ ∑ t ∈ range (p^2), (1 + if t ∈ residues S p then (p:ℝ)^α else 0) := by
      apply sum_le_sum
      intro t _
      unfold charge
      split <;> simp
    _ = (p:ℝ)^2 + A.card * (p:ℝ)^α := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_pow,
        ← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ (p:ℝ)^2 + S.card * (p:ℝ)^α :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity))
    _ = _ := by rw [rpow_sub pos,rpow_two]; field_simp; rw [add_comm]

/-- The pre-summation estimate holds for every positive power α. -/
theorem finite_moment (ap : 0 < α) (pr : ∀ p ∈ P, 0 < p) (S : Finset ℕ) (mp : 0 < M) :
    model P S (costly M) ≤ exp ((∑ p ∈ P, (p:ℝ)^(α-2)) * S.card) / M^α := by
  have point (f) (ok : legal P f) :
      costly M (record P S f) ≤ (M^α)⁻¹ * ∏ p ∈ P, charge α S p (f p) := by
    rw [charge_product,inv_mul_eq_div,costly,active_rows ok]
    split
    · rename_i gt
      exact (one_le_div (by positivity)).mpr (rpow_le_rpow mp.le gt.le ap.le)
    have w : 0 ≤ weight (active P S f) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  refine (Slope.average _ _ point).trans ?_
  rw [div_eq_inv_mul,sum_mul,exp_sum]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun p _ => charge_nn α S p) (fun p m => charge_bound α S (pr p m)))
    (by positivity)

theorem moment {α : ℝ} (ap : 0 < α) (al : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      ∀ S : Finset ℕ, ∀ M : ℝ, 0 < M →
        model P S (costly M) ≤ Real.exp (C*S.card)/M^α := by
  have su : Summable (fun p : ℕ => (p:ℝ)^(α-2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have nn (p : ℕ) : 0 ≤ (p:ℝ)^(α-2) := by positivity
  refine ⟨_,su.tsum_pos nn 1 (by norm_num),fun P pr S M mp => ?_⟩
  apply (finite_moment ap (fun p h => (pr p h).1.pos) S mp).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (su.sum_le_tsum P (fun p _ => nn p)) (Nat.cast_nonneg _)

#print axioms moment

end
end Roster
