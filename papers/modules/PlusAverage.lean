import PlusInfluence

/-! Average over deeper subtractions and remove the common multiplicity.
Every bound is relative to the choices that really fit. -/
namespace PlusRow
open Finset BinaryLayer Spread Real Representation
open scoped Classical
noncomputable section
variable {B H n k m : ℕ} {δ η : ℝ}

lemma average (odd : Odd n) (eq : Nat.log 2 n = H) (le : k+(m+1) < H)
    (ep : 0 < η) (small : η ≤ 1/2) (ok : near B δ η H m)
    (cap : ((m+1:ℕ):ℝ)*((H:ℝ)-k) ≤ η*H) (few : ¬rare B δ η m n) :
    let F := viable H (k+(m+1)) n
    |incidence F (good H k n) - (8/π^2)*incidence F (viable H k n)| ≤
      5*η*incidence F (viable H k n) := by
  intro F
  let r := k+(m+1)
  let Z := r.choose (m+1)
  have up := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  rw [eq] at up
  have err := single odd up (by omega : 0 < H) ep small ok cap
  have mass : bill B δ H m n r ≤ η*size F := by
    by_contra! bad
    apply few
    rw [rare,eq]
    exact ⟨r,eq,le,bad⟩
  have pay : (∑ s ∈ F, flag (marked B δ H m n s)) ≤ η*size F := by
    rw [flag_sum]
    exact (size_mono (filter_subset_filter _ (filter_subset ..))).trans mass
  have w : incidence F (viable H k n) = size F * Z := all_incidence ..
  have c : (8/π^2)*(size F * Z) = ∑ _ ∈ F, (8/π^2)*(Z:ℝ) := by
    rw [sum_scale];ring
  rw [w,c,incidence,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum err).trans ?_)
  rw [← sum_mul,sum_add_distrib,sum_scale]
  change (size F*(4*η)+_) * Z ≤ _
  exact (mul_le_mul_of_nonneg_right (add_le_add_right pay _) (Nat.cast_nonneg (α:=ℝ) Z)).trans_eq
    (by ring)

lemma assemble {T V W I : ℝ} (ep : 0 < η)
    (lost : 0 ≤ T-W ∧ T-W ≤ V-I)
    (close : V-I ≤ η*V) (approx : |W-(8/π^2)*I| ≤ 5*η*I) :
    |T-(8/π^2)*V| ≤ 6*η*V := by
  have p := lost.1.trans lost.2
  obtain ⟨a,b⟩ := PowerCounts.constant_unit
  rw [abs_le] at approx ⊢
  constructor <;> linarith only [lost,close,approx,mul_nonneg ep.le p,
    mul_nonneg a p,mul_le_of_le_one_left p b]

theorem close (odd : Odd n) (eq : Nat.log 2 n = H) (le : k+(m+1) < H)
    (ep : 0 < η) (small : η ≤ 1/2) (ok : near B δ η H m)
    (cap : ((m+1:ℕ):ℝ)*((H:ℝ)-k) ≤ η*H)
    (room : 2*((m+1:ℕ):ℝ) ≤ η*((H:ℝ)-k-((m+1:ℕ):ℝ))) (few : ¬rare B δ η m n) :
    0 < (viable H k n).card ∧
    |size (good H k n)/size (viable H k n) - 8/π^2| ≤ 6*η := by
  have low : 2^H ≤ n := by rw [← eq];exact Nat.pow_log_le_self 2 odd.pos.ne'
  have a := average odd eq le ep small ok cap few
  have t := missing (j:=m+1) (k:=k) low le room
  have cost := lost (F:=viable H (k+(m+1)) n) (T:=good H k n) (filter_subset ..)
    (filter_subset ..)
  have c := assemble ep cost t a
  have cp : 0 < ((H-k).choose (m+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have pos : 0 < (viable H k n).card :=
    Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.choose_pos (by omega : k ≤ H))
      (by omega : 0 < H-k)).trans_le (floor_count (by omega) low))
  have p : 0 < size (viable H k n) := Nat.cast_pos.mpr pos
  refine ⟨pos,?_⟩
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm (size (viable H k n))]
  rw [← mul_assoc (8/π^2),← sub_mul,abs_mul,abs_of_pos cp,← mul_assoc (6*η)] at c
  exact le_of_mul_le_mul_right c cp

#print axioms close
end
end PlusRow
