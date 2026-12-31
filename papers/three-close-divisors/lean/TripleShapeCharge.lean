import TripleShapeStep
namespace TripleCount.Shape
open Real Filter TripleEntropy Occupation AiryODE
noncomputable section
variable {v H : ℝ} {K i : ℕ}

/-- The last cell is charged at twice the interior comparison.
Keep the extension monotone after the last cell. -/
def last (v : ℝ) (K i : ℕ) : ℝ := if i+1 < bendIndex v K then 1 else 2
def mult (H : ℝ) (K : ℕ) := (1+1/H)^3 * (H^3/K)
def coef (v H : ℝ) (K i : ℕ) :=
  mult H K * last v K i / (baseline v K i * baseline v K (i+1))
def offer (v H : ℝ) (K i : ℕ) := slope (node K i) * coef v H K i

lemma baseBox (hv : v ∈ Set.Ioo (1/log 3) 1) (hk : 0 < K) (i : ℕ) :
    baseline v K i ∈ Set.Icc (1:ℝ) 2 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have q : 1 ≤ 1/v := (le_div_iff₀ vp).mpr (by linarith [hv.2])
  have h := Tent.baseBand hv hk i
  exact ⟨q.trans h.1,h.2.trans (by linarith [log_three_lt_d9])⟩

theorem dominates (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hk : 0 < K) (ph : 0 < H) (hi : i < bendIndex v K) :
    (1+1/H)^3 * fee (baseline v K) i ≤ Bend.scaled (offer v H K) H i := by
  have pk : (0:ℝ) < K := by positivity
  have a : 0 < baseline v K i := lt_of_lt_of_le zero_lt_one (baseBox hv hk i).1
  have b : 0 < baseline v K (i+1) := lt_of_lt_of_le zero_lt_one (baseBox hv hk (i+1)).1
  have e : extra v K i = last v K i := by
    unfold extra last
    split_ifs <;> first | rfl | omega
  have t := stepBase hv eq hk hi
  rw [e] at t
  rw [fee,Tent.deltaInv a b]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right t (mul_pos a b).le) (by positivity)) ?_
  unfold Bend.scaled offer coef mult
  exact le_of_eq (by field_simp)

lemma lastBounds (v : ℝ) (K i : ℕ) : last v K i ∈ Set.Icc (1:ℝ) 2 := by
  unfold last;split <;> constructor <;> norm_num

lemma coefMono (hv : v ∈ Set.Ioo (1/log 3) 1) (hk : 0 < K) (ph : 0 < H) :
    Monotone (coef v H K) := by
  intro i j h
  have ord : last v K i ≤ last v K j := by
    unfold last;split_ifs <;> norm_num;omega
  have p : 0 < mult H K := by unfold mult;positivity
  have a (k) : 0 < baseline v K k := zero_lt_one.trans_le (baseBox hv hk k).1
  unfold coef
  refine div_le_div₀ (mul_nonneg p.le (zero_le_one.trans (lastBounds v K j).1))
    (mul_le_mul_of_nonneg_left ord p.le) (mul_pos (a j) (a (j+1))) ?_
  exact mul_le_mul (baseMono hk v h) (baseMono hk v (by omega)) (a _).le (a _).le
end
end TripleCount.Shape
#print axioms TripleCount.Shape.dominates
#print axioms TripleCount.Shape.coefMono
