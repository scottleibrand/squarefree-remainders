import TripleTentSum
namespace TripleCount
open Real TripleEntropy
noncomputable section
variable {v : ℝ} {K i : ℕ}

lemma bendAnti : Antitone flatBend := by
  intro x y h
  let a := max ((3:ℝ)/2) x
  let b := max ((3:ℝ)/2) y
  have al : 3/2 ≤ a := le_max_left _ _
  have ab : a ≤ b := max_le_max (by rfl) h
  have p : 0 < a-1 := by linarith
  have q : 0 < b-1 := by linarith
  apply log_le_log (div_pos (show 0 < b by linarith) q)
  rw [div_le_div_iff₀ q p]
  change b * (a-1) ≤ a * (b-1)
  linarith

lemma meanEdges (hk : 0 < K) (i : ℕ) :
    flatBend (node K (i+1)) ≤ reference K i ∧ reference K i ≤ flatBend (node K i) := by
  have p : (0:ℝ) < K := by positivity
  have l : node K i ≤ node K (i+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) p.le
  have a := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    l intervalIntegrable_const (bendCont.intervalIntegrable _ _) (fun x hx => bendAnti hx.2)
  have b := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    l (bendCont.intervalIntegrable _ _) intervalIntegrable_const (fun x hx => bendAnti hx.1)
  have e : (K:ℝ)*(node K (i+1)-node K i) = 1 := by unfold node;push_cast;field_simp;ring
  have x := mul_le_mul_of_nonneg_left a p.le
  have y := mul_le_mul_of_nonneg_left b p.le
  rw [intervalIntegral.integral_const,smul_eq_mul,←mul_assoc,e,one_mul] at x y
  exact ⟨x,y⟩

lemma meanAnti (hk : 0 < K) : Antitone (reference K) := by
  exact antitone_nat_of_succ_le (fun i => (meanEdges hk (i+1)).2.trans (meanEdges hk i).1)

def baseMean (v : ℝ) (K i : ℕ) := max (1/v) (reference K i)

lemma baseAnti (hk : 0 < K) (v : ℝ) : Antitone (baseMean v K) :=
  fun _ _ h => max_le_max le_rfl (meanAnti hk h)

lemma baseBefore (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hk : 0 < K) (h : i < bendIndex v K) : baseMean v K i = reference K i := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have e : node K (i+1) ≤ node K (bendIndex v K) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  exact max_eq_right ((belowBend hv eq (e.trans (lastNode vp K hk))).trans (meanEdges hk i).1)

/-- Clamp by *index*. The first mean across the last join need not itself
be below the limiting mean. -/
def baseline (v : ℝ) (K i : ℕ) :=
  if i < bendIndex v K then baseMean v K i else 1/v

lemma baseMono (hk : 0 < K) (v : ℝ) : Antitone (baseline v K) := by
  intro i j h
  unfold baseline
  split_ifs with a b b
  · exact baseAnti hk v h
  · omega
  · exact le_max_left _ _
  · exact le_rfl
end
end TripleCount
#print axioms TripleCount.meanEdges
#print axioms TripleCount.baseBefore
#print axioms TripleCount.baseMono
