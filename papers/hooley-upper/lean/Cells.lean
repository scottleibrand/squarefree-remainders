import Square
open Real MeasureTheory Set
noncomputable section
namespace PeakUpper

def q (x : ℝ) := 1+x^2
def num (u v z : ℝ) :=
  (q (2*u+2*v)*q (2*u))^24 * (q (3*u+2*v)*q (u+2*v)*q (3*u+v)*q z)^7
def den (u v : ℝ) :=
  (q (u+v)*q u)^168 * (q (2*u+v)*q v)^49 * q (4*u+2*v)*q (2*v)

lemma identity (u v : ℝ) :
    324 * (-penalty (harmonics (u+v) u) 1) = log (num u v (v-u)) - log (den u v) := by
  unfold num den
  unfold q
  simp (disch := positivity) only [log_mul,log_pow]
  simp only [penalty,harmonics,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,div_one]
  ring_nf

lemma qm {x y : ℝ} (h : |x| ≤ y) : q x ≤ q y := by
  unfold q
  have e := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at e
  exact add_le_add_right e 1

lemma cell {a b c d u v H : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc c d) (hp : 0 < H)
    (check : 1 ≤ H ∨ num b d (max (b-c) (d-a)) ≤ H^324*den a c) :
    price (u,v) ≤ H := by
  rcases check with h|h
  · exact (min_le_left _ _).trans h
  obtain ⟨la,ub⟩ := hu
  obtain ⟨lc,ud⟩ := hv
  have hn : num u v (v-u) ≤ num b d (max (b-c) (d-a)) := by
    have hz : q (v-u) ≤ q (max (b-c) (d-a)) := qm (abs_le.mpr
      ⟨by linarith [le_max_left (b-c) (d-a)],by linarith [le_max_right (b-c) (d-a)]⟩)
    unfold num
    unfold q at hz ⊢
    gcongr <;> linarith
  have hd : den a c ≤ den u v := by
    unfold den q
    gcongr
  have z := hn.trans (h.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  have l := log_le_log (by unfold num q; positivity) z
  rw [log_mul (by positivity) (by unfold den q; positivity),log_pow] at l
  refine le_trans (min_le_right _ _) ?_
  change exp (-penalty (harmonics (u+v) u) 1) ≤ H
  apply (le_log_iff_exp_le hp).mp
  push_cast at l
  linarith only [identity u v,l]

#print axioms cell
end PeakUpper
