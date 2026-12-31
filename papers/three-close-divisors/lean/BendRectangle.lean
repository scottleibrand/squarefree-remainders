import BendPath
namespace TripleBend
open Set MeasureTheory Real Finset TripleCount
noncomputable section

/-- Products of two nonnegative factors varying in opposite directions.
Freezing each at the cheaper endpoint loses only a boundary term. -/
def potential (P Q : ℝ → ℝ) (a b t : ℝ) := P a * Q t - Q b * P t

variable {P Q f : ℝ → ℝ} {a b x y t : ℝ}

lemma potentialMono (p : Antitone P) (q : Monotone Q)
    (pa : 0 ≤ P a) (qb : 0 ≤ Q b) : Monotone (potential P Q a b) := by
  intro u v h
  exact sub_le_sub (mul_le_mul_of_nonneg_left (q h) pa)
    (mul_le_mul_of_nonneg_left (p h) qb)

lemma productGap (pp : ∀ t, 0 ≤ P t) (qp : ∀ t, 0 ≤ Q t)
    (p : Antitone P) (q : Monotone Q)
    (l : a ≤ x) (r : y ≤ b) (c : t ∈ Icc x y) :
    P t * Q t ≤ P y * Q x + (potential P Q a b y - potential P Q a b x) := by
  have xy := c.1.trans c.2
  have j := mul_le_mul (p c.1) (q c.2) (qp _) (pp _)
  have i := mul_le_mul_of_nonneg_right (p l) (sub_nonneg.mpr (q xy))
  have g := mul_le_mul_of_nonneg_right (q (xy.trans r)) (sub_nonneg.mpr (p xy))
  unfold potential
  linarith only [j,i,g]

theorem productSum {K : ℕ} (hk : 0 < K) (cf : Continuous f)
    (pp : ∀ t, 0 ≤ P t) (qp : ∀ t, 0 ≤ Q t)
    (p : Antitone P) (q : Monotone Q) (prod : ∀ t, f t = P t * Q t)
    (m n : ℕ) (l : a ≤ node K m) (r : node K (m+n) ≤ b) :
    K * (∫ t in node K m..node K (m+n), f t) ≤
      (∑ j ∈ range n, P (node K (m+j+1))*Q (node K (m+j))) +
      (potential P Q a b b - potential P Q a b a) := by
  let W := potential P Q a b
  have row (j : ℕ) (hj : j ∈ range n) :
      K * (∫ t in node K (m+j)..node K (m+(j+1)), f t) ≤
        P (node K (m+j+1))*Q (node K (m+j)) +
        (W (node K (m+(j+1))) - W (node K (m+j))) := by
    have u := mem_range.mp hj
    rw [←Nat.add_assoc]
    have h := intervalIntegral.integral_mono_on (μ:=volume) (nodeMono K (Nat.le_succ (m+j)))
      (cf.intervalIntegrable _ _) (intervalIntegrable_const
        (c:=P (node K (m+j+1))*Q (node K (m+j)) +
          (W (node K (m+j+1))-W (node K (m+j)))))
      (fun t ht => (prod t).trans_le (productGap pp qp p q
        (l.trans (nodeMono K (by omega))) ((nodeMono K (by omega)).trans r) ht))
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul,←mul_assoc,nodeLen hk,one_mul]
  have d := sum_le_sum row
  let g := fun i => node K (m+i)
  rw [←mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a:=g) (fun _ _ => cf.intervalIntegrable _ _),sum_add_distrib,
    sum_range_sub (fun i => W (g i))] at d
  exact d.trans (add_le_add le_rfl (sub_le_sub
    (potentialMono p q (pp _) (qp _) r) (potentialMono p q (pp _) (qp _) l)))

end
end TripleBend
#print axioms TripleBend.productSum
