import TripleShapeSlope
namespace TripleCount.Shape
open Real TripleEntropy
noncomputable section
variable {v : ℝ} {K i : ℕ}

lemma nodeMono (K : ℕ) : Monotone (node K) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
lemma next (K i : ℕ) : node K (i+1) = node K i + 1/K := by
  unfold node;push_cast;rw [add_div]
lemma width (pk : 0 < K) (i : ℕ) : (K:ℝ)*(node K (i+1)-node K i) = 1 := by
  rw [next,add_sub_cancel_left,mul_one_div,div_self (by positivity)]

theorem step (pk : 0 < K) (i : ℕ) :
    reference K i - reference K (i+1) ≤ slope (node K i)/K := by
  have l := nodeMono K (Nat.le_succ i)
  let u := (1:ℝ)/K
  have m : Continuous (fun x => flatBend (x+u)) := bendCont.comp (show Continuous (fun t => t+u) by fun_prop)
  have c := bendCont.sub m
  have q := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    l (c.intervalIntegrable _ _) (g:=fun _ => slope (node K i)/K)
    intervalIntegrable_const (by
      intro x hx
      change flatBend x - flatBend (x+u) ≤ _
      have p : 0 ≤ u := by unfold u;positivity
      have a := fall (le_add_of_nonneg_right p : x ≤ x+u)
      rw [add_sub_cancel_left] at a
      exact a.trans (by rw [←mul_one_div (slope (node K i))];exact
        mul_le_mul_of_nonneg_right (slopeAnti hx.1) p))
  change (∫ x in node K i..node K (i+1), flatBend x - flatBend (x+u)) ≤ _ at q
  rw [intervalIntegral.integral_sub (bendCont.intervalIntegrable _ _) (m.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_const,smul_eq_mul,
    show node K (i+1)+u = node K (i+1+1) from (next K (i+1)).symm,
    show node K i+u = node K (i+1) from (next K i).symm] at q
  have t := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg K)
  rw [mul_sub,←mul_assoc,width pk,one_mul] at t
  exact t

def extra (v : ℝ) (K i : ℕ) := if i+1 = bendIndex v K then (2:ℝ) else 1

theorem stepBase (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (pk : 0 < K) (hi : i < bendIndex v K) :
    baseline v K i - baseline v K (i+1) ≤ extra v K i * (slope (node K i)/K) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  rcases (show i+1 ≤ bendIndex v K from hi).eq_or_lt with e|e
  · have z := fall ((nodeMono K hi.le).trans (lastNode vp K pk))
    rw [show flatBend (TripleEntropy.join v) = 1/v by
      rw [flatBend,max_eq_right j.le,TripleEntropy.top vp]] at z
    have k : (0:ℝ) < K := by positivity
    have b : TripleEntropy.join v - node K i ≤ 2/K := by
      rw [node,sub_le_iff_le_add,←add_div,le_div_iff₀ k]
      have a : (K:ℝ)*TripleEntropy.join v < (bendIndex v K:ℝ)+1 := by
        rw [hingeJoin,mul_one_div];exact Nat.lt_floor_add_one _
      rw [←e,Nat.cast_succ] at a
      linarith
    simp only [baseline,hi,↓reduceIte,baseBefore hv eq pk hi,extra,e,lt_self_iff_false]
    rw [show 2*(slope (node K i)/K) = slope (node K i)*(2/K) by ring]
    linarith only [z,(meanEdges pk i).2,mul_le_mul_of_nonneg_left b (slopePos (node K i)).le]
  · simp only [baseline,hi,e,↓reduceIte,baseBefore hv eq pk hi,baseBefore hv eq pk e,
      extra,e.ne,one_mul]
    exact step pk i
end
end TripleCount.Shape
#print axioms TripleCount.Shape.step
#print axioms TripleCount.Shape.stepBase
