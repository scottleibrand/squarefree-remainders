import AtomAbel

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma count_slack (hp : 0 < liminf proportion atTop) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ L : ℕ, ∑ p ∈ range L, countDiff c p ≤ C := by
  obtain ⟨c,cp,cl⟩ := exists_between hp
  have nn : ∀ n, 0 ≤ proportion n := by intro;unfold proportion;positivity
  obtain ⟨N,bd⟩ := eventually_atTop.1 ((eventually_lt_of_lt_liminf cl
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall nn))).and
        (Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)))
  have np : 0 ≤ c*N.primeCounting := by positivity
  refine ⟨c,_,cp,np,?_⟩
  rintro (_|n)
  · simpa using np
  rw [counts]
  by_cases ge : N ≤ n
  · obtain ⟨big,pos⟩ := bd n ge
    unfold proportion at big
    exact (sub_nonpos.mpr ((lt_div_iff₀ (by positivity : (0:ℝ) < n.primeCounting)).mp
      big).le).trans np
  refine (sub_le_self _ (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.monotone_primeCounting (by omega))) cp.le

lemma qualify_weight (p : ℕ) :
    (if qualifies p then (1:ℝ) else 0)/(p:ℝ) ≤ weight p := by
  split
  next h =>
    have ap : Allowed p := ⟨h.1,h.2.1⟩
    have pp : 0 < period p := (finOrder ap).orderOf_pos
    have ge : p ≤ period p := Nat.le_of_dvd pp
      ((dvd_mul_right p (Orders.ord p)).trans (Orders.ordinary ap h.2.2))
    rw [weight,ite_eq_left (show p.Prime ∧ 2 < p from ap)]
    have ps : (0:ℝ) < p := by exact_mod_cast ap.1.pos
    change (1:ℝ)/p ≤ (period p:ℝ)/(p:ℝ)^2
    rw [div_le_div_iff₀ ps (by positivity),one_mul,sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ge) ps.le
  rw [zero_div]
  exact weight_nn p

lemma unit_compare (c : ℝ) (p : ℕ) :
    c * Set.indicator {x : ℕ | x.Prime} (fun x => (1:ℝ)/x) p ≤
      countDiff c p / (p:ℝ) + weight p := by
  rw [countDiff,sub_div,mul_div_assoc]
  have e : Set.indicator {x : ℕ | x.Prime} (fun x => (1:ℝ)/x) p =
      (if p.Prime then (1:ℝ) else 0)/(p:ℝ) := by by_cases h : p.Prime <;> simp [h]
  rw [e]
  linarith [qualify_weight p]

end
end LocalLaw
