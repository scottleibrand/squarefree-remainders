import AtomIntersections

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

variable {d u : ℕ → ℕ}

lemma point_survival (S : Finset ℕ) (d u : ℕ → ℕ) (x : ℕ) :
    flag (∀ i ∈ S, ¬ x ≡ u i [MOD d i]) =
      ∑ J ∈ S.powerset, (-1:ℝ)^J.card * ∏ i ∈ J, flag (x ≡ u i [MOD d i]) := by
  have e (i : ℕ) : flag (¬ x ≡ u i [MOD d i]) =
      1 + (-1)*flag (x ≡ u i [MOD d i]) := by
    by_cases hit : x ≡ u i [MOD d i] <;> simp [hit]
  trans ∏ i ∈ S, flag (¬ x ≡ u i [MOD d i])
  · by_cases ok : ∀ i ∈ S, ¬ x ≡ u i [MOD d i]
    · rw [yes ok]
      exact (prod_eq_one fun i hi => yes (ok i hi)).symm
    rw [no ok]
    push Not at ok
    obtain ⟨i,hi,eq⟩ := ok
    exact (prod_eq_zero hi (no (not_not.mpr eq))).symm
  simp_rw [e]
  rw [prod_one_add]
  simp only [prod_mul_distrib,prod_const]

theorem graph_answer : graphClaim := by
  intro S d u T pos dv
  rw [avoidCount,← show size ((range T).filter (fun x => ∀ i ∈ S, ¬x ≡ u i [MOD d i])) =
    (((range T).filter (fun x => ∀ i ∈ S, ¬x ≡ u i [MOD d i])).card:ℝ) from rfl,
    ← flag_sum,graphCount]
  simp_rw [point_survival]
  rw [sum_comm]
  apply sum_congr rfl
  intro J hj
  have sub := mem_powerset.mp hj
  have div : J.lcm d ∣ T := (Finset.lcm_dvd
    (fun _ hi => Finset.dvd_lcm (sub hi))).trans dv
  rw [← mul_sum,intersection_size (fun i hi => pos i (sub hi)) div]
  split <;> simp

theorem graph_invariant (pos : ∀ i ∈ S, 0 < d i) (dv : S.lcm d ∣ T)
    {r : ℕ → ℕ} (eq : ∀ i ∈ S, ∀ j ∈ S,
      (u i ≡ u j [MOD Nat.gcd (d i) (d j)]) ↔ (r i ≡ r j [MOD Nat.gcd (d i) (d j)])) :
    avoidCount S d u T = avoidCount S d r T := by
  apply Nat.cast_injective (R:=ℝ)
  rw [graph_answer S d u T pos dv,graph_answer S d r T pos dv,graphCount,graphCount]
  apply sum_congr rfl
  intro J hj
  have sub := mem_powerset.mp hj
  have same : compatible J d u ↔ compatible J d r :=
    ⟨fun h i a j b => (eq i (sub a) j (sub b)).mp (h i a j b),
     fun h i a j b => (eq i (sub a) j (sub b)).mpr (h i a j b)⟩
  rw [same]

end
end LocalLaw
