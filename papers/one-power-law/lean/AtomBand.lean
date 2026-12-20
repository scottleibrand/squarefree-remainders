import AtomInfluence

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! For large variance, little mass can lie in a sufficiently
narrow interval around any specified positive success fraction. -/

theorem concentration (sel : J ⊆ primes B)
    (sub : ∀ p ∈ J, A p ⊆ range (p^2)) (cv : ∀ p ∈ J, controls B p A f)
    (small : ∀ p ∈ J, 6*ε*size (A p) ≤ z) (ep : 0 < ε) (zp : 0 < z) :
    z * energy A J * (∑ n ∈ range (modulus B), band z ε (f n)) ≤
      (2+z) * ((modulus B:ℝ)*√(energy A J)) := by
  have h := sum_le_sum (s:=J) (fun p hp => influence (sel hp) (cv p hp)
    (small p hp) ep)
  rw [sum_comm,sum_comm (s:=J)] at h
  have eq (n : ℕ) : ∑ p ∈ J, z/2 * band z ε (f n) *
      (variance A p + prob A p * noise A p n) =
      z/2 * energy A J * band z ε (f n) +
      z/2 * (band z ε (f n) * fluct A J (prob A) n) := by
    rw [← mul_sum,sum_add_distrib]
    unfold energy fluct
    ring
  have eq' (n : ℕ) : ∑ p ∈ J, above z ε (f n)*noise A p n =
      above z ε (f n)*fluct A J (fun _ => 1) n := by
    simp [fluct,mul_sum]
  simp_rw [eq,eq',sum_add_distrib,← mul_sum] at h
  have wd (p) (hp : p ∈ J) : |prob A p| ≤ 1 := by
    have b := prob_bounds (sub p hp) (prime_mem.mp (sel hp)).1.1.pos
    rw [abs_of_nonneg b.1]
    exact b.2
  have l := (abs_le.mp (covariance sel sub (prob A) wd (fun n => band z ε (f n))
    (fun _ => band_abs ..))).1
  have u := (abs_le.mp (covariance sel sub (fun _ => 1) (by simp)
    (fun n => above z ε (f n)) (fun _ => above_abs ..))).2
  linarith only [h,u,mul_le_mul_of_nonneg_left l zp.le]

def hurdle (z τ : ℝ) := ((2+z)/(z*τ))^2

lemma small_mass (sel : J ⊆ primes B)
    (sub : ∀ p ∈ J, A p ⊆ range (p^2)) (cv : ∀ p ∈ J, controls B p A f)
    (small : ∀ p ∈ J, 6*ε*size (A p) ≤ z) (ep : 0 < ε) (zp : 0 < z)
    (tp : 0 < τ) (big : hurdle z τ ≤ energy A J) :
    (∑ n ∈ range (modulus B), band z ε (f n)) ≤ τ*(modulus B:ℝ) := by
  have pos : 0 < energy A J := lt_of_lt_of_le (by unfold hurdle;positivity) big
  have b := Real.le_sqrt_of_sq_le big
  have le := (div_le_iff₀ (by positivity : 0 < z*τ)).mp b
  have up := concentration sel sub cv small ep zp
  apply le_of_mul_le_mul_left _ (mul_pos zp pos)
  refine up.trans ?_
  refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (modulus B:ℝ)*√(energy A J))).trans_eq ?_
  linarith only [congrArg (fun a => z*τ*modulus B*a) (Real.sq_sqrt pos.le)]

lemma small_radius (J : Finset ℕ) (A : ℕ → Finset ℕ) (zp : 0 < z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ J, 6*ε*size (A p) ≤ z := by
  let L := J.sup (fun p => (A p).card)
  refine ⟨z/(6*(L+1)),by positivity,?_⟩
  intro p hp
  have le : size (A p) ≤ (L:ℝ) := by
    unfold size
    exact_mod_cast (show (A p).card ≤ L from le_sup (f:=fun i => (A i).card) hp)
  field_simp
  linarith

end
end LocalLaw
