import FibreTail

/-! A common pattern and several extra active primes imply a product of small probabilities. The integer count handles every possible choice of exponents. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def factor (L p : ℕ) := (L:ℝ)/(p:ℝ)^2

theorem extra (L : ℕ) (hs : Envelope.Good s) (hu : Envelope.Good u)
    (fresh : ∀ q ∈ u, q ∉ s) (lim : modulus s * modulus u ≤ X)
    (hx : ∀ n ∈ A, n ≤ X) (pat : Pattern s A)
    (act : ∀ n ∈ A, ∀ q ∈ u, participates L n q) :
    (A.card:ℝ) ≤ 2*X/(modulus s:ℝ) * ∏ q ∈ u, factor L q := by
  induction u using Finset.induction_on generalizing s A with
  | empty =>
    rw [prod_empty,mul_one]
    exact classSize hs hx pat (by simpa [modulus] using lim)
  | @insert p u hp ih =>
    have nv := fresh p (mem_insert_self ..)
    have ap := hu p (mem_insert_self ..)
    have good : Envelope.Good (insert p s) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact ap
      exact hs q h
    have fr (q : ℕ) (hq : q ∈ u) : q ∉ insert p s := by
      intro eq
      rcases mem_insert.mp eq with rfl|e
      · exact hp hq
      exact fresh q (mem_insert_of_mem hq) e
    have f : modulus (insert p s) = p^2*modulus s := prod_insert nv
    have g : modulus (insert p u) = p^2*modulus u := prod_insert hp
    have h : modulus (insert p s)*modulus u ≤ X := by
      rw [f,show p^2*modulus s*modulus u = modulus s*(p^2*modulus u) by ring,← g]
      exact lim
    have eq : 2*X/(modulus s:ℝ)*(∏ q ∈ insert p u, factor L q) =
        ∑ _ ∈ range L, 2*(X:ℝ)/(modulus (insert p s):ℝ)*(∏ q ∈ u, factor L q) := by
      rw [prod_insert hp,sum_const,card_range,nsmul_eq_mul,f,Nat.cast_mul,Nat.cast_pow,factor]
      ring
    rw [eq]
    apply union (range L) (fun j n => Hit p n j) _ (by
      intro n hn
      obtain ⟨j,hj,hit⟩ := act n hn p (mem_insert_self ..)
      exact ⟨j,mem_range.mpr hj,hit⟩)
    intro j _ B sub ok
    refine ih good (fun q hq => hu q (mem_insert_of_mem hq)) fr h
      (fun n hn => hx n (sub hn)) ?_ (fun n hn q hq => act n (sub hn) q (mem_insert_of_mem hq))
    intro n hn m hm q hq
    rcases mem_insert.mp hq with rfl | old
    · exact Nat.ModEq.trans (Nat.ModEq.symm (ok n hn)) (ok m hm)
    exact pat n (sub hn) m (sub hm) q old

def fare (δ : ℝ) (L p : ℕ) := (L:ℝ)/(p:ℝ)^(1+δ)

lemma fare_pos (δ : ℝ) (L q : ℕ) : 0 ≤ fare δ L q := by unfold fare;positivity

lemma tilt (hu : Envelope.Good u) (δ : ℝ) (L : ℕ) :
    (P u:ℝ) * (∏ q ∈ u, factor L q) = (P u:ℝ)^δ * ∏ q ∈ u, fare δ L q := by
  rw [P,Nat.cast_prod,← Real.finsetProd_rpow _ (fun q : ℕ => (q:ℝ)) (by intros;positivity),
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast (hu q hq).1.pos
  have r := Real.rpow_pos_of_pos qp δ
  rw [factor,fare,rpow_add qp,rpow_one]
  field_simp

lemma cap (hs : s ∈ menu T) (ht : t ∈ menu T) (small : T^3 ≤ X) :
    modulus s * modulus (t \ s) ≤ X * P (t \ s) ∧ P (t \ s) ≤ X := by
  have e : P (t \ s) ≤ T := (prod_le_prod_of_subset_of_one_le sdiff_subset
    (fun q hq _ => ((mem ht).1.1 q hq).1.pos) : P (t \ s) ≤ P t).trans (mem ht).2.2.le
  refine ⟨?_,e.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) T).trans small)⟩
  rw [mod_eq,mod_eq,sq (P (t \ s)),← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.pow_le_pow_left (mem hs).2.2.le 2)
    e).trans (by rwa [← pow_succ]))

/-- Enlarge the interval by D, the product of the extra primes. This pays for
the last incomplete CRT period and loses only one of the two powers of D. -/
lemma inflated (hs : s ∈ menu T) (ht : t ∈ menu T) (small : T^3 ≤ X)
    (ep : 0 < δ) (hx : ∀ n ∈ A, n ≤ X) (pat : Pattern s A)
    (act : ∀ n ∈ A, ∀ q ∈ t \ s, participates L n q) :
    (A.card:ℝ) ≤ 2*X/(modulus s:ℝ) * (X:ℝ)^δ * ∏ q ∈ t \ s, fare δ L q := by
  have hu : Envelope.Good (t \ s) := fun q hq => (mem ht).1.1 q (mem_sdiff.mp hq).1
  have pos : 0 < P (t \ s) := prod_pos fun q hq => (hu q hq).1.pos
  obtain ⟨d,le⟩ := cap hs ht small
  apply (extra L (mem hs).1.1 hu (fun _ h => (mem_sdiff.mp h).2) d
    (fun n hn => (hx n hn).trans (Nat.le_mul_of_pos_right _ pos)) pat act).trans
  rw [Nat.cast_mul,← mul_assoc,mul_div_right_comm, mul_assoc,tilt hu, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by exact_mod_cast le) ep.le)
      (by positivity)) (prod_nonneg fun _ _ => fare_pos ..)

end
end ShiftGap.Price.Fibre
