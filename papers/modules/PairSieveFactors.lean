import PairSieveStatement

/-! A decomposition for summing the cost of the good prime factors.
Repeated powers go into a square and a cube. The remaining excluded
primes are distinct and all divide 6 times the shift. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section

variable {p k n h : ℕ} {W : Finset ℕ} {t : ℤ}

theorem Good.pos (good : Good h W t) : 0 < core W :=
  prod_pos (fun p hp => (good p hp).1.pos)

theorem Good.dvd (good : Good h W t) (hp : 0 < h) : core W ∣ h := by
  have sub : W ⊆ h.primeFactors := fun p m =>
    Nat.mem_primeFactors.mpr ⟨(good p m).1,(good p m).2.2.1,hp.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ id sub).trans h.prod_primeFactors_dvd

private theorem Good.extend (good : Good k W t) (hp : p.Prime) (out : p ∉ W)
    (n : ℕ) : Good (p^n*k) W t := by
  intro ℓ m
  obtain ⟨lp,lt,d,nd,nt⟩ := good ℓ m
  have ne : ℓ ≠ p := fun e => out (e ▸ m)
  have co := (((Nat.coprime_primes lp hp).mpr ne).pow_left 2).pow_right n
  exact ⟨lp,lt,dvd_mul_of_dvd_right d _,fun b => nd (co.dvd_of_dvd_mul_left b),nt⟩

private def Decomposed (h : ℕ) (t : ℤ) :=
  ∃ (W : Finset ℕ) (f d e : ℕ), Good h W t ∧ f ∣ 6*t.natAbs ∧ h=core W*f*d^2*e^3

private theorem single (hp : p.Prime) (pk : ¬p ∣ k) (prev : Decomposed k t) :
    Decomposed (p*k) t := by
  obtain ⟨W,f,d,e,g,df,eq⟩ := prev
  have out : p ∉ W := fun m => pk (g p m).2.2.1
  have gs : Good (p*k) W t := by simpa using g.extend hp out 1
  by_cases yes : 3 < p ∧ ¬p ∣ t.natAbs
  · refine ⟨insert p W,f,d,e,?_,df,?_⟩
    · intro ℓ m
      rcases mem_insert.mp m with rfl|m
      · exact ⟨hp,yes.1,dvd_mul_right _ _, by rw [sq,Nat.mul_dvd_mul_iff_left hp.pos];exact pk,
          yes.2⟩
      · exact gs _ m
    · rw [show core (insert p W) = p*core W from prod_insert out,eq]
      ring
  have dv : p ∣ 6*t.natAbs := by
    by_cases big : 3 < p
    · exact dvd_mul_of_dvd_right (by by_contra no; exact yes ⟨big,no⟩) 6
    have : p=2 ∨ p=3 := by have := hp.two_le; omega
    exact dvd_mul_of_dvd_left (by rcases this with h|h <;> rw [h] <;> decide) _
  have co : p.Coprime f := hp.coprime_iff_not_dvd.mpr (by
    intro dpf
    apply pk
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dpf _) _) _)
  exact ⟨W,p*f,d,e,gs,co.mul_dvd_of_dvd_of_dvd dv df,by rw [eq];ring⟩

private theorem decompose {t : ℤ} (hp : 0 < h) : Decomposed h t := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases one : h=1
    · exact ⟨∅,1,1,1,by simp [Good],one_dvd _,by simp [one,core]⟩
    obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd one
    by_cases s : p^2 ∣ h
    · obtain ⟨k,rfl⟩ := s
      have kp := Nat.pos_of_mul_pos_left hp
      have big : 1 < p^2 := pr.one_lt.trans_le (Nat.le_self_pow (by decide) _)
      by_cases c : p ∣ k ∧ ¬p^2 ∣ k
      · obtain ⟨⟨j,rfl⟩,nd⟩ := c
        have jp := Nat.pos_of_mul_pos_left kp
        rw [← mul_assoc, ← pow_succ] at ih hp ⊢
        obtain ⟨W,f,d,e,g,df,eq⟩ := ih j ((Nat.lt_mul_iff_one_lt_left jp).mpr
          (pr.one_lt.trans_le (Nat.le_self_pow (by decide) _))) jp
        have out : p ∉ W := fun m => nd (by rw [sq]; exact Nat.mul_dvd_mul_left _ (g p m).2.2.1)
        exact ⟨W,f,d,p*e,g.extend pr out 3,df,by rw [eq];ring⟩
      obtain ⟨W,f,d,e,g,df,eq⟩ := ih k ((Nat.lt_mul_iff_one_lt_left kp).mpr big) kp
      have out : p ∉ W := fun m => c ⟨(g p m).2.2.1,(g p m).2.2.2.1⟩
      exact ⟨W,f,p*d,e,g.extend pr out 2,df,by rw [eq];ring⟩
    obtain ⟨k,rfl⟩ := dp
    have kp := Nat.pos_of_mul_pos_left hp
    rw [sq,Nat.mul_dvd_mul_iff_left pr.pos] at s
    exact single pr s (ih k ((Nat.lt_mul_iff_one_lt_left kp).mpr pr.one_lt) kp)

theorem factors (t : ℤ) (hp : 0 < h) :
    ∃ (W : Finset ℕ) (f d e : ℕ), Good h W t ∧ f ∣ 6*t.natAbs ∧ h=core W*f*d^2*e^3 :=
  decompose hp

end
end PairSieve
