import PrimeLawStatement
import DigitDPConclusion
import LayerLocal

namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement
open scoped Classical
noncomputable section
variable {p B M : ℕ}

lemma member : p ∈ roster B ↔ 2 < p ∧ p ≤ B ∧ p.Prime := by
  rw [roster,mem_filter,mem_Ioc,and_assoc]

lemma same (B : ℕ) : roster B = DigitLocal.primes B := by
  ext p
  rw [member,DigitLocal.prime_mem,DigitLocal.Allowed]
  tauto

lemma odd (B : ℕ) : Odd (period B) := by
  rw [period,same]
  exact Nat.coprime_two_left.mp (DigitLocal.modulus_odd B)

lemma divides (h : p ∈ roster B) : p^2 ∣ period B := dvd_prod_of_mem _ h

lemma prod_eq (B : ℕ) : retain B = DigitLocal.expected B := by
  rw [retain,same];rfl

lemma bound (B : ℕ) (E : Event) : 0 ≤ model B E ∧ model B E ≤ 1 :=
  DigitDP.range (test B E)

def probe (B : ℕ) (x : ZMod M) (p : ℕ) := p ∈ roster B ∧ p^2 ∣ x.val

lemma cast_probe (cv : ∀ p ∈ roster B, p^2 ∣ M) (y p : ℕ) :
    probe B (y:ZMod M) p ↔ p ∈ roster B ∧ p^2 ∣ y := by
  rw [probe,ZMod.val_natCast]
  by_cases q : p ∈ roster B
  · simp only [q,true_and,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (cv p q)]
  simp [q]

def tally (M : ℕ) [NeZero M] (B : ℕ) (E : Event) :=
  ∑ x : ZMod M, DigitLocal.flag (E (probe B x))

lemma as_tally (B : ℕ) (E : Event) :
    model B E = tally (period B) B E / period B := by
  rw [model,tally]
  simp only [DigitLocal.flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma next (g : 2 < B+1 ∧ (B+1).Prime) :
    roster (B+1) = insert (B+1) (roster B) := by
  ext p
  rw [member,mem_insert,member]
  constructor
  · rintro ⟨a,b,c⟩
    by_cases e : p=B+1
    · exact Or.inl e
    exact Or.inr ⟨a,by omega,c⟩
  rintro (rfl|⟨l,h,q⟩)
  · exact ⟨g.1,le_rfl,g.2⟩
  exact ⟨l,by omega,q⟩

lemma skipped (g : ¬ (2 < B+1 ∧ (B+1).Prime)) : roster (B+1) = roster B := by
  ext p
  rw [member,member]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,?_,c⟩
    by_contra! lt
    have e : p = B+1 := by omega
    exact g (e ▸ show 2 < p ∧ p.Prime from ⟨a,c⟩)
  exact fun ⟨l,h,q⟩ => ⟨l,by omega,q⟩

lemma avoids (B : ℕ) : B+1 ∉ roster B := by simp [member]

end
end PrimeLaw
