import FibreQuestion
import FibreNinety

/-! Convert the internal estimates to the standalone, ordinary counting functions. -/
namespace ExceptionQuestion
open Finset Real Filter PairBound ShiftGap.Price.Fibre
open scoped Classical
noncomputable section

lemma bad_iff (n : ℕ) : exceptional n ↔ Law.Far.failure n := by
  simp [exceptional,Law.Far.failure,ShiftGap.UniversalFailure]

lemma bridge {P : ℕ → Prop} {f : ℕ → ℝ} (pos : ∀ n, P n → Odd n)
    (eq : ∀ X, f X = ((Icc 1 X).filter P).card) (β : ℝ) :
    bound f β ↔ globalCount P β := by
  constructor
  · rintro ⟨C,cp,h⟩
    refine ⟨C,cp,?_⟩
    intro X xp A top inside
    have u := h X xp
    rw [eq] at u
    apply le_trans _ u
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    have lo := Nat.odd_iff.mp (pos n (inside n hn))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,top n hn⟩,inside n hn⟩
  rintro ⟨C,cp,h⟩
  refine ⟨C,cp,?_⟩
  intro X xp
  rw [eq]
  exact h X xp _ (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2)
    (fun n hn => (mem_filter.mp hn).2)

lemma total (β : ℝ) : bound E β ↔ globalCount Law.Far.failure β :=
  bridge (fun _ h => h.1) (fun X => by simp only [E,bad_iff]) β

lemma limited (S : ℕ → Prop) (c : ℕ) (β : ℝ) :
    bound (restricted S c) β ↔ globalCount (target S c) β :=
  bridge (fun _ h => h.2.2.1) (fun X => by
    unfold restricted
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
    ext n
    simp only [mem_filter,target,bad_iff]) β

lemma input (h : primeInput) : maynard := by
  intro ε ep
  obtain ⟨Q,q,C,cp,b⟩ := h ε ep
  refine ⟨Q,q,C,cp,?_⟩
  intro L m a lo lim p lt u
  have e : piAP (2^L) m a = (drawn Nat.Prime (2^L) m a).card := by
    unfold piAP
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
    ext n
    simp only [drawn,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
  rw [← e]
  exact b L m a lo lim p lt u

theorem squarefree_answer : squarefreeTest := by
  intro c hc
  simp only [saving,atMost,total,limited]
  exact from_squarefree hc

theorem prime_answer : primeTest := by
  intro may c hc
  simp only [saving,atMost,total,limited]
  exact from_primes (input may) hc

theorem progression_answer : consequence := by
  rintro may ⟨B,b⟩
  simp only [saving,total]
  exact eventually_seven (input may) (eventually_atTop.mpr ⟨B,b⟩)

lemma variable_input (h : xylouris) : windowInput := by
  intro ε ep
  obtain ⟨Q,lo,C,cp,g⟩ := h ε ep
  refine ⟨Q,lo,C,cp,?_⟩
  intro q a b p lt co
  obtain ⟨x,l,u,r⟩ := g q a b p lt co
  have e : piAP ⌊x⌋₊ q a = (drawn Nat.Prime ⌊x⌋₊ q a).card := by
    unfold piAP
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
    ext n
    simp only [drawn,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
  rw [e] at r
  exact ⟨x,l,u,r⟩

theorem variable_answer : variableTest := by
  intro x c hc β bt
  simp only [atMost,limited,total]
  exact window_exponents (variable_input x) hc bt

theorem ninety_answer : ninety := by
  rintro x ⟨B,b⟩
  simp only [atMost,total]
  exact window_seven (variable_input x) (eventually_atTop.mpr ⟨B,b⟩)

end
end ExceptionQuestion
