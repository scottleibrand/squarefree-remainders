import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A union of r residue classes containing a run of 2^r integers covers the
whole subsequent ray. We use exponential sums, allowing repeated bases. -/
namespace ShiftGap
noncomputable section

abbrev Terms := List (ℂ × ℂ)

/-- Each term is (coefficient, base). -/
def ev : Terms → ℕ → ℂ
  | [], _ => 0
  | (a,z) :: ts, n => a * z^n + ev ts n

def diff (z : ℂ) (ts : Terms) : Terms :=
  ts.map fun (a,w) => (a*(w-z),w)

theorem ev_diff (z : ℂ) (ts : Terms) (n : ℕ) :
    ev (diff z ts) n = ev ts (n+1) - z * ev ts n := by
  induction ts with
  | nil => simp [ev,diff]
  | cons x ts ih =>
    rcases x with ⟨a,w⟩
    simp only [diff, List.map_cons,ev] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem persistent (ts : Terms) (b : ℕ)
    (h : ∀ i < ts.length, ev ts (b+i) = 0) :
    ∀ i, ev ts (b+i) = 0 := by
  induction len : ts.length generalizing ts with
  | zero => simp [List.length_eq_zero_iff.mp len,ev]
  | succ k ih =>
    cases ts with
    | nil => simp at len
    | cons x tail =>
      rcases x with ⟨a,z⟩
      simp at len
      have hz : ∀ i, ev (diff z tail) (b+i) = 0 := by
        apply ih (diff z tail) _ (by simp [diff,len])
        intro i hi
        simp only [diff,List.length_map] at hi
        have hh := h i (by simp; omega)
        have hh' := h (i+1) (by simp; omega)
        rw [← Nat.add_assoc] at hh'
        rw [ev_diff]
        simp only [ev, pow_succ] at hh hh'
        linear_combination hh' - z * hh
      intro i
      induction i with
      | zero => exact h 0 (by simp)
      | succ i ih' =>
        have he := hz i
        rw [ev_diff] at he
        rw [← Nat.add_assoc]
        simp only [ev,pow_succ] at ih' ⊢
        linear_combination he + z * ih'

theorem ev_append (s t : Terms) (n : ℕ) :
    ev (s ++ t) n = ev s n + ev t n := by
  induction s with
  | nil => simp [ev]
  | cons x s ih =>
    rcases x with ⟨a,w⟩
    simp [ev,ih,add_assoc]

def times (a z : ℂ) (s : Terms) : Terms :=
  s.map fun (b,w) => (a*b,z*w)

theorem ev_times (a z : ℂ) (s : Terms) (n : ℕ) :
    ev (times a z s) n = a * z^n * ev s n := by
  induction s with
  | nil => simp [times,ev]
  | cons x s ih =>
    rcases x with ⟨b,w⟩
    simp only [times,List.map_cons,ev] at ih ⊢
    rw [ih,mul_pow]
    ring

/-- Each factor is (base, target). -/
def expand : Terms → Terms
  | [] => [(1,1)]
  | (z,c) :: us => times 1 z (expand us) ++ times (-c) 1 (expand us)

theorem len_expand (us : Terms) : (expand us).length = 2^us.length := by
  induction us with
  | nil => simp [expand]
  | cons x us ih =>
    rcases x with ⟨z,c⟩
    simp [expand,times,ih,pow_succ,Nat.mul_two]

theorem ev_expand (us : Terms) (n : ℕ) :
    ev (expand us) n = 0 ↔ ∃ p ∈ us, p.1 ^ n = p.2 := by
  induction us with
  | nil => simp [expand,ev]
  | cons x us ih =>
    rcases x with ⟨z,c⟩
    rw [expand, ev_append, ev_times, ev_times]
    rw [show 1 * z ^ n * ev (expand us) n + -c * 1 ^ n * ev (expand us) n =
        (z ^ n - c) * ev (expand us) n by ring, mul_eq_zero, sub_eq_zero, ih]
    simp

theorem gap (us : Terms) (b : ℕ)
    (h : ∀ i < 2 ^ us.length, ∃ p ∈ us, p.1 ^ (b+i) = p.2) :
    ∀ i, ∃ p ∈ us, p.1 ^ (b+i) = p.2 := by
  simp only [← ev_expand] at h ⊢
  rw [← len_expand] at h
  exact persistent _ _ h

end
end ShiftGap
