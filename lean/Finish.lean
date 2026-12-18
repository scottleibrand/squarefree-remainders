import AllRem7
import AllRem14
import Small

/- The computations are hypotheses. No axiom asserts their correctness. -/
namespace Sieve.Finish
set_option maxHeartbeats 5000000

abbrev N : ℕ := 218243035014578023
abbrev P : ℕ := 118108586701384927
abbrev T : ℕ := 2196376850869726373
def oddExp (i : Fin 14) := i.val+1
def classExp (i : Fin 10) : ℕ :=
  if i.val < 4 then i.val else if i.val < 9 then i.val+1 else 11
def hits (n q e : ℕ) := q*q ∣ n-2^e

def PairTest {k : ℕ} (n z : ℕ) (e : Fin k → ℕ) : Prop :=
  ∀ i j, i < j → ∃ q : ℕ, Nat.Prime q ∧ q ≤ z ∧ (hits n q (e i) ∨ hits n q (e j))

def High {k : ℕ} (n z : ℕ) (e : Fin k → ℕ) : Prop :=
  ∃ i j, i < j ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    z < p ∧ z < q ∧ hits n p (e i) ∧ hits n q (e j)

theorem alternatives {k : ℕ} (n z : ℕ) (e : Fin k → ℕ)
    (h : ∀ i, ¬ Squarefree (n-2^(e i))) : PairTest n z e ∨ High n z e := by
  have w (i) : ∃ p : ℕ, Nat.Prime p ∧ hits n p (e i) := by
    have bad := h i
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    exact bad
  by_cases a : PairTest n z e
  · exact .inl a
  right
  unfold PairTest at a
  push Not at a
  obtain ⟨i,j,ij,r⟩ := a
  obtain ⟨p,hp,s⟩ := w i
  obtain ⟨q,hq,t⟩ := w j
  refine ⟨i,j,ij,p,q,hp,hq,?_,?_,s,t⟩
  · by_contra! b
    exact (r p hp b).1 s
  · by_contra! b
    exact (r q hq b).2 t

def Census14 : Prop :=
  ∀ n : ℕ, 16384 < n → n < N → n%2=1 →
    (PairTest n 40000 oddExp → n ∈ Residual14.entries) ∧
    (High n 40000 oddExp → ∃ i : Fin 14, Squarefree (n-2^(oddExp i)))

def Census7 : Prop :=
  ∀ n : ℕ, 2048 < n → n < P → n%36=7 →
    (PairTest n 22000 classExp → n ∈ Residual7.entries) ∧
    (High n 22000 classExp → ∃ i : Fin 10, Squarefree (n-2^(classExp i)))

theorem lower14 (run : Census14) (n : ℕ) (hn : 1 < n) (lt : n < N)
    (ho : n%2=1) : Certify.Good 14 n := by
  by_cases lo : n≤16384
  · exact Small.small14 hn ho lo
  obtain ⟨low,high⟩ := run n (by omega) lt ho
  by_contra bad
  have none (i : Fin 14) : ¬ Squarefree (n-2^(oddExp i)) := by
    intro hs
    have le : oddExp i ≤ 14 := i.isLt
    have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le
    exact bad ⟨oddExp i,Nat.succ_pos _,le,lt_of_le_of_lt b (by norm_num; omega),hs⟩
  rcases alternatives n 40000 oddExp none with h|h
  · exact bad (Residual14.checked n (low h))
  · obtain ⟨i,hi⟩ := high h
    exact none i hi

theorem lower7 (run : Census7) (n : ℕ) (lt : n < P) (hr : n%36=7) :
    PrimeCert.Good 11 n := by
  by_cases lo : n≤2048
  · exact Small.small7 hr lo
  obtain ⟨low,high⟩ := run n (by omega) lt hr
  intro hp
  by_contra bad
  have none (i : Fin 10) : ¬ Squarefree (n-2^(classExp i)) := by
    intro hs
    have le : classExp i ≤ 11 := by unfold classExp; split_ifs <;> omega
    have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le
    exact bad ⟨classExp i,le,lt_of_le_of_lt b (by norm_num; omega),hs⟩
  rcases alternatives n 22000 classExp none with h|h
  · exact bad (Residual7.checked n (low h) hp)
  · obtain ⟨i,hi⟩ := high h
    exact none i hi

theorem endpoint14 : ¬ Certify.Good 14 N ∧ Certify.Good 15 N := by
  refine ⟨?_,⟨15,by decide,by decide,by decide,Rare.positive15⟩⟩
  rintro ⟨i,hi,hl,_,hs⟩
  exact Rare.positive15Bad i hi (by omega) hs

theorem endpoint7 : Nat.Prime P ∧ P%36=7 ∧ ¬ PrimeCert.Good 11 P ∧ PrimeCert.Good 12 P := by
  obtain ⟨hp,hr⟩ := Rare.primeAt118108586701384927
  refine ⟨hp,hr,?_,fun _ => ⟨12,by decide,by decide,Rare.prime12⟩⟩
  intro good
  obtain ⟨i,hi,_,hs⟩ := good hp
  exact Rare.prime12Bad i (by omega) (by omega) hs

theorem at_zero : Squarefree (N - 2^0) := Rare.zero
end Sieve.Finish
#print axioms Sieve.Finish.lower14
#print axioms Sieve.Finish.lower7
#print axioms Sieve.Finish.endpoint14
#print axioms Sieve.Finish.endpoint7
#print axioms Sieve.Finish.at_zero
