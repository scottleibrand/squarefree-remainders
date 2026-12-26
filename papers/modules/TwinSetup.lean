import TwinCosts

/-! Fix the slack parameter k and pass to a large power R of two. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
open Filter

def bits (k j : ℕ) := 100*k*j
structure Setup (k j R : ℕ) : Prop where
  kp : 1 ≤ k
  power : R = 2^j
  large : 5760 ≤ R
  log : regions (bits k j) ≤ R
  tau : tauCap (R^(4200*k)) R

lemma prepare (kp : 1 ≤ k) : ∀ᶠ j : ℕ in atTop, Setup k j (2^j) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (divisor_cap (4200*k))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (12800*k+4)] with j l b
  have a : j < 2^j := Nat.lt_two_pow_self
  refine ⟨kp,rfl,by omega,?_,hL _ (by omega)⟩
  apply le_trans _ (square_pow j (by omega))
  unfold regions bits
  nlinarith [Nat.mul_le_mul_right j b]

lemma Setup.limit (s : Setup k j R) : Limits R (bits k j) (R^(4200*k)) :=
  ⟨le_trans (by decide) s.large,s.log,s.tau⟩

lemma Setup.pos (s : Setup k j R) : 0 < R := lt_of_lt_of_le (by decide) s.large

lemma Setup.budget (s : Setup k j R) : Budget R (bits k j) (R^(4200*k)) ((R^(42*k))^3) := by
  have rp := s.pos
  have large := s.large
  have kp := s.kp
  have t : 24 ≤ R^1 := by simp;omega
  refine ⟨s.limit,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.le_self_pow (by omega) R,?_,?_⟩
  · apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp;omega : 2 ≤ R^1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ t) 2))).trans
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul t
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by simp;omega : 720 ≤ R^1)) 4))).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma Setup.wedge (s : Setup k j R) : 2*(R^(42*k))^2 < 2^bits k j := by
  have l := s.large
  have kp := s.kp
  rw [bits,Nat.mul_comm (100*k),pow_mul 2 j,← s.power]
  apply (Nat.mul_le_mul_right _ (by simp;omega : 2 ≤ R^1)).trans_lt
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma Setup.index_bound (s : Setup k j R) : 21*k+1 ≤ R := by
  have g := s.log
  have jp : 0 < j := Nat.pos_of_ne_zero (fun a => by
    have p := s.power
    have l := s.large
    rw [a,pow_zero] at p;omega)
  have e := Nat.le_mul_of_pos_right (100*k) jp
  unfold regions bits at g
  omega

end PairBound.Twins
