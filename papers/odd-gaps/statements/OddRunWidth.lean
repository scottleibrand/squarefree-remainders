import OddRunMedium

/-! Room retained after restricting an interval to one class. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {A B C P T : ℕ}

lemma width_positive (r : ℕ) : 0 < width r := by unfold width; positivity

lemma width_step (n : ℕ) : width n ≤ width (n+1) ∧ width (n+1) ≤ 2*width n := by
  have b : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  have e (s : ℕ) : width (2*s) = 3^s := by
    rw [width,show 2*s/2=s by omega,show 2*s%2=0 by omega]
    simp
  have o (s : ℕ) : width (2*s+1) = 3^s*2 := by
    rw [width,show (2*s+1)/2=s by omega,show (2*s+1)%2=1 by omega]
  rcases b with h|h
  · obtain ⟨s,rfl⟩ : ∃ s, n=2*s := ⟨_,h⟩
    rw [e,o];omega
  obtain ⟨s,rfl⟩ : ∃ s, n=2*s+1 := ⟨_,h⟩
  rw [o,show 2*s+1+1=2*(s+1) by omega,e,pow_succ]
  omega

lemma width_add (n s : ℕ) : (2*s+1)*width n ≤ width (n+2*s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show n+2*(s+1) = n+2*s+2 by omega, width_two]
    have v := Nat.mul_le_mul_right (width n) (show 2*(s+1)+1 ≤ 3*(2*s+1) by omega)
    linarith only [v,ih]

lemma width_room (hp : p.Prime) (odd : 3 ≤ p) (budget : p-1 ≤ r) :
    p*width (r-(p-1)) ≤ width r := by
  have o := hp.eq_two_or_odd
  have v := width_add (r-(p-1)) (p/2)
  rwa [show 2*(p/2)+1=p by omega,show r-(p-1)+2*(p/2)=r by omega] at v

lemma block_room (hx : x < p) (h : j < n) (e : p*n ≤ N) : x+p*j < N := by
  have v := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at v
  omega

#print axioms width_room
end OddRun
