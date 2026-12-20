import LawCases

/-! One huge prime uses only counting of multiples. A pair above
the upper cutoff is covered by the mixed determinant estimate. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma single (s : Deck k j R) (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, ∃ q, Row k R z n a q ∧ R^(423*k) < q) :
    S.card ≤ R^(286*k) := by
  have rp := s.pos
  have many (n) (hn : n ∈ S) : n ≤ R^(709*k) ∧ R^z*a < n ∧
      ∃ q > R^(423*k), q^2 ∣ n-R^z*a := by
    obtain ⟨q,h,big⟩ := hit n hn
    exact ⟨size n hn,h.lt,q,big,h.div⟩
  have m := ShiftGap.largeOne (X:=R^(709*k)) (B:=R^(423*k)) (by positivity) many
  push_cast at m
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at m
  have h : (S.card:ℝ) ≤ (R:ℝ)^(286*k) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^(423*k))
    rw [← pow_add,show 286*k+423*k=709*k by omega]
    exact m
  exact_mod_cast h

lemma pair (s : Deck k j R) (vscale : z ≤ 709*k)
    (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, ∃ q r, Duo k R z n a b q r) :
    S.card ≤ R^(423*k+27) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have kp := s.kp
  have g := s.big
  choose! u v w using hit
  rcases S.eq_empty_or_nonempty with empty|⟨m,hm⟩
  · simp [empty]
  have ne := (w m hm).ne s (size m hm)
  have ar := (w m hm).first.coeff
  have br := (w m hm).second.coeff
  let y (n) := pt n (R^z*a) (R^z*b) (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) :=
    point_equation (w n hn).first.toWitness (w n hn).second.toWitness (w n hn).first.lt
      (w n hn).second.lt
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-↑(R^z*a:ℕ) :=
      int_factor (w n hn).first.toWitness (w n hn).first.lt
    have h := g n hn
    rw [e,g m hm] at h
    omega
  apply le_trans _ (Nat.pow_le_pow_right rp (by omega : 24*l+29 ≤ 423*k+27))
  have dh : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) = ↑(R^z:ℕ)*((b:ℤ)-a) := by push_cast;ring
  have nz : (b:ℤ)-a ≠ 0 := by omega
  have h0 : (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) ≠ 0 := by rw [dh];exact mul_ne_zero (by positivity) nz
  apply Mixed.full p h0 (by omega : z ≤ 42*l) dh (by omega) _ one eq
  · intro n hn
    rw [scale]
    exact volume (w n hn).first.toWitness (w n hn).second.toWitness (by positivity) (w n hn).first.lt
      (w n hn).second.lt (size n hn)
  · intro n hn
    simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
    have h := (w n hn).big
    have up := Nat.pow_le_pow_left (h.le.trans (Nat.le_mul_of_pos_left _ rp)) 2
    rw [← pow_mul] at up
    exact (Nat.pow_le_pow_right rp (by omega : 42*l ≤ 423*k*2)).trans up
  intro n hn
  have lo : 2 ≤ R^(137*k) := le_trans (by omega : 2 ≤ R) (Nat.le_self_pow (by omega : 137*k ≠ 0) _)
  exact ⟨(coprime p.power lo (w n hn).first.prime (w n hn).first.large z).isCoprime,
    (coprime p.power lo (w n hn).second.prime (w n hn).second.large z).isCoprime⟩

end
end PairBound.Law
