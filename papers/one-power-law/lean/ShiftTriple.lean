import TripleOuter
import MixedTotal

/-! A block of offsets R^z a. The coefficient a ranges through
[0,R]. All three offsets must be strictly below the tested integer. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l z : ℕ}

lemma coprime (p : R = 2^j) (lo : 2 ≤ Q) (qpr : q.Prime) (l : Q < q) (z : ℕ) :
    (R^z).Coprime q := by
  rw [p]
  exact (((Nat.coprime_primes Nat.prime_two qpr).mpr (by omega)).pow_left j).pow_left z

lemma apart (p : R = 2^j) (lo : 2 ≤ R) (hi : R ≤ Q)
    (ne : a ≠ b) (ar : a ≤ R) (br : b ≤ R) (z : ℕ) : Away Q (R^z*a) (R^z*b) := by
  intro q qp ql e
  exact Away.small ne ar br q qp (hi.trans_lt ql)
    (Nat.ModEq.cancel_left_of_coprime (coprime p (lo.trans hi) qp ql z).symm e)

lemma tall (s : Deck k j R) (hi : 709*k ≤ 4*i) (vscale : z ≤ 709*k) (ne : a ≠ b)
    (ar : a ≤ R) (br : b ≤ R) (size : ∀ n ∈ S, R^z*a < n ∧ R^z*b < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) (R^z*a) (R^z*b) (R^z*c) n) :
    S.card ≤ R^(423*k+27) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have kp := s.kp
  have g := s.big
  unfold triple at hit
  choose! u v t w using hit
  let y (n) := pt n (R^z*a) (R^z*b) (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (↑(R^z*b:ℕ):ℤ)-↑(R^z*a:ℕ) :=
    point_equation (w n hn).first (w n hn).second (size n hn).1
      (size n hn).2.1
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-↑(R^z*a:ℕ) :=
      int_factor (w n hn).first (size n hn).1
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
    exact volume (w n hn).first (w n hn).second (by positivity) (size n hn).1
      (size n hn).2.1 (size n hn).2.2
  · intro n hn
    simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R
      (Nat.mul_le_mul (w n hn).first.large.le (w n hn).second.large.le)) 2)
    rw [← pow_add,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right rp (by omega)
  intro n hn
  have lo : 2 ≤ R^i := (le_trans (by omega : 2 ≤ R) (Nat.le_self_pow (by omega : i ≠ 0) _))
  exact ⟨(coprime p.power lo (w n hn).first.prime (w n hn).first.large z).isCoprime,
    (coprime p.power lo (w n hn).second.prime (w n hn).second.large z).isCoprime⟩

theorem scaled (s : Deck k j R) (vscale : z ≤ 709*k) (lo : 137*k ≤ i)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ar : a ≤ R) (br : b ≤ R) (cr : c ≤ R)
    (size : ∀ n ∈ S, R^z*a < n ∧ R^z*b < n ∧ R^z*c < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) (R^z*a) (R^z*b) (R^z*c) n) :
    S.card ≤ R^(423*k+27) := by
  have kp := s.kp
  have g := s.big
  have rp : 2 ≤ R := by omega
  have p : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  obtain ⟨_,_,e⟩ := s.setup
  have f : Off (R^i) (R^z*a) (R^z*b) (R^z*c) :=
    ⟨fun h => ab (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < R^z) h),
      apart e.power rp p ab ar br z,apart e.power rp p bc br cr z,apart e.power rp p ac ar cr z⟩
  rcases le_total i (143*k) with u|u
  · exact (low s.toReady lo u f (fun n hn => (size n hn).2.2) hit).trans
      (Nat.pow_le_pow_right s.pos (by omega))
  rcases le_total (4*i) (709*k) with w|w
  · exact mid s.toReady u w f (fun n hn => (size n hn).2.2.2) hit
  exact tall s w vscale ab ar br
    (fun n hn => ⟨(size n hn).1,(size n hn).2.1,(size n hn).2.2.2⟩) hit

end PairBound.Triple
