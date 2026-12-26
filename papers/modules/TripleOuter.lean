import TriplePowers
import TwinTotal
import PairLow

/-! Outside the congruence range use two witnesses. Up to the
fourth root, count the residue classes. Beyond the fourth root
use the full square-witness estimate. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}

structure Deck (k j R : ℕ) : Prop extends Ready k R where
  setup : ∃ l, 42*l = 709*k ∧ Twins.Setup l j R

lemma deck (kp : 1 ≤ k) :
    ∀ᶠ j : ℕ in Filter.atTop, Deck (210*k) j (2^j) := by
  obtain ⟨B,e⟩ := Filter.eventually_atTop.mp (eventual_cap 13 (709*(210*k)))
  filter_upwards [Twins.prepare (by omega : 1 ≤ 3545*k),
    Filter.eventually_ge_atTop (26:ℕ).factorial,Filter.eventually_ge_atTop B] with j s a b
  have g : j < 2^j := Nat.lt_two_pow_self
  exact ⟨⟨by omega,by omega,e _ (by omega)⟩,3545*k,by omega,s⟩

lemma mid (s : Ready k R) (lo : 143*k ≤ i) (hi : 4*i ≤ 709*k)
    (f : Off (R^i) a b c) (size : ∀ n ∈ S, n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+27) := by
  have rp := s.pos
  have big := s.big
  have w (n) (hn : n ∈ S) : twin (R^i) (R^(i+1)) a b n := by
    obtain ⟨q,r,t,o⟩ := hit n hn
    exact ⟨q,r,o.first,o.second⟩
  have up (n) (hn : n ∈ S) : n ≤ (R^i)^4 * R^(709*k-4*i) := by
    rw [← pow_mul,← pow_add]
    exact (size n hn).trans (Nat.pow_le_pow_right rp (by omega))
  have v : R^(709*k-4*i)+1 ≤ R^(709*k-4*i+1) := by
    rw [pow_succ']
    have e := Nat.mul_le_mul_right (R^(709*k-4*i)) (show 2 ≤ R by omega)
    have : 0 < R^(709*k-4*i) := by positivity
    omega
  apply (cheap_pair_when (fun v t => f.sa.pair v t) up w).trans
  apply (Nat.mul_le_mul_left _ v).trans
  simp only [← pow_add]
  exact Nat.pow_le_pow_right rp (by omega)

lemma volume {L : ℕ} (u : Witness Q V n a q) (v : Witness Q V n b r)
    (qp : 0 < Q) (an : a < n) (bn : b < n) (hi : n ≤ L) : Twins.Volume L (pt n a b q r) := by
  have x : L ≤ Q^2*L := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨f,_⟩ := u.cofactor an hi x
  obtain ⟨g,_⟩ := v.cofactor bn hi x
  have t := u.prime.pos
  have s := v.prime.pos
  constructor <;> simp only [pt,Int.natAbs_natCast,u.factor an,v.factor bn] <;> omega

lemma high (s : Deck k j R) (hi : 709*k ≤ 4*i) (f : Off (R^i) a b c)
    (ar : a ≤ R) (br : b ≤ R) (size : ∀ n ∈ S, R < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+29) := by
  obtain ⟨l,scale,p⟩ := s.setup
  have rp := s.pos
  have ne := f.ab
  unfold triple at hit
  choose! u v t w using hit
  let y (n) := pt n a b (u n) (v n)
  have eq (n) (hn : n ∈ S) : eqn false (y n) = (b:ℤ)-a :=
    point_equation (w n hn).first (w n hn).second (ar.trans_lt (size n hn).1)
      (br.trans_lt (size n hn).1)
  have one : Set.InjOn y ↑S := by
    intro n hn m hm e
    have g (n) (hn : n ∈ S) : (y n).u^2*(y n).s = (n:ℤ)-a :=
      int_factor (w n hn).first (ar.trans_lt (size n hn).1)
    have h := g n hn
    rw [e,g m hm] at h
    omega
  apply le_trans _ (Nat.pow_le_pow_right rp (by omega : 24*l+29 ≤ 423*k+29))
  apply Twins.full p (h:=(b:ℤ)-a) (by omega) (by omega) one eq
  · intro n hn
    rw [scale]
    exact volume (w n hn).first (w n hn).second (by positivity) (ar.trans_lt (size n hn).1)
      (br.trans_lt (size n hn).1) (size n hn).2
  intro n hn
  simp only [y,pt,Int.natAbs_mul,Int.natAbs_natCast]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R
    (Nat.mul_le_mul (w n hn).first.large.le (w n hn).second.large.le)) 2)
  rw [← pow_add,← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right rp (by omega)

theorem all (s : Deck k j R) (lo : 137*k ≤ i) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ar : a ≤ R) (br : b ≤ R) (cr : c ≤ R) (size : ∀ n ∈ S, R < n ∧ n ≤ R^(709*k))
    (hit : ∀ n ∈ S, triple (R^i) (R^(i+1)) a b c n) :
    S.card ≤ R^(423*k+29) := by
  have kp := s.kp
  have p : R ≤ R^i := Nat.le_self_pow (by omega : i ≠ 0) _
  have f : Off (R^i) a b c := Off.small ab bc ac (ar.trans p) (br.trans p) (cr.trans p)
  rcases le_total i (143*k) with u|u
  · exact (low s.toReady lo u f (fun n hn => ⟨cr.trans_lt (size n hn).1,(size n hn).2⟩)
      hit).trans (Nat.pow_le_pow_right s.pos (by omega))
  rcases le_total (4*i) (709*k) with g|g
  · exact (mid s.toReady u g f (fun n hn => (size n hn).2) hit).trans
      (Nat.pow_le_pow_right s.pos (by omega))
  exact high s g f ar br size hit

end PairBound.Triple
