import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mathematical specification of the two-sided power-free sieve. This file
does not assume a formula for the cutoff, primality of the large bases,
or any particular machine implementation of the root estimate. -/
namespace PowerSieve

def Free (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p^k ∣ n

theorem two {n : ℕ} : Free 2 n ↔ Squarefree n := by
  simp only [Free,Nat.squarefree_iff_prime_squarefree,pow_two]

theorem factorOut {k : ℕ} (hk : 0 < k) (m : ℕ) (hm : 0 < m) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Free k v ∧ m = u^k * v := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases free : Free k m
    · exact ⟨1,m,by decide,hm,free,by simp⟩
    unfold Free at free
    push Not at free
    obtain ⟨p,hp,hd⟩ := free
    have hmul := Nat.mul_div_cancel' hd
    have hpow := Nat.one_lt_pow hk.ne' hp.one_lt
    have hpos : 0 < m / p^k := by
      by_contra! le
      rw [Nat.eq_zero_of_le_zero le,mul_zero] at hmul
      omega
    obtain ⟨u,v,hu,hv,fr,eq⟩ := ih _ (Nat.div_lt_self hm hpow) hpos
    exact ⟨p*u,v,Nat.mul_pos hp.pos hu,hv,fr,by rw [mul_pow,mul_assoc,← eq,hmul]⟩

def Marked (H k c n : ℕ) (keep : ℕ → Prop) : Prop :=
  (∃ p ≤ c, Nat.Prime p ∧ p^k ∣ n) ∨
    ∃ m : ℕ, 0 < m ∧ m ≤ H / (c+1)^k ∧ keep m ∧
      ∃ d > c, d^k ≤ H/m ∧ n = m*d^k

/-- Skipping a cofactor which is itself divisible by a kth power is safe,
even with a smaller cutoff than the usual hyperbola split. -/
theorem marked_iff {H k c n : ℕ} (hk : 0 < k) (hc : 0 < c) (hn : 0 < n)
    (hh : n ≤ H) {keep : ℕ → Prop} (safe : ∀ m, Free k m → keep m) :
    Marked H k c n keep ↔ ¬Free k n := by
  constructor
  · rintro (⟨p,_,hp,hd⟩ | ⟨m,_,_,_,d,hd,_,eq⟩) free
    · exact free p hp hd
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    exact free p hp (eq.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div k) m)
  · intro h
    unfold Free at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    by_cases pc : p ≤ c
    · exact Or.inl ⟨p,pc,hp,hd⟩
    obtain ⟨w,hw⟩ := hd
    obtain ⟨u,v,hu,hv,hf,eq⟩ := factorOut hk w (by
      by_contra! hw'
      rw [Nat.eq_zero_of_le_zero hw',mul_zero] at hw
      omega)
    have ge : c < p*u := lt_of_lt_of_le (by omega : c < p) (Nat.le_mul_of_pos_right p hu)
    have val : n = v*(p*u)^k := by rw [hw,eq,mul_pow]; ring
    have lim : v ≤ H / (c+1)^k := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos c))]
      apply le_trans _ hh
      rw [val]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _)
    exact Or.inr ⟨v,hv,lim,safe v hf,p*u,ge,
      (Nat.le_div_iff_mul_le hv).mpr (by rw [Nat.mul_comm,← val];exact hh),val⟩

/-- Exact root postcondition. Any approximation can be used before the
two correction comparisons have established these inequalities. -/
def Bracket (k x r : ℕ) : Prop := r^k ≤ x ∧ x < (r+1)^k

theorem root_iff {k x r : ℕ} (h : Bracket k x r) (d : ℕ) :
    d ≤ r ↔ d^k ≤ x := by
  constructor
  · intro le
    exact le_trans (Nat.pow_le_pow_left le k) h.1
  · intro hd
    by_contra! gt
    exact h.2.not_ge (le_trans (Nat.pow_le_pow_left gt k) hd)

theorem enumerate {k lo hi m r d : ℕ} (hm : 0 < m) (h : Bracket k (hi/m) r) :
    d ≤ r ∧ lo ≤ m*d^k ↔ lo ≤ m*d^k ∧ m*d^k ≤ hi := by
  rw [root_iff h,Nat.le_div_iff_mul_le hm,Nat.mul_comm (d^k)]
  exact and_comm

theorem earlyBreak {k lo m a d : ℕ} (ha : a ≤ d) (below : m*d^k < lo) :
    m*a^k < lo := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha k)) below

theorem earlyBreakM {k H c m a : ℕ} (hma : m ≤ a) (high : H/m < (c+1)^k)
    (hm : 0 < m) : H/a < (c+1)^k :=
  lt_of_le_of_lt (Nat.div_le_div_left hma hm) high

/-- Distance to the first multiple, valid even at a maximal machine word.
The formula performs no addition to lo. -/
def first (lo d : ℕ) := d-1 - (lo-1)%d

theorem first_lt {lo d : ℕ} (hd : 0 < d) : first lo d < d := by
  unfold first
  omega

theorem strike_iff {lo d : ℕ} (hl : 0 < lo) (hd : 0 < d) (i : ℕ) :
    d ∣ lo+i ↔ ∃ j : ℕ, i = first lo d + d*j := by
  have mod := Nat.mod_add_div (lo-1) d
  have lt := Nat.mod_lt (lo-1) hd
  have eq : lo + first lo d = d*((lo-1)/d+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    unfold first
    omega
  constructor
  · intro div
    obtain ⟨k,hk⟩ := div
    have low : (lo-1)/d < k := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm,← hk];omega)
    refine ⟨k-((lo-1)/d+1),?_⟩
    have he := congrArg (d * ·) (Nat.add_sub_of_le (show (lo-1)/d+1 ≤ k by omega))
    rw [Nat.mul_add,← eq,← hk] at he
    omega
  · rintro ⟨j,rfl⟩
    exact ⟨(lo-1)/d+1+j,by rw [← add_assoc,eq,← mul_add]⟩

/-- Quotient obtained by multiplying x by floor(B/d) and retaining
the high half of the product in base B. -/
def approx (B d x : ℕ) := (x * (B / d)) / B

theorem quotient_bounds {B d x : ℕ} (hd : 0 < d) (hx : x < B) :
    approx B d x * d ≤ x ∧ x < approx B d x * d + d + d := by
  have hb : 0 < B := by omega
  let q := approx B d x
  have l : q*B ≤ x*(B/d) := Nat.div_mul_le_self _ _
  have u : x*(B/d) < q*B+B := Nat.lt_div_mul_add hb
  have l' := Nat.div_mul_le_self B d
  have u' : B < B/d*d+d := Nat.lt_div_mul_add hd
  constructor
  · apply (Nat.mul_le_mul_right_iff hb).mp
    change q*d*B ≤ _
    calc
      _ = (q*B)*d := by ring
      _ ≤ x*(B/d)*d := Nat.mul_le_mul_right _ l
      _ ≤ x * B := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ l'
  · apply Nat.lt_of_mul_lt_mul_right (a:=B)
    change _ < (q*d+d+d)*B
    calc
      x*B ≤ x*(B/d*d+d) := Nat.mul_le_mul_left _ u'.le
      _ = x*(B/d)*d+x*d := by ring
      _ < (q*B+B)*d+B*d := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right u hd)
        (Nat.mul_lt_mul_of_pos_right hx hd)
      _ = _ := by ring

/-- The single correction in the native reciprocal plans computes x % d exactly. -/
theorem reciprocal_exact {B d x : ℕ} (hd : 0 < d) (hx : x < B) :
    let r := x - approx B d x * d
    (if d ≤ r then r-d else r) = x%d := by
  let r := x - approx B d x * d
  obtain ⟨l,u⟩ := quotient_bounds hd hx
  have mod : x%d = r%d := by
    have eq : r + approx B d x*d = x := Nat.sub_add_cancel l
    calc
      _ = (r+approx B d x*d)%d := by rw [eq]
      _ = r%d := Nat.add_mul_mod_self_right ..
  have lt : r < d+d := by unfold r; omega
  change (if d ≤ r then r-d else r) = _
  rw [mod]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : r-d < d)]
  · exact (Nat.mod_eq_of_lt (by omega : r<d)).symm

end PowerSieve
