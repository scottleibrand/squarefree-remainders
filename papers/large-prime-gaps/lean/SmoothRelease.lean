import SmoothPack

namespace Protected.Plant
open Finset Real Moment
open scoped Classical
noncomputable section

def attained (β : ℝ) (y : ℕ) (v : ℝ) :=
  ∃ (F : Finset ℕ) (d a : ℕ → ℕ) (H : ℕ), 0 < H ∧
    (∀ i ∈ F, 1 < d i ∧ d i ∣ H) ∧ (∀ p, Copies d F p (limCopies β p)) ∧
    (∀ u : ℕ, ∃ i ∈ F, u ≡ a i [MOD d i]) ∧
    v = (leftOver d a F y H : ℝ) / H

variable {q B m p y : ℕ} {t a : ℕ → ℕ} {S T : Finset ℕ} {β : ℝ}

lemma last_period (cap : q ≤ T.card*m) (pos : 0 < m) (h : Block B T S a)
    (pr : q.Prime) (inside : ∀ i ∈ range T.card, t i ∈ T) (i) (hi : i ∈ pool q S) :
    1 < period q m t i ∧ period q m t i ∣ B*q := by
  unfold period
  split
  next lt =>
    have dvd := h.tokens _ (inside _ (radix cap pos lt))
    rw [mul_comm B]
    exact ⟨pr.one_lt.trans_le (Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos dvd h.pos)),
      Nat.mul_dvd_mul_left q dvd⟩
  next ng =>
    have w := h.rows _ (members hi ng)
    exact ⟨w.1,w.2.trans (dvd_mul_right ..)⟩

lemma last_cover (cap : q ≤ T.card*m) (pos : 0 < m) (h : Block B T S a)
    (pr : q.Prime) (cop : q.Coprime B) (inside : ∀ i ∈ range T.card, t i ∈ T) :
    ∀ u : ℕ, ∃ i ∈ pool q S, u ≡ phase q B a i [MOD period q m t i] := by
  intro u
  by_cases dv : B ∣ u
  · obtain ⟨b,rfl⟩ := dv
    have lt := Nat.mod_lt b pr.pos
    refine ⟨b%q,mem_union_left _ (mem_range.mpr lt),?_⟩
    rw [phase,period,ite_eq_left lt,ite_eq_left lt,lock cop (h.tokens _ (inside _ (radix cap pos lt)))]
    simp [Nat.ModEq]
  have fail := mt (h.gap u).mp dv
  push Not at fail
  obtain ⟨j,hj,e⟩ := fail
  refine ⟨q+j, old_mem _ hj,?_⟩
  simpa [phase,period] using e

lemma last_gap (cap : q ≤ T.card*m) (pos : 0 < m) (h : Block B T S a) (pr : q.Prime)
    (inside : ∀ i ∈ range T.card, t i ∈ T) (big : y ≤ q) :
    q ≤ leftOver (period q m t) (phase q B a) (pool q S) y (B*q) := by
  refine (card_range q).symm.le.trans ?_
  apply card_le_card_of_injOn (fun u => B*u)
  · intro u hu
    rw [mem_coe,mem_filter]
    refine ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hu) h.pos),?_⟩
    intro i hi sm hit
    by_cases lt : i < q
    · have dv : q ∣ period q m t i := by rw [period,ite_eq_left lt];exact dvd_mul_right ..
      have ne := (Nat.zero_lt_of_lt (last_period cap pos h pr inside i hi).1).ne'
      exact (in_past.mp (sm (Nat.mem_primeFactors.mpr ⟨pr,dv,ne⟩))).1.not_ge big
    rw [phase,period,ite_eq_right lt,ite_eq_right lt] at hit
    exact (h.gap _).mpr (dvd_mul_right B u) _ (members hi lt) hit
  exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left h.pos

theorem wrap_repeat {k : ℕ} (b0 : 0 ≤ β) (pr : q.Prime) (big : y ≤ q)
    (hi : q ≤ 2^k * limCopies β q) (free' : ∀ i < k, P i < q) :
    ∃ v, attained β y v ∧ ((base k:ℝ))⁻¹ ≤ v := by
  obtain ⟨T,S,a,card,h⟩ := build k
  obtain ⟨t,inside,inj⟩ := assign (card_range T.card).le
  have cop := free pr free'
  rw [←card] at hi
  have pos := one_le_limit b0 q
  have sz := last_period hi pos h pr inside
  have cp := legal hi b0 pr cop h inj
  have all := last_cover hi pos h pr cop inside
  have cnt := last_gap hi pos h pr inside big
  have H := Nat.mul_pos h.pos pr.pos
  refine ⟨_,⟨_,_,_,_,H,sz,cp,all,rfl⟩,?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr H),Nat.cast_mul,←mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr h.pos).ne',one_mul]
  exact Nat.cast_le.mpr cnt

#print axioms wrap_repeat
end
end Protected.Plant
