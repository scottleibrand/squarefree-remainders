import LawLevel

/-! A modular inverse-square estimate after fixing q and r. The
nonzero residue is needed at only one of these two primes. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma Trio.unit (s : Deck k j R) (v : Trio k R z n a b c q r t) (h : n ≤ R^(709*k)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (q*r)^2 ∧ R^(137*k) < p ∧ ¬(p:ℤ) ∣ (n:ℤ)-↑(R^z*c:ℕ) := by
  rcases v.distinct s h with e|e
  · exact ⟨q,v.first.prime,(dvd_mul_right q r).trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
      v.first.large,v.first.unit s e v.third.coeff⟩
  exact ⟨r,v.second.prime,(dvd_mul_left r q).trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
    v.second.large,v.second.unit s e v.third.coeff⟩

lemma bin (s : Deck k j R) {v : ℕ → ℕ} (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (u : ∀ n ∈ S, Trio k R z n a b c q r (v n))
    (lev : ∀ n ∈ S, Levels k R i m q r (v n))
    (same : ∀ n ∈ S, v n/R^span k i m = l) : S.card ≤ bill 13 R := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let U := R^span k i m
  let h := R^z*c
  let x (n) : ℤ := ↑(v n%U)
  let y (n) : ℤ := ↑((n-h)/(v n)^2:ℕ)
  let o : ℤ := ↑(U*l)
  have rp := s.pos
  have kp := s.kp
  have up : 0 < U := by unfold U;positivity
  have e (n) (hn : n ∈ S) : o+x n = v n := by
    unfold o x U
    rw [← Int.natCast_add,← same n hn,add_comm,Nat.mod_add_div]
  have a0 := u g hg
  obtain ⟨p,pr,dv,pl,unit⟩ := a0.unit s (sz g hg)
  have mod (n) (hn : n ∈ S) : (↑((q*r)^2:ℕ):ℤ) ∣ (o+x n)^2*y n-((g:ℤ)-h) := by
    have t := u n hn
    rw [e n hn,show y n = ↑((n-R^z*c)/(v n)^2:ℕ) from rfl,
      int_factor t.third.toWitness t.third.lt,show h=R^z*c from rfl,sub_sub_sub_cancel_right,mul_pow]
    exact Nat.modEq_iff_dvd.mp (pair_mod a0.first.toWitness a0.second.toWitness
      t.first.toWitness t.second.toWitness a0.qr)
  have w := lev g hg
  obtain ⟨il,ih,ml,mh,_⟩ := w
  have cap : U ≤ R^(137*k) := Nat.pow_le_pow_right rp (by unfold span;omega)
  apply inverse_square pr dv unit (x:=x) (y:=y)
    _ _ (cap.trans_lt pl) _ mod ((lev g hg).det s)
    rp (by positivity : 0 < R^(709*k)) (cap.trans (Nat.pow_le_pow_right rp (by omega)))
    (Nat.pow_le_pow_right rp (by omega)) s.tau
  · intro n _
    simp only [x,Int.natAbs_natCast]
    exact ⟨by positivity,(Nat.mod_lt _ up).le⟩
  · intro n hn
    have zt := (u n hn).third
    have lt : 0 < v n := zt.prime.pos
    rw [show y n = ↑((n-R^z*c)/(v n)^2:ℕ) from rfl,Int.natAbs_natCast]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (v n)^2 by positivity)
    rw [zt.factor zt.lt]
    apply le_trans (b:=R^(709*k)) ((Nat.sub_le ..).trans (sz n hn))
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (lev n hn).tlo 2))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  intro n hn n' hn' eq
  have wq : v n = v n' := by
    have w := e n hn
    rw [eq,e n' hn'] at w
    exact Int.ofNat_inj.mp w.symm
  have t := u n hn
  rw [wq] at t
  exact t.same s (u n' hn') (sz n hn) (sz n' hn')

end
end PairBound.Law
