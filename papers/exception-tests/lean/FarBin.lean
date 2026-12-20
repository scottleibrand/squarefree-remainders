import FarChart

/-! Fix a prime at one shift and localize the second prime to one interval. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

theorem bin (s : Grid T Y R) {v : ℕ → ℕ} {u : ℕ}
    (estimate : Chart R m u (Y+T-2*i) l)
    (sz : ∀ n ∈ S, n ≤ R^(Y+T)) (ok : ¬(q:ℤ) ∣ (a:ℤ)-b)
    (hit : ∀ n ∈ S, Joint T Y R n a b q (v n))
    (lev : ∀ n ∈ S, Zone T Y R m i q (v n))
    (same : ∀ n ∈ S, v n/R^u = w) : S.card ≤ R^(l+2) := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let U := R^u
  let x (n) : ℤ := ↑(v n%U)
  let y (n) : ℤ := ↑((n-b)/(v n)^2:ℕ)
  let o : ℤ := ↑(U*w)
  have rp := s.one
  have up : 0 < U := by unfold U;positivity
  have e (n) (hn : n ∈ S) : o+x n = v n := by
    unfold o x U
    rw [← Int.natCast_add,← same n hn,add_comm,Nat.mod_add_div]
  have mod (n) (hn : n ∈ S) : (↑(q^2:ℕ):ℤ) ∣ (o+x n)^2*y n-((a:ℤ)-b) := by
    have t := hit n hn
    rw [e n hn,show y n = ↑((n-b)/(v n)^2:ℕ) from rfl,
      int_factor t.right.toWitness t.right.lt,sub_sub_sub_cancel_right]
    exact Nat.modEq_iff_dvd.mp t.left.hit
  apply estimate (hit g hg).left.prime (lev g hg).ql ok (x:=x) (y:=y) _ _ _ mod
  · intro n _
    exact ⟨by unfold x;positivity,by rw [show x n = ↑(v n%U) from rfl,Int.natAbs_natCast];exact (Nat.mod_lt _ up).le⟩
  · intro n hn
    have t := (hit n hn).right
    have p := t.prime.pos
    rw [show y n = ↑((n-b)/(v n)^2:ℕ) from rfl,Int.natAbs_natCast]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (v n)^2 by positivity)
    rw [t.factor t.lt]
    apply le_trans (b:=R^(Y+T)) ((Nat.sub_le ..).trans (sz n hn))
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (lev n hn).rl 2))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  intro n hn n' hn' eq
  have wq : v n = v n' := by
    have z := e n hn
    rw [eq,e n' hn'] at z
    exact Int.ofNat_inj.mp z.symm
  have t := hit n hn
  rw [wq] at t
  exact t.same s (hit n' hn') (sz n hn) (sz n' hn')

theorem flat (s : Grid T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T)) {x y : ℕ → ℕ}
    (hit : ∀ n ∈ S, Joint T Y R n a b (x n) (y n))
    (mx : ∀ n ∈ S, (x n,y n) ∈ A ×ˢ P) : S.card ≤ A.card*P.card := by
  have g : Set.InjOn (fun n => (x n,y n)) ↑S := by
    intro n hn n' hn' e
    obtain ⟨ex,ey⟩ := Prod.mk.inj e
    have w := hit n hn
    rw [ex,ey] at w
    exact w.same s (hit n' hn') (sz n hn) (sz n' hn')
  rw [← card_product,← card_image_of_injOn g]
  exact card_le_card (image_subset_iff.mpr mx)

end
end PairBound.Law.Far
