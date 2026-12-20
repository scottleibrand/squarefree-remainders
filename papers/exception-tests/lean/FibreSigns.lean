import FibreSquare
import PairTau

/-! For a fixed cofactor, group the square roots by a divisor of the modulus. Within a group the doubled roots are congruent, including at even moduli. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma complement (mp : 0 < m) (le : b ≤ d)
    (eq : b^2 ≡ d^2 [MOD m]) :
    m / m.gcd (d-b) ∣ d+b := by
  have z := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le 2)).mp eq
  rw [Nat.sq_sub_sq] at z
  have p := Nat.gcd_pos_of_pos_left (d-b) mp
  apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left p
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact z

lemma cross (mp : 0 < m) (le : b ≤ j) (eq : b^2 ≡ j^2 [MOD m])
    (same : m.gcd (d-b) = m.gcd (j-b)) : (d-b)*(j+b) ≡ 0 [MOD m] := by
  have h := complement mp le eq
  rw [← same] at h
  have v := Nat.mul_dvd_mul (Nat.gcd_dvd_right m (d-b)) h
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at v
  exact Nat.modEq_zero_iff_dvd.mpr v

lemma same_sign (mp : 0 < m) (co : b.Coprime m)
    (ld : b ≤ d) (lj : b ≤ j) (ed : b^2 ≡ d^2 [MOD m]) (ej : b^2 ≡ j^2 [MOD m])
    (same : m.gcd (d-b) = m.gcd (j-b)) : 2*d ≡ 2*j [MOD m] := by
  have e : (d-b)*(j+b)+b*(2*j) = (j-b)*(d+b)+b*(2*d) := by
    obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le ld
    obtain ⟨s,ss⟩ := Nat.exists_eq_add_of_le lj
    rw [rr,ss,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  have l := (cross mp lj ej same).add_right (b*(2*j))
  have r := (cross mp ld ed same.symm).add_right (b*(2*d))
  rw [e,zero_add] at l
  rw [zero_add] at r
  exact Nat.ModEq.cancel_left_of_coprime co.symm (r.symm.trans l)

lemma group_bound (mp : 0 < m) (hX : X.sqrt ≤ 8*m)
    (rng : ∀ n ∈ A, 0 < n ∧ n ≤ X.sqrt)
    (rel : ∀ n ∈ A, ∀ d ∈ A, 2*n ≡ 2*d [MOD m]) : (A.card:ℝ) ≤ 17 := by
  by_cases ne : A.Nonempty
  · obtain ⟨d,hd⟩ := ne
    have sub : A.image (fun n => 2*n) ⊆ line (2*X.sqrt) m (2*d) := by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      obtain ⟨p,l⟩ := rng _ hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,rel _ hn _ hd⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ (fun x y e => by omega)] at c
    apply (Nat.cast_le.mpr c).trans
    apply (line_bounds _ _ mp).2.trans
    have lim : ((2*X.sqrt:ℕ):ℝ)/(m:ℝ) ≤ 16 :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (show 2*X.sqrt ≤ 16*m by omega))
    linarith
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem root_count (mp : 0 < m) (hX : X.sqrt ≤ 8*m) (co : a.Coprime m)
    (rng : ∀ n ∈ A, 0 < n ∧ n ≤ X.sqrt)
    (rel : ∀ n ∈ A, k*n^2 ≡ a [MOD m]) : (A.card:ℝ) ≤ 17*m.divisors.card := by
  by_cases ne : A.Nonempty
  · let b := A.min' ne
    have hb : b ∈ A := min'_mem A ne
    have u := unit_mod (rel b hb) co
    have cb : b.Coprime m := u.of_dvd_left
      (dvd_trans (dvd_pow_self b (by decide : 2 ≠ 0)) (dvd_mul_left ..))
    have ck : k.Coprime m := u.of_dvd_left (dvd_mul_right ..)
    have eq (n) (hn : n ∈ A) : b^2 ≡ n^2 [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime ck.symm ((rel _ hb).trans (rel _ hn).symm)
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply union m.divisors (fun i n => m.gcd (n-b) = i) _ (fun n _ =>
      ⟨_,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,mp.ne'⟩,rfl⟩)
    intro i _ B sub sign
    apply group_bound mp hX (fun n hn => rng n (sub hn))
    intro n hn d hd
    exact same_sign mp cb (min'_le _ _ (sub hn)) (min'_le _ _ (sub hd))
      (eq _ (sub hn)) (eq _ (sub hd)) ((sign n hn).trans (sign d hd).symm)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  positivity

end
end ShiftGap.Price.Fibre
