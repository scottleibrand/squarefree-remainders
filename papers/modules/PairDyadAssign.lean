import PairBoxStatement
import Mathlib.Tactic.Choose

/-! Assign each represented integer one ordered pair of prime
roots. Its product of squared moduli is greater than X, so this
choice is injective, even when many pairs could witness one n. -/
namespace PairDyad
open Finset Real PairInput
open scoped Classical
noncomputable section

structure Admissible (β : ℝ) (X : ℕ) (t : ℤ) (p : ℕ × ℕ) : Prop where
  up : p.1.Prime
  vp : p.2.Prime
  ord : p.2 < p.1
  top : (p.1:ℝ) ≤ (X:ℝ)^(1-β)
  prod : (X:ℝ)^β < (p.2:ℝ)*p.1
  coeff : ∃ h j : ℕ, 0 < h ∧ 0 < j ∧ p.1^2*h ≤ X ∧ p.2^2*j ≤ X ∧
    (p.1:ℤ)^2*h-(p.2:ℤ)^2*j=t

variable {β : ℝ} {X a b n m : ℕ} {S : Finset ℕ} {p : ℕ × ℕ} {t : ℤ}

theorem admit (h : represented β X a b n) :
    ∃ p : ℕ × ℕ, Admissible β X ((a:ℤ)-b) p ∧ a ≡ n [MOD p.2^2] ∧ b ≡ n [MOD p.1^2] := by
  obtain ⟨nx,an,bn,v,u,vp,up,ord,top,prod,vd,ud⟩ := h
  refine ⟨(u,v),⟨up,vp,ord,top,prod,?_⟩,(Nat.modEq_iff_dvd' an.le).mpr vd,
    (Nat.modEq_iff_dvd' bn.le).mpr ud⟩
  obtain ⟨h,he⟩ := ud
  obtain ⟨j,je⟩ := vd
  have hp : 0 < h := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero] at he
    omega
  have jp : 0 < j := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero] at je
    omega
  refine ⟨h,j,hp,jp,he.symm.trans_le (by omega),je.symm.trans_le (by omega),?_⟩
  change (u:ℤ)^2*h-(v:ℤ)^2*j=(a:ℤ)-b
  rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,← he,← je]
  omega

theorem high (xp : 1 ≤ X) (lo : 1/2 ≤ β) (ad : Admissible β X t p) :
    X < p.2^2*p.1^2 := by
  have ge : (1:ℝ) ≤ X := by exact_mod_cast xp
  have h : (X:ℝ) < (p.2:ℝ)^2*(p.1:ℝ)^2 := by
    calc
      _ = (X:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (X:ℝ)^(β*((2:ℕ):ℝ)) :=
        rpow_le_rpow_of_exponent_le ge (by push_cast; linarith)
      _ = ((X:ℝ)^β)^2 := rpow_mul_natCast (by positivity) _ _
      _ < ((p.2:ℝ)*p.1)^2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr ad.prod
      _ = _ := mul_pow _ _ _
  exact_mod_cast h

theorem unique (xp : 1 ≤ X) (lo : 1/2 ≤ β) (ad : Admissible β X t p)
    (nx : n ≤ X) (mx : m ≤ X) (nn : a ≡ n [MOD p.2^2] ∧ b ≡ n [MOD p.1^2])
    (mm : a ≡ m [MOD p.2^2] ∧ b ≡ m [MOD p.1^2]) : n=m := by
  have co := (((Nat.coprime_primes ad.vp ad.up).mpr ad.ord.ne).pow_left 2).pow_right 2
  have e := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨nn.1.symm.trans mm.1,nn.2.symm.trans mm.2⟩
  exact e.eq_of_lt_of_lt (nx.trans_lt (high xp lo ad)) (mx.trans_lt (high xp lo ad))

theorem assign (xp : 1 ≤ X) (lo : 1/2 ≤ β)
    (h : ∀ n ∈ S, represented β X a b n) :
    ∃ A : Finset (ℕ × ℕ), A.card = S.card ∧ ∀ p ∈ A, Admissible β X ((a:ℤ)-b) p := by
  choose! f hf using fun n hn => admit (h n hn)
  refine ⟨S.image f, card_image_iff.mpr ?_, ?_⟩
  · intro n hn m hm e
    have mm := (hf m hm).2
    rw [← e] at mm
    exact unique xp lo (hf n hn).1 (h n hn).1 (h m hm).1 (hf n hn).2 mm
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact (hf n hn).1

end
end PairDyad
