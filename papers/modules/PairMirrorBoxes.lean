import PairMirrorSmall
import PairMirrorLarge

/-! For each dyadic box the same bound is uniform over target m.
The powers 5/8 and 3/8 are not altered by the reflection. -/
namespace PairMirror
open Finset Filter Real PairSieve PairDyad
open scoped Classical
noncomputable section
variable {X m : ℕ} {S : Finset (ℕ × ℕ)} {C δ : ℝ}

def Box (C δ : ℝ) (X : ℕ) :=
  ∀ U V : ℕ, 0 < V → V ≤ U → (X:ℝ)^(5/8:ℝ) < 4*U*V →
    (U:ℝ) ≤ (X:ℝ)^(1-(5/8:ℝ)) →
    ∀ m : ℕ, 0 < m → m ≤ X → ∀ S : Finset (ℕ × ℕ),
    (∀ p ∈ S, Row X U V m p.1 p.2) → (S.card:ℝ) ≤ C*(X:ℝ)^(5/8+δ)

theorem boxes (completion : Completion) (dp : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Box C δ X := by
  obtain ⟨A,ap,off⟩ := completion
  have wide : ∀ᶠ X : ℕ in atTop, 64 ≤ (X:ℝ)^(1/30:ℝ) :=
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/30 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop _)
  refine ⟨512+8*(12+262*A),by positivity,?_⟩
  filter_upwards [ready (show 0 < δ/7 by positivity),wide] with X hx big
  intro U V vp vu prod top m mp mx T valid
  have xl := hx.1.large
  have xs : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have xp : (0:ℝ) < X := zero_lt_one.trans_le xs
  rcases le_or_gt (V:ℝ) ((X:ℝ)^(5/8-3/10:ℝ)) with vm|vm
  · exact (small xs vp vu big prod top vm valid).trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (rpow_le_rpow_of_exponent_le xs (le_add_of_nonneg_right dp.le))
        (by positivity) (by positivity))
  apply (PairMirror.large (A:=A) off ap hx.1 (dimensions hx.2 vp vu top vm)
    vu mp mx valid).trans
  rw [scale_pow, ← rpow_mul_natCast xp.le, mul_assoc _ ((X:ℝ)^_), ← rpow_add xp]
  push_cast
  rw [show (25:ℝ)/40+δ/7*7 = 5/8+δ by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

private theorem at_bin (cp : 0 < C) (box : Box C δ X) (mp : 0 < m) (mx : m ≤ X)
    (ad : ∀ p ∈ S, Candidate X m p) (ok : ∀ p ∈ S, ¬p.2 ∣ m) (b : ℕ × ℕ) :
    ((S.filter (fun p => bin p=b)).card:ℝ) ≤ C*(X:ℝ)^(5/8+δ) := by
  let B := S.filter (fun p => bin p=b)
  have valid : ∀ p ∈ B, Row X (2^b.1) (2^b.2) m p.1 p.2 := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    rw [← hb]
    exact PairMirror.fits mx (ad p h) (ok p h)
  change (B.card:ℝ) ≤ _
  rcases B.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨pm,bp⟩ := mem_filter.mp hp
  have a := ad p pm
  have ij : b.2 ≤ b.1 := by
    rw [← bp]
    exact Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right a.ord.le 1)
  obtain ⟨ul,uh⟩ := mem_Ioc.mp (valid p hp).boxU
  have vh := (mem_Ioc.mp (valid p hp).boxV).2
  refine box _ _ (by positivity) (Nat.pow_le_pow_right (by decide) ij) ?_
    ((Nat.cast_le.mpr ul.le).trans a.top) m mp mx B valid
  apply a.prod.trans_le
  have bound : p.2*p.1 ≤ 4*2^b.1*2^b.2 := (Nat.mul_le_mul vh uh).trans_eq (by ring)
  exact_mod_cast bound

theorem clean_pairs (cp : 0 < C) (box : Box C δ X) (mp : 0 < m) (mx : m ≤ X)
    (ad : ∀ p ∈ S, Candidate X m p) (ok : ∀ p ∈ S, ¬p.2 ∣ m) :
    (S.card:ℝ) ≤ (levels X:ℝ)^2 * (C*(X:ℝ)^(5/8+δ)) := by
  let B := range (levels X) ×ˢ range (levels X)
  have maps : Set.MapsTo bin S B := by
    intro p hp
    obtain ⟨_,a⟩ := differences mx (ad _ hp)
    exact bins a
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  apply le_trans (sum_le_sum (s:=B) (fun b _ => at_bin cp box mp mx ad ok b))
  simp only [sum_const,nsmul_eq_mul,B,card_product,card_range,Nat.cast_mul,sq]
  exact le_rfl

#print axioms PairMirror.clean_pairs
end
end PairMirror
