import PairDyadBad

/-! A prime u is placed in the unique half-open interval
(2^i, 2^(i+1)] by using the integer logarithm of u−1. -/
namespace PairDyad
open Finset Real
open scoped Classical
noncomputable section

def bin (p : ℕ × ℕ) := (Nat.log 2 (p.1-1),Nat.log 2 (p.2-1))

variable {β δ C : ℝ} {X u v : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {t : ℤ}

def Box (β δ C : ℝ) (X : ℕ) :=
  ∀ U V : ℕ, 0 < V → V ≤ U → (X:ℝ)^β < 4*U*V → (U:ℝ) ≤ (X:ℝ)^(1-β) →
    ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ X → ∀ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, PairBox.valid X U V t p.1 p.2) → (S.card:ℝ) ≤ C*(X:ℝ)^(β+δ)

theorem slot (pr : u.Prime) : 2^Nat.log 2 (u-1) < u ∧ u ≤ 2*2^Nat.log 2 (u-1) := by
  have hi := pr.two_le
  have a := Nat.pow_log_le_self 2 (by omega : u-1 ≠ 0)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u-1)
  rw [pow_succ,mul_comm] at b
  omega

theorem bins (ad : Admissible β X t p) :
    bin p ∈ range (levels X) ×ˢ range (levels X) := by
  obtain ⟨h,j,hp,jp,hx,jx,_⟩ := ad.coeff
  have ux := (Nat.le_self_pow (by decide : 2 ≠ 0) p.1).trans
    ((Nat.le_mul_of_pos_right _ hp).trans hx)
  exact mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (Nat.sub_le _ 1 |>.trans ux))),
      mem_range.mpr (Nat.lt_succ_of_le
        (Nat.log_mono_right (b:=2) (Nat.sub_le _ 1 |>.trans (ad.ord.le.trans ux))))⟩

theorem fits (ad : Admissible β X t p) (ok : clean t p) :
    PairBox.valid X (2^(bin p).1) (2^(bin p).2) t p.1 p.2 := by
  obtain ⟨a,b⟩ := slot ad.up
  obtain ⟨c,d⟩ := slot ad.vp
  obtain ⟨h,j,hp,jp,hx,jx,e⟩ := ad.coeff
  refine ⟨ad.up,ad.vp,ad.ord,a,b,c,d,ok.1,ok.2,h,j,mem_Icc.mpr ⟨hp,?_⟩,
    mem_Icc.mpr ⟨jp,?_⟩,e⟩
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a.le _)).trans hx
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c.le _)).trans jx

private theorem bucket_size (cp : 0 < C) (box : Box β δ C X) (tn : t ≠ 0)
    (tx : t.natAbs ≤ X) (ad : ∀ p ∈ S, Admissible β X t p)
    (ok : ∀ p ∈ S, clean t p) (b : ℕ × ℕ) :
    ((S.filter (fun p => bin p=b)).card:ℝ) ≤ C*(X:ℝ)^(β+δ) := by
  let B := S.filter (fun p => bin p=b)
  have valid : ∀ p ∈ B, PairBox.valid X (2^b.1) (2^b.2) t p.1 p.2 := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    rw [← hb]
    exact fits (ad p h) (ok p h)
  change (B.card:ℝ) ≤ _
  rcases B.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨pm,bp⟩ := mem_filter.mp hp
  have a := ad p pm
  have ij : b.2 ≤ b.1 := by
    rw [← bp]
    exact Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right a.ord.le 1)
  obtain ⟨_,_,_,ul,uh,_,vh,_⟩ := valid p hp
  refine box _ _ (by positivity) (Nat.pow_le_pow_right (by decide) ij) ?_
    ((Nat.cast_le.mpr ul.le).trans a.top) t tn tx B valid
  apply a.prod.trans_le
  have bound : p.2*p.1 ≤ 4*2^b.1*2^b.2 := (Nat.mul_le_mul vh uh).trans_eq (by ring)
  exact_mod_cast bound

theorem clean_count (cp : 0 < C) (box : Box β δ C X) (tn : t ≠ 0)
    (tx : t.natAbs ≤ X) (ad : ∀ p ∈ S, Admissible β X t p)
    (ok : ∀ p ∈ S, clean t p) :
    (S.card:ℝ) ≤ (levels X:ℝ)^2 * (C*(X:ℝ)^(β+δ)) := by
  let B := range (levels X) ×ˢ range (levels X)
  have maps : Set.MapsTo bin S B := fun p hp => bins (ad p hp)
  rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  apply le_trans (sum_le_sum (s:=B) (fun b _ => bucket_size cp box tn tx ad ok b))
  simp only [sum_const,nsmul_eq_mul,B,card_product,card_range,Nat.cast_mul,sq]
  exact le_rfl

end
end PairDyad
