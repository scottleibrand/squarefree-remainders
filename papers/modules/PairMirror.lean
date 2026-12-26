import PairMirrorBoxes

/-! Large prime-square pairs in a representation m=n+(m−n). Only
the smaller root dividing m needs to be set aside. To treat the
opposite ordering, reflect n on just the remaining summands. -/
namespace PairMirror
open Finset Filter Real PairDyad
open scoped Classical
noncomputable section

private theorem exceptions {X m : ℕ} {S : Finset (ℕ × ℕ)}
    (mp : 0 < m) (mx : m ≤ X)
    (ad : ∀ p ∈ S, Candidate X m p) (bad : ∀ p ∈ S, p.2 ∣ m) :
    (S.card:ℝ) ≤ 2*levels X*(X:ℝ)^(1-(5/8:ℝ)) := by
  let M := ⌊(X:ℝ)^(1-(5/8:ℝ))⌋₊
  have sub : S ⊆ Icc 1 M ×ˢ m.primeFactors := by
    intro p hp
    have a := ad p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨a.up.pos,Nat.le_floor a.top⟩,
      Nat.mem_primeFactors.mpr ⟨a.vp,bad p hp,mp.ne'⟩⟩
  have k : m.primeFactors.card ≤ levels X := by
    simpa using factor_count (t := (m:ℤ)) (X := X) (by omega) (by simpa)
  have h : S.card ≤ 2*levels X*M := by
    apply (card_le_card sub).trans
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,mul_comm M]
    exact Nat.mul_le_mul_right M (by omega)
  apply (Nat.cast_le (α:=ℝ) |>.mpr h).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)

theorem positive (completion : PairSieve.Completion) : Positive := by
  intro δ dp
  obtain ⟨C,cp,ev⟩ := boxes completion (show 0 < δ/2 by positivity)
  have hp := cost_pos (show 0 < δ/4 by positivity)
  refine ⟨(C+2)*(cost (δ/4))^2,by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with X box xp
  intro m mx S hit
  rcases S.eq_empty_or_nonempty with e|⟨n,hn⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  have mp := (hit n hn).1.trans (hit n hn).2.1
  obtain ⟨A,sz,ad⟩ := PairMirror.assign mx xp hit
  let good := fun p : ℕ × ℕ => ¬ p.2 ∣ m
  have main := clean_pairs (S:=A.filter good) cp box mp mx
    (fun p h => ad p (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have rest := exceptions (S:=A.filter (fun p => ¬ good p)) mp mx
    (fun p h => ad p (mem_filter.mp h).1) (fun _ h => not_not.mp (mem_filter.mp h).2)
  rw [← sz,← card_filter_add_card_filter_not good,Nat.cast_add]
  exact (add_le_add main rest).trans (PairDyad.combine xp cp (by norm_num) dp)

theorem reflect_order (one : Positive) : Both := by
  intro δ dp
  obtain ⟨C,cp,ev⟩ := one δ dp
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [ev] with X all
  intro m mx S hits
  let A := S.filter (hit X m)
  let B := S.filter (fun n => ¬hit X m n)
  let f := fun n : ℕ => m-n
  have a := all m mx A (fun _ h => (mem_filter.mp h).2)
  have b := all m mx (B.image f) (by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨h,k⟩ := mem_filter.mp hn
    exact (hits n h).2.2.resolve_left k)
  have size : (B.image f).card = B.card := by
    apply card_image_iff.mpr
    intro n hn k hk e
    have nl := (hits n (mem_filter.mp hn).1).2.1
    have kl := (hits k (mem_filter.mp hk).1).2.1
    unfold f at e
    omega
  rw [size] at b
  rw [← card_filter_add_card_filter_not (hit X m), Nat.cast_add, mul_assoc, two_mul]
  exact add_le_add a b

theorem both (completion : PairSieve.Completion) : Both :=
  reflect_order (positive completion)

#print axioms PairMirror.positive
#print axioms PairMirror.both
end
end PairMirror
