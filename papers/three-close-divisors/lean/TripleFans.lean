import TripleSlab
import TripleCollision
namespace TripleCount
open Finset Real TripleEntropy
open scoped Classical
noncomputable section

lemma chargeUnion {α β : Type} {U : Finset α} {f : α → Finset β} {b : α → ℝ}
    (h : ∀ a ∈ U, ((f a).card:ℝ) ≤ b a) :
    ((U.biUnion f).card:ℝ) ≤ ∑ a ∈ U, b a := by
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s:=U) (t:=f))

lemma chargeFlat {α β : Type} {U : Finset α} {f : α → Finset β} {b : ℝ}
    (h : ∀ a ∈ U, ((f a).card:ℝ) ≤ b) : ((U.biUnion f).card:ℝ) ≤ U.card*b := by
  simpa using chargeUnion (U:=U) (f:=f) (b:=fun _ => b) h

def signs (D : Tiles) := rows D (fun _ => ({-1,1} : Finset ℤ))
def compatible (z : ℤ) : Finset ℤ :=
  if z = 0 then {-1,0,1} else if z = 1 then {-1,0} else {0,1}
def fans (R : Tiles) (s : Code) := rows R (fun i => compatible (s i))

lemma sign_iff {D : Tiles} {s : Code} (hs : s ∈ signs D) (i : ℕ) : s i ≠ 0 ↔ i ∈ D := by
  have a := rowSpec.mp hs
  constructor
  · intro ne
    exact by_contra fun h => ne (a.2 i h)
  · intro hi
    have z : s i ∈ ({-1,1} : Finset ℤ) := a.1 i hi
    simp at z
    omega

lemma fanCard {s : Code} {D R : Tiles} (hs : s ∈ signs D) (sub : D ⊆ R) :
    (fans R s).card = 2^D.card * 3^(R.card-D.card) := by
  rw [fans,rowCard]
  have c : (∏ i ∈ R, (compatible (s i)).card) =
      ∏ i ∈ R, if i ∈ D then (2:ℕ) else 3 := by
    apply prod_congr rfl
    intro i _
    by_cases e : i ∈ D
    · simp only [ite_eq_left e,compatible,ite_eq_right ((sign_iff hs i).mpr e)]
      split <;> decide
    · have z : s i = 0 := (rowSpec.mp hs).2 i e
      rw [ite_eq_right e,z];decide
  have a : R.filter (· ∈ D) = D := by ext; simp; exact fun h => sub h
  have b : R.filter (· ∉ D) = R \ D := by ext;simp
  rw [c,prod_ite,a,b,prod_const,prod_const,card_sdiff_of_subset sub]

variable {S : Tiles} {M : ℕ → Tiles} {l w : ℝ} {q : ℕ → ℝ}
def nextHit (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) (s : Code) (j : ℕ) :=
  ((fans (pref S j) s).filter fun d => d j ≠ 0).biUnion
    fun d => (cut S M l w s).filter (slab S l w d)

def follow (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) (i : ℕ) (s : Code) :=
  (S.filter (i < ·)).biUnion (nextHit S M l w s)

theorem followBound (p : Panel S M l w q) {i k : ℕ} (hi : i ∈ S)
    (tail : ∑ j ∈ S, 3^(pref S j).card*q j ≤ exp (log (3/2)*k))
    {D : Tiles} (sub : D ⊆ pref S i) (mem : i ∈ D) {s : Code} (hs : s ∈ signs D) :
    ((follow S M l w i s).card:ℝ) ≤ (rows S M).card * q i *
      min 1 (exp (log (3/2)*((k:ℝ)-D.card))) := by
  have si := (sign_iff hs i).mpr mem
  have hi0 := p.nonneg i hi
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  apply le_min
  · refine le_trans ?_ (cutCost p hi si)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    obtain ⟨d,_,e⟩ := mem_biUnion.mp h
    exact (mem_filter.mp e).1
  have sm := (sum_le_sum_of_subset_of_nonneg (filter_subset (i < ·) S)
    (fun j hj _ => mul_nonneg (by positivity) (p.nonneg j hj))).trans tail
  rw [mul_sub,exp_sub,div_eq_inv_mul,←exp_neg,←neg_mul,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sm (by positivity :
    0 ≤ (rows S M).card * q i * exp (-(log (3/2))*D.card)))
  rw [mul_sum]
  refine chargeUnion ?_
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  have small : D ⊆ pref S j := fun t h =>
    mem_filter.mpr ⟨(mem_filter.mp (sub h)).1,(mem_filter.mp (sub h)).2.trans b.le⟩
  have sj : s j = 0 := (rowSpec.mp hs).2 j fun h => b.not_ge (mem_filter.mp (sub h)).2
  have hq := p.nonneg j a
  unfold nextHit
  refine (chargeFlat (fun d hd => twoCuts p hi a si sj (mem_filter.mp hd).2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)).trans_eq ?_
  rw [fanCard hs small]
  push_cast
  rw [extendCount (card_le_card small)]
  ring
end
end TripleCount
#print axioms TripleCount.followBound

namespace TripleCount
open Finset Real TripleEntropy
open scoped Classical
noncomputable section

def perSlot (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) (i : ℕ) :=
  ((pref S i).powerset.filter fun D => i ∈ D).biUnion fun D =>
    (signs D).biUnion (follow S M l w i)

def detected (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) :=
  S.biUnion (perSlot S M l w)

theorem detectionCost {S : Tiles} {M : ℕ → Tiles} {l w : ℝ} {q : ℕ → ℝ}
    (p : Panel S M l w q) {k : ℕ}
    (tail : ∑ j ∈ S, 3^(pref S j).card*q j ≤ exp (log (3/2)*k)) :
    ((detected S M l w).card:ℝ) ≤ (rows S M).card * ∑ i ∈ S, q i * capped (pref S i).card k := by
  rw [mul_sum]
  refine chargeUnion fun i hi => ?_
  let r (j : ℕ) := (2:ℝ)^j * min 1 (exp (log (3/2)*((k:ℝ)-j)))
  have agg : capped (pref S i).card k = ∑ D ∈ (pref S i).powerset, r D.card := by
    rw [sum_powerset_apply_card r,capped]
    refine sum_congr rfl fun j _ => ?_
    unfold r;rw [nsmul_eq_mul,term,words,mul_assoc]
  have hq := p.nonneg i hi
  rw [agg,←mul_assoc,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun D => i ∈ D)
    (pref S i).powerset) (fun D _ _ => by unfold r; positivity))
  refine chargeUnion fun D hD => ?_
  obtain ⟨a,b⟩ := mem_filter.mp hD
  refine (chargeFlat (fun s hs => followBound p hi tail (mem_powerset.mp a) b hs)).trans_eq ?_
  have cnt : (signs D).card = 2^D.card := by
    rw [signs,rowCard,prod_const]
    congr 1
  unfold r;rw [cnt];push_cast;ring

end
end TripleCount
#print axioms TripleCount.detectionCost
