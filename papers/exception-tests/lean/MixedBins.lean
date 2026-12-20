import MixedDivide
import TwinBins

/-! A pair of slope indices gives a single bin in the product
of the real interval and the residue ring. -/
namespace PairBound.Mixed
open Twins Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z A W N G U V : ℕ} {h : ℤ}

structure Split (R D E X A N G M W U : ℕ) : Prop where
  dp : 0 < D
  ep : 0 < E
  ap : 0 < A
  np : 0 < N
  gp : 0 < G
  prod : A*N = M
  div : N ∣ G
  sqr : G ∣ N^2
  low : G*A ≤ X
  high : X ≤ G*A^2
  size : 2*R^2*(D*E) ≤ M*W
  td : 4*W ≤ D
  te : 4*W ≤ E
  cubic : (R^12*W^3*X)^2 ≤ (U*(D*E))^3

def clean (x : Point) (D E R V N W : ℕ) := ¬Bad x D E R V (intercept N W)

theorem binned (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Split R D E X A N G M W U)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : short4 R D E X M ∨
      (short6 R X M ∧ R^14*W^3*X ≤ V^2*(D*E) ∧ ∀ i ∈ S, clean (p i) D E R V N W)) :
    S.card ≤ R^14*(M*R+N) := by
  have z (i) (hi : i ∈ S) := local_center l.np (un i hi)
  choose! idx cnt dv using z
  let key (i) := (cell D E A (p i),idx i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have bp : 16 ≤ R := le_trans (by decide) b.large
  have n (i) (hi : i ∈ S) := narrow (ar i hi) rp (Nat.mul_pos l.dp l.ep)
    l.low l.high (a.eq i hi) hr
  have m (i) (hi : i ∈ S) : key i ∈ range (A*R+1) ×ˢ range N := by
    have e := (n i hi).l
    rw [Int.natAbs_natCast] at e
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (cnt i hi)⟩
  apply (card_le_mul_card_image_of_maps_to m (R^14) ?_).trans_eq
  · rw [card_product,card_range,card_range,← l.prod];ring
  rintro ⟨c,f⟩ _
  let T := S.filter (fun i => key i = (c,f))
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have eq (i) (hi : i ∈ T) : cell D E A (p i) = c ∧ idx i = f :=
    Prod.mk.inj (mem_filter.mp hi).2
  have nr (i) (hi : i ∈ T) : Narrow G R X (D*E) A c (rescale D E A (p i)) := by
    rw [← (eq i hi).1]
    exact n i (sub hi)
  have nt (i) (hi : i ∈ T) : Pad G N f (p i) := by
    rw [← (eq i hi).2]
    exact pad l.div l.sqr (d.eq i hi) div (un i (sub hi)) (dv i (sub hi))
  have sw : 2*R^2*(D*E) ≤ A*(N*W) := by rw [← mul_assoc A,l.prod];exact l.size
  have close : Close p T D E R X W N :=
    ⟨d.one,fun i hi => ar i (sub hi),l.np,fun i hi => un i (sub hi),
      fun i hi j hj => pad_cross (nt i hi) (nt j hj),
      fun i hi j hj => close_cross (nr i hi) (nr j hj) sw l.ap,l.td,l.te⟩
  have reg := prune3 close a.hn bp l.dp l.ep d.eq l.cubic (fun i hi => good i (sub hi))
  rw [← l.prod] at mode
  rcases mode with u|⟨u,cost,g⟩
  · exact (linear_count b d reg (singular4 nr nt l.gp l.ap u)).trans
      (Nat.pow_le_pow_right rp (by decide))
  exact quadratic_count b d reg (prune4 close a.hn bp l.dp l.ep d.eq cost (fun i hi => g i (sub hi)))
    (singular6 nr nt l.gp l.ap u)

end PairBound.Mixed
