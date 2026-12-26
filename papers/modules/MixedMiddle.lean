import MixedBins
import TwinMiddle

/-! Complete two-dimensional bound, given numerical inequalities only.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K : ℤ} {A N G : ℕ}
variable {W U V L : ℕ}

structure Costs (R Z D E X A N G M W U V L : ℕ) : Prop extends Split R D E X A N G M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*X^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  bins : R^14*(M*R+N) ≤ L
  mode : short4 R D E X M ∨ (short6 R X M ∧
    R^14*W^3*X ≤ V^2*(D*E) ∧ price R D E V (R*(2*W+1)) ≤ L^2)

theorem middle (b : BudgetAt R J Z Y X) (a : Data p S X J Z Y h)
    (div : (G:ℤ) ∣ h) (hr : h.natAbs ≤ R*G) (un : ∀ i ∈ S, UnitPair N (p i))
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Costs R Z D E X A N G M W U V L) :
    S.card ≤ 3*L := by
  have xp : 0 < X := (Int.natAbs_pos.mpr a.hn).trans_le a.hr
  let P (i) := Bad (p i) D E R U (intercept3 h)
  have bad3 : (S.filter P).card ≤ L := by
    have uz : U ≤ Z :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*X^2)).trans c.cap3
    apply bad_cost (tt:=intercept3 h) b.toLimits a.one ar c.cap uz _ c.sum3
    intro m hm
    have pm : 0 < m := (mem_Icc.mp hm).1
    have hh : 0 < h.natAbs := Int.natAbs_pos.mpr a.hn
    exact (signed_card _).trans (Nat.mul_le_mul_left _ (b.tau _ (by positivity)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left a.hr _))
        (mem_Icc.mp hm).2).trans c.cap3)))
  let T := S.filter (fun i => ¬P i)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have good (i) (hi : i ∈ T) : clean3 (p i) D E R U h := (mem_filter.mp hi).2
  suffices w : T.card ≤ 2*L by
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact (Nat.add_le_add bad3 w).trans_eq (by omega)
  rcases c.mode with z|⟨z,u,pr⟩
  · have e := binned (V:=V) b d (fun i hi => ar i (sub hi)) c.toSplit div hr (fun i hi => un i (sub hi)) good (.inl z)
    exact (e.trans c.bins).trans (by omega)
  let Q (i) := Bad (p i) D E R V (intercept N W)
  have bad4 : (T.filter Q).card ≤ L := by
    apply bad_cost (tt:=intercept N W) b.toLimits d.one (fun i hi => ar i (sub hi))
      c.cap c.cap4 _ pr
    intro m _
    have nx : N ≤ X := (Nat.le_of_dvd c.gp c.div).trans
      ((Nat.le_mul_of_pos_right _ c.ap).trans c.low)
    exact intercept_card (b.tau _ c.np.ne' (nx.trans b.max_shift))
  let A := T.filter (fun i => ¬Q i)
  have asub : A ⊆ T := filter_subset ..
  have ok : A.card ≤ L :=
    (binned b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toSplit
      div hr (fun i hi => un i (sub (asub hi))) (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Mixed
