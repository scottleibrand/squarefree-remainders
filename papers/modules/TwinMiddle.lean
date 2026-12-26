import TwinBins

/-! Complete two-dimensional bound, given numerical inequalities only.
The cubic exceptional set is included also for a reduced quadratic graph. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {W U V L : ℕ}

def price (R D E U C : ℕ) := U*(4*R^2*D*E*R)*((2*R)^2*C)^2

structure Costs (R Z D E X M W U V L : ℕ) : Prop extends Partition R D E X M W U where
  cap : 4*R^2*D*E ≤ Z
  cap3 : 2*R^2*U ≤ Z
  cap4 : V ≤ Z
  sum3 : price R D E U (2*R) ≤ L^2
  bins : R^14*(M*R+1) ≤ L
  mode : short4 R D E X M ∨ (short6 R X M ∧
    (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ price R D E V (2*W+1) ≤ L^2)

lemma bad_cost {C : ℕ} {tt : ℕ → Finset ℤ} (b : Limits R J Z)
    (inj : Set.InjOn (xy ∘ p) ↑S) (ar : ∀ i ∈ S, Range D E R X (p i))
    (ca : 4*R^2*D*E ≤ Z) (cu : U ≤ Z)
    (size : ∀ m ∈ Icc 1 U, (tt m).card ≤ C) (pr : price R D E U C ≤ L^2) :
    (S.filter (fun i => Bad (p i) D E R U tt)).card ≤ L := by
  let T := S.filter (fun i => Bad (p i) D E R U tt)
  have sub : T ⊆ S := filter_subset ..
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_trans _ pr
  exact bad_sum (p:=p) (S:=T) (tt:=tt) (fun _ u _ v => inj (sub u) (sub v))
    (fun i hi => ar i (sub hi)) (fun _ h => (mem_filter.mp h).2)
    (fun m nz le => b.tau m nz (le.trans cu)) (fun m nz le => b.tau m nz (le.trans ca)) size

theorem middle (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (c : Costs R Z D E X M W U V L) :
    S.card ≤ 3*L := by
  let P (i) := Bad (p i) D E R U (intercept3 h)
  have bad3 : (S.filter P).card ≤ L := by
    have uz : U ≤ Z :=
      (Nat.le_mul_of_pos_left _ (by have := b.large; positivity : 0 < 2*R^2)).trans c.cap3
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
  · have e := binned (V:=V) b d (fun i hi => ar i (sub hi)) c.toPartition good (.inl z)
    exact (e.trans c.bins).trans (by omega)
  let Q (i) := Bad (p i) D E R V (intercept4 W)
  have bad4 : (T.filter Q).card ≤ L := by
    apply bad_cost (tt:=intercept4 W) b.toLimits d.one (fun i hi => ar i (sub hi))
      c.cap c.cap4 _ pr
    intro m _
    rw [intercept4,Int.card_Icc];omega
  let A := T.filter (fun i => ¬Q i)
  have asub : A ⊆ T := filter_subset ..
  have ok : A.card ≤ L :=
    (binned b (d.sub asub) (fun i hi => ar i (sub (asub hi))) c.toPartition
      (fun i hi => good i (asub hi)) (.inr ⟨z,u,fun _ h => (mem_filter.mp h).2⟩)).trans c.bins
  rw [← card_filter_add_card_filter_not (s:=T) Q,two_mul]
  exact Nat.add_le_add bad4 ok

end PairBound.Twins
