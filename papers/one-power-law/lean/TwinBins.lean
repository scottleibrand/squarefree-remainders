import TwinDivide

/-! Determinant bounds after removal of the exceptional lines. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {W U V : ℕ}

structure Partition (R D E X M W U : ℕ) : Prop where
  hp : 0 < D*E
  mp : 0 < M
  low : M ≤ X
  high : X ≤ M^2
  size : 2*R^2*(D*E) ≤ M*W
  td : 4*W ≤ D
  te : 4*W ≤ E
  cubic : W^6*X^2 ≤ U^3*(D*E)^3

def short4 (R D E X M : ℕ) := 192*R^7*X^3 < (D*E)^2*M^3
def short6 (R X M : ℕ) := 5760*R^12*X^4 < M^7

def clean3 (x : Point) (D E R U : ℕ) (h : ℤ) := ¬Bad x D E R U (intercept3 h)
def clean4 (x : Point) (D E R V W : ℕ) := ¬Bad x D E R V (intercept4 W)

theorem binned (b : Budget R J Z Y) (a : Data p S R J Z Y h)
    (ar : ∀ i ∈ S, Range D E R X (p i)) (l : Partition R D E X M W U)
    (good : ∀ i ∈ S, clean3 (p i) D E R U h)
    (mode : short4 R D E X M ∨
      (short6 R X M ∧ (2*R^2*W^3*X)^2 ≤ V^4*(D*E)^2 ∧ ∀ i ∈ S, clean4 (p i) D E R V W)) :
    S.card ≤ R^14*(M*R+1) := by
  let key (i) := cell D E M (p i)
  have rp : 0 < R := lt_of_lt_of_le (by decide) b.large
  have n (i) (hi : i ∈ S) := narrow (ar i hi) rp l.hp l.low l.high (a.eq i hi) a.hr
  have m (i) (hi : i ∈ S) : key i ∈ range (M*R+1) := by
    apply mem_range.mpr
    have z := (n i hi).l
    rw [Int.natAbs_natCast] at z
    exact Nat.lt_succ_of_le z
  apply (card_le_mul_card_image_of_maps_to m (R^14) ?_).trans
  · rw [card_range]
  intro c _
  let T := S.filter (fun i => key i = c)
  have sub : T ⊆ S := filter_subset ..
  have d := a.sub sub
  have nr (i) (hi : i ∈ T) : Narrow R X (D*E) M c (rescale D E M (p i)) := by
    rw [← show key i = c from (mem_filter.mp hi).2]
    exact n i (sub hi)
  have close : Close p T D E R X W :=
    ⟨d.one,fun i hi => ar i (sub hi),fun i hi j hj =>
      close_cross (nr i hi) (nr j hj) l.size l.mp,l.td,l.te⟩
  have reg := prune3 close a.hn d.eq l.cubic (fun i hi => good i (sub hi))
  rcases mode with u|⟨u,cost,g⟩
  · exact (linear_count b d reg (singular4 nr u)).trans (Nat.pow_le_pow_right rp (by decide))
  exact quadratic_count b d reg (prune4 close a.hn d.eq cost (fun i hi => g i (sub hi)))
    (singular6 nr u)

end PairBound.Twins
