import PairWaiting

/-! Subtract two cumulative counts without assuming the interval has
length comparable to its right endpoint. The error scale is X. -/
namespace PairWaiting
open Finset Filter Real
open scoped Classical Topology
noncomputable section

lemma split (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    (((Ioc a c).filter P).card : ℝ) =
      ((Ioc a b).filter P).card + (((Ioc b c).filter P).card : ℝ) := by
  have u : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  have d : Disjoint ((Ioc a b).filter P) ((Ioc b c).filter P) := by
    rw [disjoint_left]
    intro n left right
    exact (mem_Ioc.mp (mem_filter.mp right).1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp left).1).2
  rw [u,filter_union,card_union_of_disjoint d,Nat.cast_add]

lemma change_start {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    {x y z d C β : ℝ} (cp : 0 < C) (bp : 0 < β)
    (add : x = y+z)
    (long : |x-(c-a:ℕ)*d| ≤ C*(c:ℝ)^β)
    (short : |y-(b-a:ℕ)*d| ≤ C*(b:ℝ)^β) :
    |z-(c-b:ℕ)*d| ≤ 2*C*(c:ℝ)^β := by
  have cut : ((c-a:ℕ):ℝ) = (b-a:ℕ) + ((c-b:ℕ):ℝ) := by
    rw [← Nat.cast_add]
    exact_mod_cast (by omega : c-a=b-a+(c-b))
  have small := short.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr bc) bp.le) cp.le)
  rw [add,cut,add_mul] at long
  rw [abs_le] at long small ⊢
  constructor <;> linarith only [long.1,long.2,small.1,small.2]

/-- For all sufficiently large Y and every X ≥ Y, compare fixed waiting
experiments and original exceptions in any single binary band. The same
constants serve all the observations, even if endpoints vary. -/
theorem intervals {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, Y ≤ X →
      (∀ t : ℕ, 1 ≤ t → 2^t ≤ Y →
       |runs t Y X - (X-Y:ℕ)*(wait t/2)| ≤ C*(X:ℝ)^(5/8+ε)) ∧
      (∀ L : ℕ, 2 ≤ L → 2^L ≤ Y → X ≤ 2^(L+1) →
       |exceptions Y X - (X-Y:ℕ)*((wait L+wait (L+1))/4)| ≤ C*(X:ℝ)^(5/8+ε)) := by
  obtain ⟨D,dp,h⟩ := early ep
  obtain ⟨E,eq,g⟩ := from_left ep
  obtain ⟨A,u⟩ := eventually_atTop.mp (h.and g)
  refine ⟨2*(D+E),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A] with Y ya
  intro X yx
  have le (F : ℝ) (low : F ≤ D+E) :
      2*F*(X:ℝ)^(5/8+ε) ≤ 2*(D+E)*(X:ℝ)^(5/8+ε) :=
    mul_le_mul_of_nonneg_right (by linarith only [low]) (by positivity)
  constructor
  · intro t tp ty
    apply le_trans _ (le D (by linarith only [eq]))
    have join : runs t 0 X = runs t 0 Y + runs t Y X := by
      unfold runs
      apply PairWaiting.split _ (Nat.zero_le Y) yx
    exact change_start (β:=5/8+ε) (d:=wait t/2) ty yx dp (by positivity) join
      ((u X (ya.trans yx)).1 t tp (ty.trans yx)) ((u Y ya).1 t tp ty)
  · intro L lp ly xl
    apply le_trans _ (le E (by linarith only [dp]))
    have join : exceptions (2^L) X = exceptions (2^L) Y + exceptions Y X := by
      unfold exceptions
      apply PairWaiting.split _ ly yx
    exact change_start (β:=5/8+ε) (d:=(wait L+wait (L+1))/4) ly yx eq (by positivity) join
      ((u X (ya.trans yx)).2 L lp (ly.trans yx) xl) ((u Y ya).2 L lp ly (yx.trans xl))

#print axioms intervals
end
end PairWaiting
