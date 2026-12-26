import TowellTranslate
import TowellAllConclusion

/-! A common additive translation permutes each prime's possible draws.
The argument applies to an arbitrary score reading all the labels. -/
namespace TowellSigned
open TowellSignedStatement Finset Filter
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section

variable {P : Finset ℕ} {H : Finset ℤ} {h : ℤ} {b c N p t n X T : ℕ} {F : Score}
open PairBound.Correlation (Primes)

lemma reindex (c m : ℕ) (pos : 0 < m) (g : ℕ → ℝ) :
    ∑ t ∈ range m, g t = ∑ t ∈ range m, g ((t+c)%m) := by
  let rot (t : ℕ) := (t+c)%m
  have inj : Set.InjOn rot ↑(range m) := by
    intro x hx y hy e
    have u := Nat.ModEq.add_right_cancel' c (show x+c ≡ y+c [MOD m] from e)
    exact u.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have all : (range m).image rot = range m := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)) (card_image_of_injOn inj).ge
  exact (congrArg (fun S => ∑ t ∈ S, g t) all.symm).trans (sum_image inj)

lemma model_step (top : ∀ q ∈ P, q < p) (H : Finset ℤ) (F : Score) :
    model (insert p P) H F =
    (∑ t ∈ range (p^2), model P H (fun s => F (s ∪ row H p t))) / (p:ℝ)^2 := by
  have u := insert_nonempty p P
  have e : (insert p P).max' u = p := by
    apply le_antisymm _ (le_max' _ _ (mem_insert_self ..))
    obtain eq|v := mem_insert.mp (max'_mem _ u)
    · exact eq.le
    exact (top _ v).le
  rw [model,dite_eq_left u]
  simp only [e,erase_insert (show p ∉ P from fun v => (top p v).false)]

lemma crossed (big : enough c H) (F : Score) (p t : ℕ) :
    (fun s => score c F (s ∪ TowellStatement.row (moved c H) p ((t+c)%(p^2)))) =
      score c (fun u => F (u ∪ row H p t)) := by
  funext s
  have u (a b : TowellStatement.Labels) : restore c (a ∪ b) = restore c a ∪ restore c b :=
    image_union a b
  simp only [score,u,rotate_row big]

theorem rotate_model (big : enough c H) (pr : Primes P) (F : Score) :
    TowellStatement.model P (moved c H) (score c F) = model P H F := by
  induction P using induction_on_max generalizing F with
  | empty =>
    rw [TowellComparison.model_empty,model,dite_eq_right (by simp)]
    simp [score,restore]
  | insert p P top ih =>
    have pos := pow_pos (pr p (mem_insert_self ..)).pos 2
    have sub := pr.sub (subset_insert p P)
    rw [TowellComparison.model_step top,model_step top,reindex c (p^2) pos]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [crossed big,ih sub]

lemma rotate_forecast (big : enough c H) (F : Score) :
    prediction H F = TowellAllStatement.prediction (moved c H) (score c F) := by
  funext T
  exact (rotate_model big (TowellComparison.pool_ok T) F).symm

theorem signed_limit : limits := by
  intro H F ok
  obtain ⟨c,big⟩ := choose_offset H
  have e := TowellComparison.uniform_tail (moved c H) (score c F) (fun s => ok (restore c s))
  unfold expectation
  rw [rotate_forecast big]
  refine ⟨e.1,fun T tp => (e.2 T tp).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by norm_num)) (by positivity)

end
end TowellSigned
