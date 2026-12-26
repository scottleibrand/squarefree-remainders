import TerminalFixed

/-! Weighted averages preserve uniform error bounds. At different
cutoffs, evaluate both tests at the same representative before comparing
to the old limiting function. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement Representation Real
open PowerStatement
open scoped Classical
noncomputable section
variable {A B T U j h n y : ℕ} {η : ℝ}

def mean (h j n : ℕ) (f : ℕ → ℝ) :=
  (∑ s ∈ ends h n, f (n-value s)*weight h j s)/mass h j n

lemma contraction (odd : Odd n) (room : j+2 ≤ H n) {f g : ℕ → ℝ}
    (near : ∀ y, Odd y → |f y-g y| ≤ η) :
    |mean (H n) j n f - mean (H n) j n g| ≤ η := by
  let h := H n
  have p : 0 < mass h j n := nonzero _ _ _ (Nat.pow_log_le_self 2 odd.pos.ne') room
  rw [mean,mean,← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p,
    ← sum_sub_distrib,mass,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun s hs => ?_
  rw [active] at hs
  obtain ⟨m,lt⟩ := mem_filter.mp hs
  have yo := Nat.Odd.sub_even lt.le odd (even_value s (layer_mem.mp m).1)
  rw [← sub_mul,abs_mul,abs_of_nonneg (weight_nn ..)]
  exact mul_le_mul_of_nonneg_right (near _ yo) (weight_nn ..)

lemma mean_constant (odd : Odd n) (room : j+2 ≤ H n) (c : ℝ) :
    mean (H n) j n (fun _ => c) = c := by
  have p := nonzero _ _ _ (Nat.pow_log_le_self 2 odd.pos.ne') room
  unfold mean
  rw [← mul_sum]
  exact mul_div_cancel_right₀ c p.ne'

def close (D r : ℕ) (η : ℝ) :=
  ∀ B ≥ D, ∀ T, cycle B T → ∀ j ≥ r, ∀ n, Odd n → |model B T j n-limitModel j n| ≤ η

lemma compatibility {D r : ℕ} (ok : close D r η) (large : r ≤ j)
    (a : D ≤ A) (b : D ≤ B) (ca : cycle A U) (cb : cycle B T)
    (odd : Odd n) (room : j+2 ≤ H n) :
    |reverse A U (H n) j n - reverse B T (H n) j n| ≤ 2*η := by
  refine contraction (f:=fun y => model A U j (opposite A y))
    (g:=fun y => model B T j (opposite B y)) odd room ?_
  intro y yo
  let x := opposite (max A B) y
  have xo : Odd x := opposite_odd _ yo
  rw [common_opp (le_max_left A B),common_opp (le_max_right A B)]
  have z := ok B b T cb j large x xo
  rw [abs_sub_comm] at z
  exact (abs_sub_le _ _ _).trans ((add_le_add (ok A a U ca j large x xo) z).trans_eq (by ring))

lemma many {D r : ℕ} (ok : close D r η) (large : r ≤ j) (b : D ≤ B) (cb : cycle B T)
    (limit : ∀ x, Odd x → |limitModel j x - 8/π^2| ≤ η)
    (odd : Odd n) (room : j+2 ≤ H n) :
    |reverse B T (H n) j n - 8/π^2| ≤ 2*η := by
  have e : |mean (H n) j n (fun y => model B T j (opposite B y)) -
      mean (H n) j n (fun _ => 8/π^2)| ≤ 2*η := by
    refine contraction odd room (fun y yo => ?_)
    have xo := opposite_odd B yo
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (ok B b T cb j large _ xo) (limit _ xo)).trans_eq (by ring))
  rw [mean_constant odd room] at e
  exact e

#print axioms compatibility
#print axioms many
end
end Terminal
