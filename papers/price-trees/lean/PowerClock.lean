import Funding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Power prices give the required scales and synchronization. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {d L : ℝ} {x y : Word} {n : ℕ}

def watch (d L : ℝ) (p : Word → ℝ) (x : Word) := L * (p x)^(-d) / p x

theorem watch_upper (H : Growth p) (hd : 0 < d) (hL : 0 < L)
    (f : x <+: y) {q : ℝ} (hq : p x ≤ q*p y) :
    watch d L p y ≤ q*watch d L p x := by
  have a := rpow_le_rpow_of_nonpos (H.pos _) (H.mono f) (neg_nonpos.mpr hd.le)
  have b := mul_le_mul_of_nonneg_left a hL.le
  unfold watch
  rw [←mul_div_assoc,div_le_div_iff₀ (H.pos _) (H.pos _)]
  calc
    _ ≤ (L*(p x)^(-d))*p x := mul_le_mul_of_nonneg_right b (H.pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq
      (mul_pos hL (rpow_pos_of_pos (H.pos x) (-d))).le).trans_eq (by ring)

lemma watch_near (H : Growth p) (hd : 0 < d) (hL : 0 < L) (w : p y ≤ 5^n * p x) :
    ((5:ℝ)^n)^(-d)/5^n * watch d L p x ≤ watch d L p y := by
  have q : (0:ℝ)<5^n := by positivity
  have b := rpow_le_rpow_of_nonpos (H.pos y) w (neg_nonpos.mpr hd.le)
  rw [mul_rpow q.le (H.pos x).le] at b
  unfold watch
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos q (H.pos x)) (H.pos y)]
  have g := mul_le_mul_of_nonneg_left b hL.le
  have h := mul_le_mul g w (H.pos y).le (mul_pos hL (rpow_pos_of_pos (H.pos y) (-d))).le
  linarith

def powerClock (H : Growth p) (hd : 0 < d) (hL : 0 < L) : Scale p where
  tick := watch d L p
  pos := fun x => div_pos (mul_pos hL (rpow_pos_of_pos (H.pos _) _)) (H.pos x)
  price := H.pos
  low := fun n => ((5:ℝ)^n)^(-d)/5^n
  low_pos := fun n => div_pos (rpow_pos_of_pos (by positivity) _) (by positivity)
  below := fun x y h => (watch_upper H hd hL h
    (show p x ≤ 1*p y by simpa using H.mono h)).trans_eq (one_mul _)
  reach := fun _ _ _ e => watch_near H hd hL (H.range e)
  near := fun _ _ h => watch_near H hd hL (by simpa using h)
  tail := by
    intro ε he
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2:ℝ)/5<1)
    refine ⟨n,?_⟩
    rintro x y ⟨j,rfl⟩ l
    rw [List.length_append] at l
    apply watch_upper H hd hL (List.prefix_append _ _)
    have a : (2/5:ℝ)^j.length ≤ ε :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show n ≤ j.length from by omega)).trans hn.le
    exact (H.stretch x j).1.trans (mul_le_mul_of_nonneg_right a (H.pos _).le)

lemma power_weight (H : Growth p) (hd : 0 < d) (hL : 0 < L) (x : Word) :
    (powerClock H hd hL).weight x = L * (p x)^(-d) :=
  div_mul_cancel₀ _ (H.pos x).ne'

#print axioms watch_upper
#print axioms watch_near
#print axioms power_weight
end
end Ties
