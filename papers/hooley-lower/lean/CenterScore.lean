import Separated

noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def middle := cross (1/2) (1/2)

lemma center_pair {s p x : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hx : 2*x=s+p) :
    4*charge s (fun z => cross x x (put p z)) = 12*max 0 (s-p) := by
  rw [cross_put hs,mul_add,mul_add,mul_add]
  simp only [kernel_unique cov_board cov_fixed cov_mass,roof_mul hs]
  have e (a b : ℝ) (ha : a=x ∨ a=x-p) (hb : b=x ∨ b=x-p) :
      roof s a b = 3*max 0 (s-p) := by
    unfold roof
    have k : min (min a b) (min (s-a) (s-b)) = (s-p)/2 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        simp only [min_def] <;> split_ifs <;> linarith
    rw [k,max_def,max_def]
    split_ifs <;> linarith
  rw [e x x (.inl rfl) (.inl rfl),e (x-p) (x-p) (.inr rfl) (.inr rfl),
    e x (x-p) (.inl rfl) (.inr rfl),e (x-p) x (.inr rfl) (.inl rfl)]
  ring

lemma center_single {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    4*charge (1-p) (fun z => middle (put p z)) = 12*max 0 (1-2*p) := by
  rw [middle,center_pair (sub_pos.mpr hp.2) hp.1.le (by ring),show 1-p-p=1-2*p by ring]

theorem center_double {s p q : ℝ} (hs : 0 < s) (ht : s+p+q=1) (h : s < 1/2) :
    16*charge s (fun z => middle (put p (put q z))) =
      12*max 0 (1-2*max p q) := by
  suffices aux : ∀ u v : ℝ, v ≤ u → s+u+v=1 →
      16*charge s (fun z => middle (put u (put v z))) = 12*max 0 (1-2*u) by
    rcases le_total q p with a|a
    · rw [max_eq_left a]; exact aux p q a ht
    simp_rw [put_comm p q,max_eq_right a]
    exact aux q p a (by linarith)
  intro u v a b
  have eq : (fun ω => middle (put u (put v (state s ω)))) =ᵐ[sticks]
      fun ω => cross (1/2-v) (1/2-v) (put (u-v) (state s ω))/4 := by
    filter_upwards [state_box hs] with ω w
    let g := (state s ω).2
    have l : g (1/2) = 0 := w.2.1 _ (fun e => h.not_ge e.2)
    have r : g (1/2-u-v) = 0 := w.2.1 _ (fun e => by linarith [e.1])
    change shift u (shift v g) (1/2)*shift u (shift v g) (1/2) =
      shift (u-v) g (1/2-v)*shift (u-v) g (1/2-v)/4
    simp only [shift_eval,l,r,show 1/2-v-(u-v)=1/2-u by ring]
    ring
  have c := center_pair (x:=1/2-v) hs (sub_nonneg.mpr a) (by linarith)
  rw [show s-(u-v)=1-2*u by linarith] at c
  unfold charge at *
  rw [integral_congr_ae eq,integral_div,← c]
  ring

#print axioms center_single
#print axioms center_double
end Peaks
