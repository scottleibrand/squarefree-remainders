import SpreadRatio

/-! If many sums in a small invariant set lie in a second small set,
the original scale is large. All losses are powers of K. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {K N t p E m : ℝ}

lemma combine (kp : 2 ≤ K) (tp : 1 ≤ t) (pt : t ≤ p) (ep : 0 ≤ E)
    (tn : t ≤ N) (lo : N/K^4 ≤ m) (up : m ≤ K*N)
    (cases : m ≤ 3*E ∨ (t/K^6)^4 ≤ 3*E*m ∨ p^2 ≤ 3*E*m ∨
      p*m ≤ 3*E*(K*N/t)^2) :
    t ≤ 3*K^25*E ∨ t^3 ≤ 3*K^25*E*N ∨ p^2 ≤ 3*K^25*E*N := by
  have k : 0 < K := by linarith
  have n : 0 < N := by linarith
  have ht : 0 < t := by linarith
  have pp : 0 < p := by linarith
  have k1 : 1 ≤ K := by linarith
  have k25 (i : ℕ) (l : i ≤ 25) : K^i ≤ K^25 := pow_le_pow_right₀ k1 l
  rcases cases with a|b|c|d
  · left
    calc
      _ ≤ N := tn
      _ ≤ 3*E*K^4 := (div_le_iff₀ (by positivity)).mp (lo.trans a)
      _ = 3*K^4*E := by ring
      _ ≤ _ := by gcongr; norm_num
  · right;left
    have z := b.trans (mul_le_mul_of_nonneg_left up (by positivity))
    rw [div_pow,div_le_iff₀ (by positivity)] at z
    exact (pow_le_pow_right₀ tp (by decide : 3 ≤ 4)).trans (z.trans_eq (by ring))
  · right;right
    exact (c.trans (mul_le_mul_of_nonneg_left up (by positivity))).trans
      (by have e := mul_le_mul_of_nonneg_right (k25 1 (by decide)) (by positivity : 0 ≤ 3*E*N)
          linarith only [e])
  right;left
  have a := (mul_le_mul_of_nonneg_left lo pp.le).trans d
  have le : p*t^2 ≤ 3*K^6*E*N := by
    field_simp at a
    linarith only [a]
  calc
    _ = t*t^2 := by ring
    _ ≤ p*t^2 := mul_le_mul_of_nonneg_right pt (sq_nonneg _)
    _ ≤ 3*K^6*E*N := le
    _ ≤ _ := by gcongr; norm_num

def loss : ℕ := 78*8^11 + 27

lemma loss_ge : 1 ≤ loss := by unfold loss;omega

lemma absorb (kp : 2 ≤ K) : 3*K^25*cost (K^78) 11 ≤ K^loss := by
  rw [cost,← pow_mul,loss,pow_add]
  have h : 3*K^25 ≤ K^27 := by
    rw [show 27 = 25+2 by rfl,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith : 3 ≤ K^2) (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma scale_sub {R : Type*} [CommRing R] {B A : Finset R} (a : R) (h : B ⊆ A) :
    scale a B ⊆ scale a A := image_mono (a * ·) h

variable {q : ℕ} [Fact q.Prime] {S A H : Finset (Sq q)}

theorem expand (kp : 2 ≤ K) (hp : 1 ≤ size H) (pt : size H ≤ q) (tn : size H ≤ N)
    (unit : ∀ a ∈ H, IsUnit a) (inj : Set.InjOn (red q) H)
    (inc : ∀ a ∈ H, scale a A ⊆ A)
    (bd : ∀ z, size (A.filter (fun y => red q y = z)) ≤ K*N/size H)
    (up : size A ≤ K*N) (du : size S ≤ K*N) (many : N^2/K ≤ Graph.edges A S) :
    size H ≤ K^loss ∨ size H^3 ≤ K^loss*N ∨ (q:ℝ)^2 ≤ K^loss*N := by
  have k : 0 < K := by linarith
  have hp' : 0 < size H := by linarith
  have np : 0 < N := by linarith
  obtain ⟨B,sub,lo,hi⟩ := Graph.subset kp np many up du
  have bp : 0 < size B := lt_of_lt_of_le (by positivity) lo
  have bo := (size_mono sub).trans up
  have rel := (div_le_iff₀ (by positivity : 0 < K^4)).mp lo
  have c : doubling B (K^36) := hi.trans
    ((mul_le_mul_of_nonneg_left rel (by positivity : 0 ≤ K^32)).trans_eq (by ring))
  have au : size A ≤ K^5*size B :=
    up.trans ((mul_le_mul_of_nonneg_left rel k.le).trans_eq (by ring))
  have low := popular kp bp hp' c au unit inj (fun a ha =>
    (scale_sub a sub).trans (inc _ ha))
  have k1 : 1 ≤ K := by linarith
  have c' : Seed B (K^78) := ⟨size_pos.mp bp,one_le_pow₀ k1,
    small_one.mpr (le_trans c (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ k1 (by decide : 36 ≤ 78)) bp.le))⟩
  have h := spread c' (fun z => (size_mono (filter_subset_filter _ sub)).trans (bd z))
  have ep := (show (0:ℝ) ≤ 1 by norm_num).trans (cost_ge c'.dp 11)
  have pay := absorb kp
  have below := pow_le_pow_left₀ (by positivity) low 4
  have t := combine kp hp pt ep tn lo bo (h.imp_right (fun b => b.imp_left (below.trans ·)))
  exact t.imp (fun h => h.trans pay) (fun t => t.imp
    (fun h => h.trans (mul_le_mul_of_nonneg_right pay np.le))
    (fun h => h.trans (mul_le_mul_of_nonneg_right pay np.le)))

end
end Spread
