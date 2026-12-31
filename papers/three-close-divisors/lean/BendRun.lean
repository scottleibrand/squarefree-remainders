import AiryOrder
import BendShape

/-! Chronological exponential steps with physical charges, including
the uncharged initial block and arbitrary subintervals. -/

noncomputable section
open MeasureTheory Real Set
namespace AiryODE.Bend

structure Box where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  ha : 0 < a
  hab : a ≤ b
  hu : 0 < u
  huv : u ≤ v

def run (s q : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => step (s i) (q i) (run s q f (i+1) n)

def scaled (d : ℕ → ℝ) (H : ℝ) (i : ℕ) := d i * (H⁻¹)^3

def costSum (s d : ℕ → ℝ) (i n : ℕ) :=
  ∑ k ∈ Finset.range n, energy ((s (i+k))^2) (d (i+k))

def turn (s d : ℕ → ℝ) (i n : ℕ) :=
  ∑ k ∈ Finset.range (n-1), |dilation ((s (i+(k+1)))^2) (d (i+(k+1))) -
    dilation ((s (i+k))^2) (d (i+k))|

def Box.fits (B : Box) (s d : ℕ → ℝ) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → s k ∈ Icc B.a B.b ∧ d k ∈ Icc B.u B.v

def Box.laws (B : Box) (s d : ℕ → ℝ) (k : ℕ) :
    Jump line (B.a^2) (B.b^2) B.u B.v (28*B.b^3) :=
  if h : s k ∈ Icc B.a B.b ∧ d k ∈ Icc B.u B.v then jump B.ha h.1 h.2
  else jump B.ha (s := B.a) ⟨le_rfl,B.hab⟩ (d := B.u) ⟨le_rfl,B.huv⟩

variable {s d q : ℕ → ℝ} {i n : ℕ} {f : ℝ → ℝ} {B : Box}

theorem run_add (s q : ℕ → ℝ) (f : ℝ → ℝ) (i n k : ℕ) :
    run s q f i (n+k) = run s q (run s q f (i+n) k) i n := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,ih,run,show i+1+n=i+n.succ by omega]

theorem run_reward (hp : ∀ k, i ≤ k → k < i+n → 0 < s k ∧ 0 ≤ q k)
    (hf : Reward f) : Reward (run s q f i n) := by
  induction n generalizing i with
  | zero => exact hf
  | succ n ih =>
    have p := hp i le_rfl (by omega)
    exact (ih (i := i+1) (fun k l r => hp k (by omega) (by omega))).step p.1 p.2

theorem run_const {σ : ℝ} (h : ∀ k, i ≤ k → k < i+n → s k = σ ∧ q k = 0)
    (f : ℝ → ℝ) : run s q f i n = (step σ 0)^[n] f := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have p := h i le_rfl (by omega)
    rw [run,p.1,p.2,Function.iterate_succ_apply',
      ih (i := i+1) (fun k l r => h k (by omega) (by omega))]

theorem Box.hb (B : Box) : 0 < B.b := B.ha.trans_le B.hab
theorem Box.hv (B : Box) : 0 < B.v := B.hu.trans_le B.huv

theorem Box.fits.reward (a : B.fits s d i n) {H : ℝ} (hH : 0 < H) (hf : Reward f) :
    Reward (run s (scaled d H) f i n) := by
  refine run_reward (fun k l r => ?_) hf
  obtain ⟨e,g⟩ := a k l r
  exact ⟨B.ha.trans_le e.1,mul_nonneg (B.hu.le.trans g.1) (by positivity)⟩

theorem Box.fits.path (a : B.fits s d i n) (H : ℝ) (f : ℝ → ℝ) :
    Jump.path (B.laws s d) H⁻¹ f i n = run s (scaled d H) f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have p := a i le_rfl (by omega)
    rw [Jump.path,run,ih (i := i+1) (fun k l r => a k (by omega) (by omega))]
    unfold Box.laws
    rw [dite_eq_left p]
    rfl

theorem Box.fits.bill (a : B.fits s d i n) :
    Jump.bill (B.laws s d) i n = costSum s d i n := by
  apply Finset.sum_congr rfl
  intro k hk
  have p := a (i+k) (by omega) (Nat.add_lt_add_left (Finset.mem_range.mp hk) i)
  unfold Box.laws
  rw [dite_eq_left p]
  rfl

theorem Box.fits.tv (a : B.fits s d i n) :
    Jump.tv (fun k => B.laws s d (i+k)) n = turn s d i n := by
  unfold Jump.tv turn
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  have p := a (i+k) (by omega) (by omega)
  have q := a (i+(k+1)) (by omega) (by omega)
  unfold Box.laws
  simp only [dite_eq_left p,dite_eq_left q]
  rfl

#print axioms run_reward
#print axioms run_add
#print axioms run_const
#print axioms Box.fits.path
#print axioms Box.fits.bill
#print axioms Box.fits.tv
end AiryODE.Bend
