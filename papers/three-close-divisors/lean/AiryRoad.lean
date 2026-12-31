import AiryMotion

/-! Explicit spatial interpolation. Every center and half-width along the
route is fixed by the two end bands and the number of steps. -/
noncomputable section
open Real Set
namespace AiryODE

structure Band where
  c : ℝ
  w : ℝ
  pos : 0 < w
  safe : w ≤ c

namespace Band

def height (I : Band) := I.c+I.w
def coord (I : Band) (x : ℝ) := (x-I.c)/I.w

variable (I J : Band)

theorem cp : 0 < I.c := I.pos.trans_le I.safe
theorem hp : 0 < I.height := add_pos I.cp I.pos

theorem inside {x : ℝ} (hx : |I.coord x| ≤ 1) :
    I.c-I.w ≤ x ∧ x ≤ I.height := by
  have h := abs_le.mp hx
  have a := (le_div_iff₀ I.pos).mp h.1
  have b := (div_le_iff₀ I.pos).mp h.2
  unfold height; constructor <;> linarith

theorem lower {x : ℝ} (hx : |I.coord x| ≤ 1) : 0 ≤ x :=
  (sub_nonneg.mpr I.safe).trans (I.inside hx).1

theorem strict {x : ℝ} (hx : |I.coord x| < 1) :
    I.c-I.w < x ∧ x < I.height := by
  have h := abs_lt.mp hx
  have a := (lt_div_iff₀ I.pos).mp h.1
  have b := (div_lt_iff₀ I.pos).mp h.2
  unfold height; constructor <;> linarith

def tween (u x y : ℝ) := (1-u)*x+u*y

theorem between {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    tween u x y ∈ Icc (min x y) (max x y) := by
  have w := sub_nonneg.mpr hu.2
  unfold tween
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) w,
      mul_le_mul_of_nonneg_left (min_le_right x y) hu.1]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) w,
      mul_le_mul_of_nonneg_left (le_max_right x y) hu.1]

def blend (u : ℝ) (p : u ∈ Icc (0:ℝ) 1) : Band where
  c := tween u I.c J.c
  w := tween u I.w J.w
  pos := (lt_min I.pos J.pos).trans_le (between p I.w J.w).1
  safe := add_le_add (mul_le_mul_of_nonneg_left I.safe (sub_nonneg.mpr p.2))
    (mul_le_mul_of_nonneg_left J.safe p.1)

def ratio (m i : ℕ) := min ((i:ℝ)/m) 1
theorem ratio_mem (m i : ℕ) : ratio m i ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩
def line (m i : ℕ) := I.blend J (ratio m i) (ratio_mem m i)

theorem left (m : ℕ) : I.line J m 0 = I := by
  simp [line,blend,ratio,tween]

theorem right {m : ℕ} (hm : 0 < m) : I.line J m m = J := by
  simp [line,blend,ratio,tween,div_self (by positivity : (m:ℝ) ≠ 0)]

theorem bounds (m i : ℕ) :
    (I.line J m i).w ∈ Icc (min I.w J.w) (max I.w J.w) ∧
    (I.line J m i).height ≤ max I.height J.height := by
  refine ⟨between (ratio_mem m i) _ _,?_⟩
  refine le_trans ?_ (between (ratio_mem m i) I.height J.height).2
  exact le_of_eq (by unfold height line blend tween;simp only;ring)

theorem ratio_eq {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    ratio m i = (i:ℝ)/m :=
  min_eq_left ((div_le_iff₀ (show 0 < (m:ℝ) by positivity)).mpr (by simpa))

theorem tween_step {m i : ℕ} (hi : i < m) (x y : ℝ) :
    |tween (ratio m (i+1)) x y - tween (ratio m i) x y| = |y-x|/(m:ℝ) := by
  have hm := Nat.zero_lt_of_lt hi
  rw [ratio_eq hm hi, ratio_eq hm hi.le,Nat.cast_succ]
  unfold tween
  rw [show (1-((i:ℝ)+1)/m)*x+((i:ℝ)+1)/m*y-((1-↑i/m)*x+↑i/m*y) = (y-x)/m by ring,
    abs_div,show |(m:ℝ)| = (m:ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]

theorem coord_step {x : ℝ} (hx : |J.coord x| ≤ 1) :
    |I.coord x-J.coord x| * I.w ≤ |J.c-I.c|+|J.w-I.w| := by
  have e : (I.coord x-J.coord x) * I.w = (J.c-I.c)+(J.w-I.w)*J.coord x := by
    have i : I.coord x * I.w = x-I.c := div_mul_cancel₀ _ I.pos.ne'
    have j : J.coord x * J.w = x-J.c := div_mul_cancel₀ _ J.pos.ne'
    linarith only [i,j]
  rw [show |I.coord x-J.coord x| * I.w = |(I.coord x-J.coord x)*I.w| by
    rw [abs_mul,abs_of_pos I.pos],e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx

def speed (τ : ℝ) := (|J.c-I.c|+|J.w-I.w|)/τ/min I.w J.w

theorem speed_nn {τ : ℝ} (ht : 0 < τ) : 0 ≤ I.speed J τ := by
  unfold speed; have := I.pos;have := J.pos; positivity

theorem speed_bound {m i : ℕ} (hi : i < m) {h τ x : ℝ} (ht : 0 < τ)
    (time : τ ≤ (m:ℝ)*h^2) (hx : |(I.line J m (i+1)).coord x| ≤ 1) :
    |(I.line J m i).coord x-(I.line J m (i+1)).coord x| ≤ I.speed J τ*h^2 := by
  have q := (I.line J m i).coord_step (I.line J m (i+1)) hx
  have ec : |(I.line J m (i+1)).c-(I.line J m i).c| = |J.c-I.c|/↑m :=
    tween_step hi _ _
  have ew : |(I.line J m (i+1)).w-(I.line J m i).w| = |J.w-I.w|/↑m :=
    tween_step hi _ _
  rw [ec,ew,← add_div] at q
  have a := (mul_le_mul_of_nonneg_left (I.bounds J m i).1.1
    (abs_nonneg _)).trans q
  have hw := lt_min I.pos J.pos
  unfold speed
  rw [div_mul_eq_mul_div,le_div_iff₀ hw]
  refine a.trans ?_
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  rw [div_le_iff₀ hm,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left time
    (show 0 ≤ |J.c-I.c|+|J.w-I.w| by positivity)]

#print axioms bounds
#print axioms speed_bound
end Band
end AiryODE
