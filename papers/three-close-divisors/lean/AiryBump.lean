import AiryAdjoint

/-! A compactly supported test with adjustable positive curvature near each
edge. The zero extension satisfies a lower Taylor inequality even for a jump
that crosses the support boundary. -/
noncomputable section
open Real Set
namespace AiryODE

def room (t : ℝ) := 1-t^2
def bump (K t : ℝ) := max (room t) 0 + K * max (room t) 0 ^ 2
def slopeB (K t : ℝ) := -2*t*(1+2*K*room t)
def quadB (K t : ℝ) := 4*K-1-6*K*room t
def priceB (K : ℝ) := 27*K^2 + 14*K + 3

@[fun_prop] theorem cbump (K : ℝ) : Continuous (bump K) := by unfold bump room;fun_prop

variable {K t : ℝ}
theorem room_nonneg (ht : |t| ≤ 1) : 0 ≤ room t := by
  unfold room
  nlinarith [abs_nonneg t,sq_abs t]

theorem room_le (t : ℝ) : room t ≤ 1 := sub_le_self _ (sq_nonneg _)

theorem bump_in (K : ℝ) (ht : |t| ≤ 1) :
    bump K t = room t + K*(room t)^2 := by
  simp only [bump,max_eq_left (room_nonneg ht)]

theorem bump_out (K : ℝ) (ht : 1 ≤ |t|) : bump K t = 0 := by
  have e : room t ≤ 0 := by unfold room;nlinarith [sq_abs t]
  simp [bump,max_eq_right e]

theorem bump_nonneg (hk : 0 < K) (t : ℝ) : 0 ≤ bump K t :=
  add_nonneg (le_max_right _ _) (by positivity)

theorem room_bump (hk : 0 < K) (t : ℝ) : room t ≤ bump K t :=
  (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))

theorem bump_le (hk : 0 < K) (t : ℝ) : bump K t ≤ 1+K := by
  have a : max (room t) 0 ≤ 1 := max_le (room_le t) zero_le_one
  exact add_le_add a (mul_le_of_le_one_right hk.le
    (by nlinarith [le_max_right (room t) 0]))

theorem priceB_pos (hk : 0 < K) : 0 < priceB K := by unfold priceB; positivity

theorem slopeB_le (hk : 0 < K) (ht : |t| ≤ 1) :
    |slopeB K t| ≤ 2*(1+2*K*room t) := by
  have p : 0 ≤ 1+2*K*room t := by have := room_nonneg ht;positivity
  rw [slopeB,abs_mul,abs_of_nonneg p,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (by linarith) p

theorem edge_cost (hk : 0 < K) (ht : |t| ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    room (t+u) + K*(room (t+u))^2 ≤ bump K (t+u) + 27*K^2*|u|^3 := by
  rcases le_or_gt 0 (room (t+u)) with h|h
  · simp only [bump,max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  let s := -room (t+u)
  have sp : 0 < s := neg_pos.mpr h
  have p : s ≤ 3*|u| := by
    have q := (le_abs_self (t*u)).trans_eq (abs_mul _ _)
    have b := mul_le_of_le_one_left (abs_nonneg u) ht
    unfold s room
    nlinarith [room_nonneg ht,sq_abs u,abs_nonneg u,sq_abs t,abs_nonneg t]
  have q : -s+K*s^2 ≤ K^2*s^3 := by
    linarith only [sp,mul_nonneg sp.le (sq_nonneg (2*K*s-1))]
  change -(-room (t+u))+K*(-room (t+u))^2 ≤ _ at q
  rw [neg_neg,neg_sq] at q
  refine q.trans (le_trans ?_ (le_add_of_nonneg_left (bump_nonneg hk _)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le p 3) (sq_nonneg K)).trans_eq
    (by ring)

theorem bump_taylor (hk : 0 < K) (ht : |t| ≤ 1) (u : ℝ) :
    bump K t + slopeB K t*u + quadB K t*u^2 - priceB K*|u|^3 ≤ bump K (t+u) := by
  have sp := room_nonneg ht
  rcases le_total |u| 1 with hu|hu
  · have e := edge_cost hk ht hu
    have y := neg_le_abs (t*u^3)
    rw [abs_mul,abs_pow] at y
    have c := y.trans (mul_le_of_le_one_left (by positivity) ht)
    rw [bump_in K ht]
    unfold room at e
    unfold slopeB quadB priceB room
    linarith only [e,mul_le_mul_of_nonneg_left c hk.le,
      show 0 ≤ K*u^4 by positivity, show 0 ≤ K*|u|^3 by positivity, show 0 ≤ |u|^3 by positivity]
  · have q : slopeB K t * u ≤ 2*(1+2*K)*|u| := by
      refine ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right ((slopeB_le hk ht).trans ?_) (abs_nonneg u))
      linarith only [mul_le_of_le_one_right hk.le (room_le t)]
    have j : quadB K t ≤ 4*K := by unfold quadB;linarith [mul_nonneg hk.le sp]
    have p2 : u^2 ≤ |u|^3 := by
      rw [pow_succ |u| 2,sq_abs]
      exact le_mul_of_one_le_right (sq_nonneg _) hu
    have p1 : |u| ≤ |u|^3 := by nlinarith [sq_abs u]
    have a := mul_le_mul_of_nonneg_left (hu.trans p1) (show 0 ≤ 1+K by positivity)
    have b := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 2*(1+2*K) by positivity)
    have c := mul_le_mul j p2 (sq_nonneg u) (by positivity)
    unfold priceB
    linarith only [bump_le hk t,q,a,b,c,bump_nonneg hk (t+u),
      show 0 ≤ K*|u|^3 by positivity,show 0 ≤ K^2*|u|^3 by positivity]

#print axioms edge_cost
#print axioms bump_taylor
end AiryODE
