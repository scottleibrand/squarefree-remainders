import Pair

/-! Later path updates transform slope jumps by convex combinations.
Only a visit from inside the common subtree may use the zero prefix. -/

namespace Ties
open Real
noncomputable section

/-- The two prefixes start and end at the same value in both price
orders. The slopes can differ. Here b represents the prefix below
the intersection and a the prefix through the current ancestor. -/
def extend (t : ℝ) (a b x : ℝ → ℝ) (s : ℝ) :=
  b s + soft t (x s + a s - b s) - soft t (x s)

lemma extend_deriv {t : ℝ} (ht : 0 < t) {a b x : ℝ → ℝ} {u v w : ℝ}
    (ha : HasDerivAt a u 1) (hb : HasDerivAt b v 1) (hx : HasDerivAt x w 1) :
    HasDerivAt (extend t a b x)
      (v + gate ((x 1+a 1-b 1)/t) * (w+u-v) - gate (x 1/t)*w) 1 := by
  exact (hb.add ((soft_hasDerivAt ht _).comp 1 ((hx.add ha).sub hb))).sub
    ((soft_hasDerivAt ht _).comp 1 hx)

theorem mix_deriv {t : ℝ} (ht : 0 < t) {a a' b b' x x' : ℝ → ℝ}
    {u u' v v' w : ℝ}
    (ha : HasDerivAt a u 1) (hb : HasDerivAt b v 1) (hx : HasDerivAt x w 1)
    (ha' : HasDerivAt a' u' 1) (hb' : HasDerivAt b' v' 1) (hx' : HasDerivAt x' w 1)
    (ea : a' 1 = a 1) (eb : b' 1 = b 1) (ex : x' 1 = x 1) :
    HasDerivAt (extend t a' b' x' - extend t a b x)
      ((1-gate ((x 1+a 1-b 1)/t))*(v'-v) + gate ((x 1+a 1-b 1)/t)*(u'-u)) 1 := by
  have e := (extend_deriv ht ha' hb' hx').sub (extend_deriv ht ha hb hx)
  rw [ea,eb,ex] at e
  convert e using 1
  ring

variable {I : Type}

/-- I indexes the nonempty prefixes of the common ancestor path.
Only the number of transitions entering at the bottom matters. -/
inductive Transport : (I → ℝ) → (I → ℝ) → ℕ → Prop
  | done (d) : Transport d d 0
  | outer {d e f n}
      (step : ∀ i, ∃ j r, 0 ≤ r ∧ r ≤ 1 ∧ e i = (1-r)*d j + r*d i)
      (later : Transport e f n) : Transport d f n
  | inner {d e f n}
      (step : ∀ i, ∃ r : ℝ, 1/5 ≤ r ∧ e i = r*d i)
      (later : Transport e f n) : Transport d f (n+1)

theorem Transport.preserves {d e : I → ℝ} {n : ℕ} (h : Transport d e n)
    {δ : ℝ} (hp : 0 ≤ δ) (initial : ∀ i, δ ≤ d i) :
    ∀ i, δ*(1/5:ℝ)^n ≤ e i := by
  induction h generalizing δ with
  | done => simpa using initial
  | @outer d e f n step later ih =>
    apply ih hp
    intro i
    obtain ⟨j,r,hr,hr',eq⟩ := step i
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left (initial j) (sub_nonneg.mpr hr'),
      mul_le_mul_of_nonneg_left (initial i) hr]
  | @inner d e f n step later ih =>
    have H (i) : δ*(1/5) ≤ e i := by
      obtain ⟨r,hr,eq⟩ := step i
      rw [eq,mul_comm δ]
      exact mul_le_mul hr (initial i) hp (by linarith)
    intro i
    rw [pow_succ',← mul_assoc]
    exact ih (by positivity) H i

/-- A quantitative entropy difference at completion. c bounds the
negative interaction at the lowest common ancestor in units of the tie
price. No upper bound on the number of outer events is assumed. -/
theorem tied_rows {n : ℕ} {x y c : ℝ} {r out : I → ℝ}
    (hc : 0 < c) (hr : ∀ i, r i ≤ -c)
    (hx : x ∈ band) (hy : y ∈ band)
    (hxc : ∀ i, x+r i ∈ band) (hyc : ∀ i, y+r i ∈ band)
    (h : Transport (fun i => jump x y (r i)) out n) :
    ∀ i, c^2/200*(1/5:ℝ)^n ≤ out i := by
  apply h.preserves (by positivity)
  intro i
  have e := hr i
  apply le_trans _ (tie_gain hx hy (by linarith : r i ≤ 0) (hxc i) (hyc i))
  nlinarith

#print axioms mix_deriv
#print axioms tied_rows
end
end Ties
