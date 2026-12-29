import Updates

/-! Path-sum replay of a single insertion. The rows before the insertion
agree. Later rows can change every common ancestor at once. The invariant
is a statement about sums up to each ancestor, not about the sign of
every individual change. -/

namespace Ties
open Real Set
noncomputable section

/-- A changed suffix starts immediately above a common, unchanged path
sum. At each ancestor the old input x and the new input x + D k - D m
share the same subtrahend. Off the intersection nothing changes. -/
def Changes (q : ℝ) (D E : ℕ → ℝ) : Prop :=
  ∀ k, E k = D k ∨ ∃ m x, E k = D m + soft q (x + D k - D m) - soft q x

theorem Changes.preserves {q : ℝ} {D E : ℕ → ℝ} (h : Changes q D E)
    (hq : 0 < q) (pos : ∀ k, 0 ≤ D k) : ∀ k, 0 ≤ E k := by
  intro k
  rcases h k with e|⟨m,x,e⟩
  · rw [e]
    exact pos k
  · rw [e]
    exact (le_min (pos _) (pos _)).trans (prefix_keep hq _ _ _)

def gain (q y : ℝ) := soft q y - y

theorem gain_anti {q : ℝ} (hq : 0 < q) : Antitone (gain q) := by
  intro x y h
  unfold gain
  linarith [soft_short hq h]

/-- An aligned pair of tails in nondecreasing price order. J is the
last index on the marked ancestor path. D J is the excess pressure
over the amount accounted for by the new bottom split and leaves. -/
inductive Later (J : ℕ) :
    ℝ → (ℕ → ℝ) → List Update → ℝ → List Update → ℝ → Prop
  | stop (p D x y) : Later J p D [] x [] y
  | step {p D E x y us vs} (u v : Update)
      (same : u.t = v.t) (price : p ≤ v.t) (paths : Changes v.t D E)
      (full : E J = D J + (v.increment y - u.increment x))
      (rest : Later J v.t E us (u.next x) vs (v.next y)) :
      Later J p D (u::us) x (v::vs) y

/-- Abel summation in one pass. The unspent credit D J / p is
nonnegative. A price increase can only lower its value. -/
theorem Later.abel {J : ℕ} {p x y D us vs}
    (h : Later J p D us x vs y) (hp : 0 < p) (pos : ∀ k, 0 ≤ D k) :
    0 ≤ D J / p + (height vs y - height us x) := by
  induction h with
  | stop p D x y =>
    simpa [height] using div_nonneg (pos J) hp.le
  | @step p D E x y us vs u v same price paths full rest ih =>
    have a := ih v.ht (paths.preserves v.ht pos)
    have b := div_le_div_of_nonneg_left (pos J) hp price
    rw [full,add_div,sub_div] at a
    rw [height,height,same]
    linarith

/-- One insertion at the leaf of coefficient B. C is the old sum on
the first k ancestors of that leaf, with J ending at the local root.
At each subsequent comparison use the path-sum update in Changes. -/
inductive InsertAt : List Update → List Update → ℝ → Prop
  | before {us vs z} (u : Update) (rest : InsertAt us vs (u.next z)) :
      InsertAt (u::us) (u::vs) z
  | extra {us vs z} (u : Update) (B : ℝ) (J : ℕ) (C : ℕ → ℝ)
      (bound : B ≤ 2/5*u.t*log 2)
      (neg : ∀ k, C k ≤ 0)
      (start : u.input + z = B + C J)
      (rest : Later J u.t (fun k => gain u.t (B+C k) - gain u.t B)
        us z vs (u.next z)) : InsertAt us (u::vs) z

theorem InsertAt.increase {us vs z} (h : InsertAt us vs z) :
    log (5/2) ≤ height vs z - height us z := by
  induction h with
  | before u _ ih =>
    rw [height,height]
    linarith
  | @extra us vs z u B J C bound neg start rest =>
    have a := rest.abel u.ht (fun k => sub_nonneg.mpr
      (gain_anti u.ht (show B + C k ≤ B by linarith [neg k])))
    have b := (le_div_iff₀ u.ht).mpr
      (show log (5/2) * u.t ≤ gain u.t B from by
        rw [mul_comm]; exact leaf_gain u.ht bound)
    have e : u.increment z = gain u.t (B + C J) := by
      unfold Update.increment
      rw [start]
      rfl
    rw [sub_div] at a
    rw [height,e]
    linarith

theorem insertion_shrink {us vs : List Update} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, InsertAt us vs z) :
    drop vs a b ≤ (2/5) * drop us a b :=
  drop_small us vs hab fun z hz => (h z hz).increase

#print axioms Later.abel
#print axioms insertion_shrink
end
end Ties
