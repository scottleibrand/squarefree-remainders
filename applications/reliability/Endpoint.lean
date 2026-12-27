import Std

/-! Integer counts from partial joint observations.
A row pattern x contributes to observation s exactly when hits s x is true.
For failure sets use subset inclusion. The all-failure pattern, contributing
to every observation, is recorded separately with multiplicity q. -/
namespace Endpoint
variable {α : Type} (hits : α → α → Bool) (c : α → Int)

abbrev Table (α : Type) := List (α × Int × Int)

def weight (p : Int × Int) (q : Int) := p.1 + p.2 * q

def total (s : α) : Table α → Int × Int
  | [] => (0,0)
  | (x,p)::xs =>
    let r := total s xs
    if hits s x then (p.1 + r.1,p.2 + r.2) else r

-- The list runs from smaller to larger patterns. Evaluate the tail first.
def build : List α → Table α
  | [] => []
  | s::ss =>
    let t := build ss
    let r := total hits s t
    (s, c s - r.1, -1 - r.2)::t

def count (s : α) (q : Int) : Table α → Int
  | [] => 0
  | (x,p)::xs =>
    (if hits s x then weight p q else 0) + count s q xs

def valid (t : Table α) (q : Int) := ∀ a ∈ t, 0 ≤ weight a.2 q

theorem eval_total (s : α) (q : Int) (t : Table α) :
    count hits s q t = weight (total hits s t) q := by
  induction t with
  | nil => simp [weight, count, total]
  | cons a t ih =>
    rcases a with ⟨x,p⟩
    cases h : hits s x <;> simp [count, total, h, ih, weight, Int.add_mul] <;> omega

theorem matches_all (refl : ∀ s, hits s s = true) (ss : List α)
    (order : ss.Pairwise (fun x y => hits y x = false)) (q : Int) :
    ∀ s ∈ ss, q + count hits s q (build hits c ss) = c s := by
  induction ss with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp order
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · simp [build, count, refl]
      rw [eval_total]
      simp [weight, Int.sub_mul]
      <;> omega
    · simpa [build, count, hx s h] using ih ht s h

theorem between (p : Int × Int) (m q : Int) (lo : 0 ≤ q) (hi : q ≤ m)
    (a : 0 ≤ weight p 0) (b : 0 ≤ weight p m) : 0 ≤ weight p q := by
  simp [weight] at *
  by_cases h : 0 ≤ p.2
  · have := Int.mul_nonneg h lo
    omega
  · have := Int.mul_nonneg (show 0 ≤ -p.2 by omega) (show 0 ≤ m-q by omega)
    rw [Int.neg_mul, Int.mul_sub] at this
    omega

theorem endpoints (refl : ∀ s, hits s s = true) (ss : List α)
    (order : ss.Pairwise (fun x y => hits y x = false)) (m : Int)
    (a : valid (build hits c ss) 0) (b : valid (build hits c ss) m)
    (q : Int) (lo : 0 ≤ q) (hi : q ≤ m) :
    valid (build hits c ss) q ∧
      ∀ s ∈ ss, q + count hits s q (build hits c ss) = c s :=
  ⟨fun x hx => between x.2 m q lo hi (a x hx) (b x hx),
   matches_all hits c refl ss order q⟩

theorem count_nonneg (s : α) (q : Int) (t : Table α) (h : valid t q) :
    0 ≤ count hits s q t := by
  induction t with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    rcases a with ⟨x,p⟩
    have hp : 0 ≤ weight p q := h (x,p) (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hx : hits s x <;> simp [count, hx] <;> omega

theorem support (ss : List α) : (build hits c ss).map Prod.fst = ss := by
  induction ss with
  | nil => rfl
  | cons x xs ih => simp [build, ih]

-- A table may contain patterns outside the observations. Its nonnegative
-- integer weights are evaluated at q. Constant weights encode arbitrary data.
def feasible (ss : List α) (q : Int) :=
  0 ≤ q ∧ ∃ t : Table α, valid t q ∧ ∀ s ∈ ss, q + count hits s q t = c s

theorem exact_range (refl : ∀ s, hits s s = true) (ss : List α)
    (order : ss.Pairwise (fun x y => hits y x = false))
    (limiting : α) (mem : limiting ∈ ss)
    (a : valid (build hits c ss) 0)
    (b : valid (build hits c ss) (c limiting)) (q : Int) :
    feasible hits c ss q ↔ 0 ≤ q ∧ q ≤ c limiting := by
  constructor
  · rintro ⟨lo,t,hv,eq⟩
    have e := eq limiting mem
    have h := count_nonneg hits limiting q t hv
    exact ⟨lo, by omega⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lo,build hits c ss,endpoints hits c refl ss order _ a b q lo hi⟩

#print axioms support
#print axioms endpoints
#print axioms exact_range
end Endpoint
