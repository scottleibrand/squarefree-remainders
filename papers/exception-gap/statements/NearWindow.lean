import NearDense

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment PairBound Law.Far
open scoped Classical
noncomputable section

/-- Uniformly many exceptions inside every polynomial-length interval. -/
theorem local_many_of_cost (h : LowCost) (zero : θ = 0)
    {δ ε : ℝ} (dp : 0 < δ) (ep : 0 < ε) (tiny : ε < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
      (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ) := by
  have p : 0 < δ*(ε/2) := by positivity
  have top := (tendsto_rpow_atTop p).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [throughout_of_cost h zero p,top.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with X u two xp
  obtain ⟨M,a,mp,w,_,g⟩ := u
  intro b r ub low
  have xr : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr xp
  have one : 1 ≤ (r:ℝ) := (one_le_rpow xr dp.le).trans low
  have rp := zero_lt_one.trans_le one
  have v : (X:ℝ)^(δ*(ε/2)) ≤ (r:ℝ)^(ε/2) := by
    rw [rpow_mul (by positivity)]
    exact rpow_le_rpow (by positivity) low (by positivity)
  have big : 2 ≤ (r:ℝ)^(ε/2) := le_trans two v
  let k := ⌈(r:ℝ)^(1-ε)⌉₊
  have small : (k:ℝ) ≤ 2*(r:ℝ)^(1-ε) := by
    have z := one_le_rpow one (sub_nonneg.mpr tiny.le)
    have q : (k:ℝ) < (r:ℝ)^(1-ε)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have bnd : (M:ℝ)*k ≤ r := by
    calc
      _ ≤ (r:ℝ)^(ε/2) * ((r:ℝ)^(ε/2)*(r:ℝ)^(1-ε)) :=
        mul_le_mul (w.trans v) (small.trans (mul_le_mul_of_nonneg_right big (by positivity)))
          (by positivity) (by positivity)
      _ = _ := by rw [←rpow_add rp,←rpow_add rp,show ε/2+(ε/2+(1-ε))=1 by ring,rpow_one]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (window_pack mp ub (by exact_mod_cast bnd : M*k ≤ r) g))

theorem local_many (h : Adequate copiesAt) (zero : θ = 0)
    {δ ε : ℝ} (dp : 0 < δ) (ep : 0 < ε) (tiny : ε < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
      (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ) :=
  local_many_of_cost (low_cost h) zero dp ep tiny

/-- A gap in possible growth rates for the exception-counting function. -/
theorem count_gap_of_cost (h : LowCost) :
    (0 < θ ∧ ∀ β : ℝ, 28/43 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) := by
  rcases Envelope.nonneg.eq_or_lt with e|p
  · exact Or.inr ⟨e.symm,fun _ _ => local_many_of_cost h e.symm⟩
  · exact Or.inl ⟨p,fun _ => sparse_exceptions p⟩

theorem count_gap (h : Adequate copiesAt) :
    (0 < θ ∧ ∀ β : ℝ, 28/43 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) :=
  count_gap_of_cost (low_cost h)

#print axioms local_many
#print axioms count_gap
end
end ShiftGap.Price.Shortlist
