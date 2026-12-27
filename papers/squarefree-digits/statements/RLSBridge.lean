import RLSTurn
import PackProject

/-! The geometric hypothesis in the radical sieve can be replaced by
the same sharp higher-abc input used in the large-prime estimate. -/
namespace RadicalSieve.Packing
open Finset Real Pack
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {x y a b c d r : ℤ} {P R W l : ℝ}

variable {ι : Type} {s : Finset ι} {f g : ι → ℤ} {K : ℕ}

lemma rows (h : y.natAbs ≤ x.natAbs) (hx : x ≠ 0)
    (co : x.gcd y = 1) (sep : Separate s f g) (ok : ∀ i ∈ s, GoodRow x y P R (f i) (g i))
    (q : enough P R x.natAbs K) : s.card ≤ K+K+1 := by
  let T := fun r : ℤ => s.filter fun i => side x y r (f i) (g i)
  let Z := s.filter fun i => g i = 0
  have a : (T 2).card ≤ K := sector h hx co sep ok (by decide) q
  have b : (T (-2)).card ≤ K := sector h hx co sep ok (by decide) q
  have c : Z.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    exact sep i mi j mj (by rw [ei,ej,mul_zero,mul_zero])
  have sub : s ⊆ T 2 ∪ T (-2) ∪ Z := by
    intro i hi
    by_cases v : g i = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,v⟩)
    refine mem_union_left _ ?_
    rcases either h hx v (ok i hi).nonzero with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,u⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add a b)) c))

theorem from_abc (abc : Pack.ABC) : RowBound := by
  intro l lp
  obtain ⟨W₀,h,K,u⟩ := quota abc lp
  refine ⟨max (box (W₀^2)).card (K+K+1),?_⟩
  intro ι s f g x y W P R wp pp rp co xu pu lo sep ok
  by_cases big : W₀ ≤ W
  · apply le_max_of_le_right
    have w : 0 < W := by linarith
    have p : 0 < P := by linarith
    have r : 0 < R := by linarith
    have z : 0 < ht x y := lt_of_lt_of_le (by positivity) lo
    have cap (v : ℤ) (eq : ht x y = v.natAbs) :
        v ≠ 0 ∧ enough P R v.natAbs K := by
      rw [eq] at z
      have vp : 0 < v.natAbs := Nat.cast_pos.mp z
      refine ⟨Int.natAbs_pos.mp vp,?_⟩
      intro t tp c e
      exact u W P R big pp rp _ _ vp tp c (lo.trans_eq eq) (eq.symm.trans_le xu) e pu
    rcases le_total y.natAbs x.natAbs with e|e
    · obtain ⟨v,q⟩ := cap x (by
        rw [ht,← natAbs_real,← natAbs_real,max_eq_left (by exact_mod_cast e)])
      exact rows e v co sep ok q
    · obtain ⟨v,q⟩ := cap y (by
        rw [ht,← natAbs_real,← natAbs_real,max_eq_right (by exact_mod_cast e)])
      exact rows e v (by rwa [Int.gcd_comm]) (flipped sep) (fun i hi => conjugate (ok i hi)) q
  · apply le_max_of_le_left
    refine sep.card_box (fun i hi => (ok i hi).size.trans (pu.trans ?_))
    exact pow_le_pow_left₀ (by linarith) (le_of_not_ge big) 2

#print axioms from_abc
end
end RadicalSieve.Packing
