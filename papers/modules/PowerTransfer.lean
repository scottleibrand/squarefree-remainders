import PowerScale

/-! One exception-set calculation works for any proposed odd-input profile. -/
namespace PowerCounts
open AllMultipleQuestion Representation Finset
open scoped Classical
noncomputable section
variable {k N : ℕ} {η : ℝ} {F G P : ℕ → Prop}

private def hits (F : ℕ → Prop) (X : ℕ) := (Ioc 0 X).filter F

lemma pullback (hf : negligible F) (hg : negligible G)
    (lift : ∀ n, 0 < n → N ≤ n → P n →
      (¬4 ∣ n ∧ F (core n)) ∨ (4 ∣ n ∧ G (core n))) :
    negligible P := by
  intro ε ep
  obtain ⟨A,ap,ha⟩ := hf ε ep
  obtain ⟨B,bp,hb⟩ := hg ε ep
  refine ⟨N+A+A+B,by positivity,?_⟩
  intro X xp
  have sub : hits P X ⊆ range N ∪ hits F X ∪ (hits F X).image (fun m => 2*m) ∪
      (hits G X).image (fun m => 2*m+2) := by
    intro n hn
    obtain ⟨h,bad⟩ := mem_filter.mp hn
    obtain ⟨pos,up⟩ := mem_Ioc.mp h
    by_cases sm : n < N
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.mpr sm)))
    have sel := lift n pos (by omega) bad
    obtain ⟨odd,split⟩ := cases_core pos
    have mx : core n ∈ Ioc 0 X := by rw [Nat.odd_iff] at odd;exact mem_Ioc.mpr (by omega)
    rcases split with ⟨eq,d⟩|⟨eq,d⟩|⟨eq,d⟩
    · have hF : F (core n) := (sel.resolve_right fun g => d g.1).2
      have pn : F n := eq.symm ▸ hF
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,pn⟩)))
    · have hF : F (core n) := (sel.resolve_right fun g => d g.1).2
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_,mem_filter.mpr ⟨mx,hF⟩,eq.symm⟩))
    have hG := (sel.resolve_left fun f => f.1 d).2
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mx,hG⟩,eq.symm⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card_image_le)) card_image_le))
  rw [card_range] at le
  have p : 1 ≤ (X:ℝ)^((423:ℝ)/709+ε) := Real.one_le_rpow (by exact_mod_cast xp) (by positivity)
  refine (Nat.cast_le (α:=ℝ) |>.mpr le).trans ?_
  push_cast
  unfold hits
  linarith only [ha X xp,hb X xp,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) N)]

def liftProfile (f : ℕ → ℕ → ℝ) (k n : ℕ) := f (dimension k n) (core n)

theorem lift_law (f : ℕ → ℕ → ℝ) (hk : 0 < k) (pos : 0 < η)
    (err : ∀ d, k-1 ≤ d → d ≤ k → negligible
      (fun m => Odd m ∧ η/2 < |actual d m - f d m|)) :
    negligible (fun n => η < |frequency k n - liftProfile f k n|) := by
  obtain ⟨N,good⟩ := threshold k (show 0 < η/2 by positivity)
  refine pullback (N:=N) (err k (by omega) le_rfl) (err (k-1) le_rfl (by omega)) ?_
  intro n hn large bad
  obtain ⟨size,cap⟩ := good n large
  have e : η/2 < |actual (dimension k n) (core n) - f (dimension k n) (core n)| := by
    unfold liftProfile at bad
    linarith only [bad,scale hk hn size cap,abs_sub_le (frequency k n)
      (actual (dimension k n) (core n)) (f (dimension k n) (core n))]
  have odd := (cases_core hn).1
  by_cases div : 4 ∣ n
  · rw [dimension,ite_eq_left div] at e
    exact Or.inr ⟨div,odd,e⟩
  rw [dimension,ite_eq_right div] at e
  exact Or.inl ⟨div,odd,e⟩

#print axioms lift_law
end
end PowerCounts
