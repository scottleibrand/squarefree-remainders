import StefPolynomial
namespace StefPrime.Compare
open Real Filter Topology Finset
noncomputable section

abbrev Value := ℝ → Finset ℕ → Grid → ℝ

/-- A local test on a live state. V includes the waiting discount.
The post-jump lower bounds need only hold throughout the disjoint
intervals fully exposed now. No assumptions on a Poisson realization. -/
structure Certificate (L w : ℝ) (V : Value) : Prop where
  nn : ∀ s ∈ Set.Icc 0 (log L), ∀ S f, 0 ≤ V s S f
  cont : ∀ S f, Apart w S f → ContinuousOn (fun t => V t S f) (Set.Icc 0 (log L))
  finish : ∀ S f, Apart w S f → exp 1 ≤ V (log L) S f
  localBound : ∀ S f, Apart w S f → ∀ t ∈ Set.Ico 0 (log L),
    ∀ R a b, Cells L R a b → Disjoint S R → ∀ g : Grid, (∀ i ∈ R, 0 ≤ g i) →
      (∀ i ∈ R, b i ≤ exp t → ∀ z ∈ Set.Ioc (a i) (b i),
        g i ≤ V t (insert i S) (Function.update f i z)) →
      ∀ r : ℝ, -(∑ i ∈ R, speed a b t i * g i) < r →
        ∃ᶠ z in 𝓝[>] t, slope (fun k => V k S f) t z < r

def Safe (w : ℝ) (a b : Grid) (S : Finset ℕ) (f : Grid) (F : Family) :=
  ∀ T ∈ F, ∀ x : Grid, (∀ i ∈ S, x i = f i) →
    (∀ i ∈ T, x i ∈ Set.Ioc (a i) (b i)) → Apart w (S ∪ T) x

variable {L w : ℝ} {R S : Finset ℕ} {a b f : Grid} {F : Family}

lemma branch {i : ℕ} (h : ∀ T ∈ F, T ⊆ R) : ∀ T ∈ child F i, T ⊆ R.erase i := by
  intro T ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  exact erase_subset_erase _ (h U (mem_filter.mp hu).1)

lemma safe_now (c : Cells L R a b) (h : ∀ T ∈ F, T ⊆ R)
    (dj : Disjoint S R) (p : Safe w a b S f F) (ne : F.Nonempty) : Apart w S f := by
  obtain ⟨T,ht⟩ := ne
  let x : Grid := fun i => if i ∈ S then f i else b i
  have old : ∀ i ∈ S, x i = f i := fun i hi => ite_eq_left hi
  have e := p T ht x old (by
    intro i hi
    have m := h _ ht hi
    have k : i ∉ S := fun u => disjoint_left.mp dj u m
    simp only [x,ite_eq_right k,Set.mem_Ioc]
    exact ⟨(c.1 i m).2.1,le_rfl⟩)
  intro U hu W hw uw
  have r := e U (hu.trans subset_union_left) W (hw.trans subset_union_left) uw
  rw [sum_congr rfl (fun i hi => old i (hu hi)),sum_congr rfl (fun i hi => old i (hw hi))] at r
  exact r

lemma safe_next (dj : Disjoint S R) (p : Safe w a b S f F)
    {i : ℕ} (hi : i ∈ R) {z : ℝ} (hz : z ∈ Set.Ioc (a i) (b i)) :
    Safe w a b (insert i S) (Function.update f i z) (child F i) := by
  intro T ht x old vals
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
  have u := mem_filter.mp hu
  have e : insert i S ∪ U.erase i = S ∪ U := by
    rw [insert_union,← union_insert,insert_erase u.2]
  rw [e]
  apply p U u.1
  · intro j hj
    have n : j ≠ i := by rintro rfl;exact disjoint_left.mp dj hj hi
    simpa [Function.update,n] using old j (mem_insert_of_mem hj)
  · intro j hj
    by_cases n : j = i
    · subst j
      rw [old i (mem_insert_self _ _),Function.update_self]
      exact hz
    exact vals j (mem_erase.mpr ⟨n,hj⟩)

/-- Backward comparison at any time, by induction on the unused indices. -/
theorem dominate {V : Value} (test : Certificate L w V) (hl : 1 ≤ L)
    (c : Cells L R a b) (h : ∀ T ∈ F, T ⊆ R) (dj : Disjoint S R)
    (p : Safe w a b S f F) (s : ℝ) (hs : s ∈ Set.Icc 0 (log L)) :
    poly a b F s ≤ V s S f := by
  induction R using Finset.strongInductionOn generalizing S F s f with
  | _ R ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · simpa [poly] using test.nn _ hs S f
    have live := safe_now c h dj p ne
    let D := V s S f - poly a b F s
    let B := fun t => poly a b F t + D
    let B' := fun t => -(∑ i ∈ R, speed a b t i * poly a b (child F i) t)
    have comp : V (log L) S f ≤ B (log L) := by
      refine image_le_of_liminf_slope_right_le_deriv_boundary
        (f:=fun t => V t S f) (B:=B) (B':=B')
        ((test.cont S f live).mono (Set.Icc_subset_Icc_left hs.1))
        (by unfold B D;linarith) (((poly_cont a b F).add continuous_const).continuousOn)
        (fun t _ => (derivative a b F R h t).add_const D)
        ?_ (show log L ∈ Set.Icc s (log L) from ⟨hs.2,le_rfl⟩)
      intro t ht
      have tt : t ∈ Set.Ico 0 (log L) := ⟨hs.1.trans ht.1,ht.2⟩
      refine test.localBound S f live t tt R a b c dj
        (fun i => poly a b (child F i) t)
        (fun i _ => poly_nn (c.sub (erase_subset i R)) (branch h) _) ?_
      intro i hi _ z hz
      have dis : Disjoint (insert i S) (R.erase i) := by
        apply disjoint_left.mpr
        intro j hj hj'
        rcases mem_insert.mp hj with rfl|m
        · exact (mem_erase.mp hj').1 rfl
        exact disjoint_left.mp dj m (mem_erase.mp hj').2
      exact ih _ (erase_ssubset hi) (c.sub (erase_subset i R)) (branch h) dis
        (safe_next dj p hi hz) t ⟨tt.1,tt.2.le⟩
    unfold B D at comp
    linarith only [test.finish S f live,poly_end c h hl,comp]

def LocalBound : Prop := ∀ w : ℝ, 0 < w → ∃ C : ℝ, 0 < C ∧
  ∀ᶠ L : ℝ in atTop, ∃ V : Value, Certificate L w V ∧
    V 0 ∅ (fun _ => 0) ≤ C * (L^(1-StefCount.beta)/(log L)^((3:ℝ)/2))

theorem boxes_of_local (m : LocalBound) : BoxBound := by
  intro w hw
  obtain ⟨C,hc,q⟩ := m w hw
  refine ⟨C,hc,?_⟩
  filter_upwards [q,eventually_ge_atTop 1] with L h hl
  obtain ⟨V,t,v⟩ := h
  intro P a b F hP sorted ok
  have c : Cells L P a b := ⟨hP,sorted⟩
  have sub : ∀ T ∈ F, T ⊆ P := fun _ ht => (ok _ ht).1
  have p : Safe w a b ∅ (fun _ => 0) F := by
    intro T ht f _ mem
    rw [empty_union]
    exact (ok _ ht).2 _ mem
  rw [← poly_zero c sub]
  exact (dominate t hl c sub (by simp) p _ ⟨le_rfl,log_nonneg hl⟩).trans v

end
end StefPrime.Compare
#print axioms StefPrime.Compare.dominate
#print axioms StefPrime.Compare.boxes_of_local
