import AtomPerfect

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

def late (B X : ℕ) :=
  (range (X+1)).filter fun p => Allowed p ∧ B < p ∧ p^2 ≤ X

lemma late_small (su : Summable weight) (ep : 0 < ε) :
    ∃ D, ∀ B ≥ D, ∀ X, (∑ p ∈ late B X, weight p) ≤ ε := by
  obtain ⟨J,h⟩ := summable_iff_vanishing_norm.mp su ε ep
  refine ⟨J.sup id,fun B big X => ?_⟩
  have dis : Disjoint (late B X) J := disjoint_left.mpr (fun p hp hj =>
    (mem_filter.mp hp).2.2.1.not_ge ((le_sup (f:=id) hj).trans big))
  have l := h _ dis
  rw [norm_of_nonneg (sum_nonneg fun _ _ => weight_nn _)] at l
  exact l.le

lemma perfect_low (B X : ℕ) (xp : 0 < X) :
    Branch.freq X (clean B) ≤ allRate X + 1/(X:ℝ) + 2*(∑ p ∈ late B X, weight p) := by
  let E := excess X (clean B) perfect
  let U := E.filter (fun n => 1 < n)
  let A := fun p => (Ioc 0 X).filter (fun n => n%p^2 ∈ labels allIdx p)
  have sub : E ⊆ {1} ∪ U := by
    intro n hn
    have := (mem_Ioc.mp (mem_filter.mp hn).1).1
    by_cases eq : n = 1
    · exact mem_union_left _ (mem_singleton.mpr eq)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,by omega⟩)
  have n0 : size E ≤ 1+size U := by
    have le := size_mono sub
    refine le.trans ?_
    unfold size
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_union_le ({1} : Finset ℕ) U)
  have cover (n) (hn : n ∈ U) : ∃ p ∈ late B X, n ∈ A p := by
    obtain ⟨e,big⟩ := mem_filter.mp hn
    obtain ⟨h,f,no⟩ := mem_filter.mp e
    obtain ⟨p,ap,l,small,a⟩ := missing f big no
    have g := small.trans (mem_Ioc.mp h).2
    have lo := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans g
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le lo),ap,l,g⟩,
      mem_filter.mpr ⟨h,a⟩⟩
  have h (p) (hp : p ∈ late B X) : size (A p) ≤ 2*X*weight p := by
    obtain ⟨_,ap,_,mx⟩ := mem_filter.mp hp
    rw [weight_eq ap,prob,← Nat.cast_pow]
    exact residue_count (pow_pos ap.1.pos _) mx _
  have large : size U ≤ 2*X*(∑ p ∈ late B X, weight p) := by
    rw [mul_sum]
    exact (coverCard A cover).trans (sum_le_sum h)
  apply (freq_excess X (clean B) perfect).trans
  change allRate X + size E/(X:ℝ) ≤ _
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    (n0.trans (add_le_add le_rfl large)) (by positivity : (0:ℝ) ≤ X))).trans_eq ?_
  field_simp
  ring

theorem perfect_limit : ∃ c : ℝ, 0 ≤ c ∧ Tendsto allProduct atTop (𝓝 c) ∧
    Tendsto allRate atTop (𝓝 c) ∧ (0 < c ↔ Summable weight) := by
  obtain ⟨c,nnc,lim,iffc⟩ := product_limit
  refine ⟨c,nnc,lim,?_,iffc⟩
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have dp : 0 < ε/8 := by positivity
  have tails : ∃ D : ℕ, ∀ B ≥ D, ∀ X, c = 0 ∨
      (∑ p ∈ late B X, weight p) ≤ ε/8 := by
    by_cases e : c = 0
    · exact ⟨0,fun _ _ _ => Or.inl e⟩
    obtain ⟨D,h⟩ := late_small (iffc.mp (nnc.lt_of_ne (Ne.symm e))) dp
    exact ⟨D,fun B hb X => Or.inr (h B hb X)⟩
  obtain ⟨D,u⟩ := tails
  obtain ⟨B,ge,near⟩ := ((eventually_ge_atTop D).and
    (Metric.tendsto_nhds.mp lim _ dp)).exists
  rw [Real.dist_eq,abs_lt] at near
  filter_upwards [eventually_gt_atTop 0,clean_rate B dp,ratio_small (2^(B^2)) dp,
    ratio_small 1 dp] with X xp bd small one
  rw [Nat.cast_one] at one
  rw [Real.dist_eq,abs_lt]
  constructor
  · rcases u B ge X with rfl|l
    · have t : 0 ≤ allRate X := Branch.freq_nn X perfect
      linarith
    linarith only [perfect_low B X xp,l,(abs_le.mp bd).1,near.1,ep,one]
  linarith only [perfect_up B X,small,(abs_le.mp bd).2,near.2,ep]

end
end LocalLaw
