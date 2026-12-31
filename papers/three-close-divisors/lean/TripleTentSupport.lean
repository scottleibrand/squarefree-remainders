import TripleTentEnds
namespace TripleCount.Tent
open Real Finset TripleEntropy
noncomputable section
variable {v w a b ξ : ℝ} {d : ℕ → ℝ} {K N i r : ℕ}

def slack (v : ℝ) := log (2/centre v)/2

lemma baseBand (hv : v ∈ Set.Ioo (1/log 3) 1) (hk : 0 < K) (i : ℕ) :
    baseline v K i ∈ Set.Icc (1/v) (log 3) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have p : 1/v ≤ log 3 := (div_le_iff₀ vp).mpr (by linarith [(div_lt_iff₀ g).mp hv.1])
  unfold baseline baseMean
  split
  · exact ⟨le_max_left _ _,max_le p ((meanEdges hk i).2.trans (flatCeiling _))⟩
  · exact ⟨le_rfl,p⟩

lemma active {u t : ℝ} (p : 0 ≤ t) (h : 0 < shift w a b u t d i) :
    ∃ k < i, 0 < pulse w a (d k) := by
  by_contra! bad
  have f : mass w a d i = 0 := sum_eq_zero
    fun k hk => le_antisymm (bad k (mem_range.mp hk)) nn
  rw [shift,f,mul_zero] at h
  linarith only [h,mul_nonneg p (mass_nn w b d i)]

theorem support (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (ht : 0 < T N) (hl : 0 ≤ L N) (pt : T N ≤ 2*duration N)
    (nearby : near v (duration N) K) (px : 0 < ξ)
    (na : 0 < mass w a d r) (loc : ∀ k < r, 0 < pulse w a (d k) →
      (3/2+ξ)*K ≤ (k:ℝ)) :
    let z := shift w a b (factor w a (L N/2) d r) (factor w b (L N/2) d r) d
    ∀ i ≤ r, slack v < z i → (3/2+ξ)*K ≤ (i:ℝ) ∧ z i ≤ slack v + log i/2 := by
  intro z i hi big
  obtain ⟨_,pc,uc⟩ := centreRange hv eq
  have sl : 0 ≤ slack v := div_nonneg
    (log_nonneg ((one_le_div pc).mpr (by linarith))) (by norm_num)
  have ph : 0 ≤ L N/2 := by positivity
  have pb : 0 ≤ factor w b (L N/2) d r := div_nonneg ph (mass_nn _ _ _ _)
  obtain ⟨k,ki,f⟩ := active pb (sl.trans_lt big)
  have l := loc k (ki.trans_le hi) f
  have u : (k:ℝ) < i := by exact_mod_cast ki
  have aK : (K:ℝ) ≤ i := by
    linarith only [l,u,mul_nonneg px.le (Nat.cast_nonneg (α:=ℝ) K),Nat.cast_nonneg (α:=ℝ) K]
  have cap : T N ≤ 2/centre v * i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pc]
    linarith only [nearby.1,mul_le_mul_of_nonneg_left pt pc.le,aK]
  have p : (0:ℝ) < i := lt_of_le_of_lt (Nat.cast_nonneg _) u
  have logcap := log_le_log ht cap
  rw [log_mul (by positivity) p.ne'] at logcap
  refine ⟨l.trans u.le,(ceiling ph na i hi).trans ?_⟩
  unfold slack L
  linarith
end
end TripleCount.Tent
#print axioms TripleCount.Tent.support
