import TripleTentSupport
namespace TripleCount.Tent
open Real Finset TripleEntropy
noncomputable section
variable {v ε ξ w : ℝ} {N K : ℕ}

def high (w : ℝ) := log 3 - 2*w
def low (v w : ℝ) := 1/v + 2*w
def firstSize (v w : ℝ) (N K : ℕ) :=
  factor w (high w) (L N/2) (baseline v K) (bendIndex v K)
def lastSize (v w : ℝ) (N K : ℕ) :=
  factor w (low v w) (L N/2) (baseline v K) (bendIndex v K)
def schedule (v w : ℝ) (N K : ℕ) (i : ℕ) :=
  mapMean w (1/v) (log 3) (firstSize v w N K) (lastSize v w N K) (baseline v K i)

structure Localized (v w ξ : ℝ) (K : ℕ) : Prop where
  first : 0 < mass w (high w) (baseline v K) (bendIndex v K)
  last : 0 < mass w (low v w) (baseline v K) (bendIndex v K)
  beginAt : ∀ k < bendIndex v K, 0 < pulse w (high w) (baseline v K k) →
    (3/2+ξ)*K ≤ (k:ℝ)
  split : ∃ j ≤ bendIndex v K,
    (∀ i < j, pulse w (low v w) (baseline v K i) = 0) ∧
    (∀ i ∈ Ico j (bendIndex v K), pulse w (high w) (baseline v K i) = 0)

theorem adjusted (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hk : 0 < K) (ht : 0 < T N) (hl : 0 ≤ L N) (pt : T N ≤ 2*duration N)
    (nearby : near v (duration N) K) (px : 0 < ξ) (loc : Localized v w ξ K)
    (t : Tight w (1/v) (log 3) (firstSize v w N K) (lastSize v w N K) ε) :
    Adjusted v ε ξ (slack v) N K (schedule v w N K) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have matchRef (i : ℕ) (hi : i < bendIndex v K) : baseline v K i = reference K i := by
    simp only [baseline,hi,↓reduceIte,baseBefore hv eq hk hi]
  refine ⟨?_,(mono t.pu t.pv t.sm).comp_antitone (baseMono hk v),?_,?_,?_⟩
  · simp only [schedule,baseline,lt_self_iff_false,↓reduceIte,t.left];rw [one_div,inv_inv]
  · intro i
    rw [mul_comm,←div_le_iff₀ vp]
    exact (t.bounds (baseBand hv hk i)).1
  · intro i
    exact (t.bounds (baseBand hv hk i)).2.trans (by linarith [log_three_lt_d9])
  obtain ⟨j,jr,before,after⟩ := loc.split
  obtain ⟨zero,peak,back⟩ := plateau (h:=L N/2) jr loc.first loc.last before after
  refine ⟨j,_,jr,?_,zero,peak,back,?_,?_,support hv eq ht hl pt nearby px loc.first loc.beginAt⟩
  · intro i hi
    rw [←matchRef i hi]
    exact slot i
  · intro i hi
    rw [←matchRef i (hi.trans_le jr),one_div (log 3)]
    exact t.early (baseBand hv hk i) (before i hi)
  · intro i hi
    rw [←matchRef i (mem_Ico.mp hi).2]
    have a := t.late (baseBand hv hk i) (after i hi)
    rw [one_div,inv_inv] at a
    simpa only [schedule,one_div] using a
end
end TripleCount.Tent
#print axioms TripleCount.Tent.adjusted
