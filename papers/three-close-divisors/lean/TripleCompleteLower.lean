import TripleShapeCost

/- The arithmetic lower bound alone. No upper bound, chosen profile,
   probability comparison or quantitative prime supply remains an input. -/
namespace TripleCount
open Real Filter Finset TripleEntropy
open StefPrime (delta)
open scoped Classical
noncomputable section

theorem lowerOnly {cost : ℕ → ℝ} (low : Lower cost L)
    {A : ℝ} (ha : 1 < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, exp (log N - cost N - ε*L N) ≤ ((exceptions A N).card:ℝ) := by
  have half : 0 < ε/2 := by positivity
  filter_upwards [low A ha _ half,lLimit.eventually lowerMesh,lLimit.eventually (eventually_ge_atTop 0),
    logLimit.eventually (eventually_ge_atTop (128*A)),eventually_ge_atTop 2,
    lLimit.eventually (eventually_ge_atTop ((log 4+12) / (ε/2)))] with N hl hm hL hn hn2 sl
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have pl : 0 < log N := by linarith
  obtain ⟨a,b,r,F,mesh,ok,lo⟩ := hl
  have j := (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (N:ℝ)/(4*log N))).trans
    (hm mesh ha hn2 hn F ok)
  have d : 12/exp (L N) ≤ 12 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [one_le_exp_iff.mpr hL]
  apply le_of_mul_le_mul_left _ (exp_pos (12 / exp (L N)))
  apply le_trans _ j
  rw [← exp_add,show (N:ℝ)/(4*log N) * (log N * exp (-cost N - ε/2*L N)) =
    exp (log N - log 4 + (-cost N - ε/2*L N)) by
      rw [exp_add,exp_sub (log N) (log 4),exp_log pn,exp_log (by norm_num : (0:ℝ)<4)];field_simp]
  rw [exp_le_exp]
  linarith [(div_le_iff₀ half).mp sl]

theorem geometricLower {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    Lower (price (leadingCost v) (airyCost v) (polynomial v)) L :=
  cellsLower hv eq (Shape.cells hv eq)

def bound (v ε : ℝ) (N : ℕ) :=
  exp (log N - price (leadingCost v) (airyCost v) (polynomial v) N - ε*L N)

theorem integerLower {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    {A ε : ℝ} (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, bound v ε N ≤ ((exceptions A N).card:ℝ) ∧
      bound v ε N ≤ ((strict A N).card:ℝ) ∧
      bound v ε N ≤ (((Ioc 0 N).filter fun n => delta (log A) n ≤ 2).card:ℝ) := by
  have low := geometricLower hv eq
  filter_upwards [lowerOnly low ha he,lowerOnly low (show 1 < A+1 by linarith) he] with N e u
  have h : exceptions A N = (Ioc 0 N).filter (fun n => delta (log A) n ≤ 2) := by
    classical
    ext n
    simp only [mem,mem_filter,mem_Ioc]
    apply and_congr_right
    intro m
    rw [hooley m.1,exp_log (by linarith : 0 < A)]
  rw [←h]
  exact ⟨e,u.trans (by exact_mod_cast card_le_card (bracket A N).1),e⟩

/-- The same root and coefficients work simultaneously for all fixed
ratios, with an eventual cutoff allowed to depend on ratio and slack. -/
theorem completeLower :
    ∃ v ∈ Set.Ioo (1/log 3) 1, equation v = 0 ∧ 0 < leadingCost v ∧
    ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, bound v ε N ≤ ((exceptions A N).card:ℝ) ∧
        bound v ε N ≤ ((strict A N).card:ℝ) ∧
        bound v ε N ≤ (((Ioc 0 N).filter fun n => delta (log A) n ≤ 2).card:ℝ) := by
  obtain ⟨v,hv,eq,p,_⟩ := costRoot
  exact ⟨v,hv,eq,p,fun _ ha _ he => integerLower hv eq ha he⟩

theorem upperSuffices {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (u : Upper (price (leadingCost v) (airyCost v) (polynomial v)) L) :
    Band exceptions (fun N => log N - price (leadingCost v) (airyCost v) (polynomial v) N) L :=
  power (geometricLower hv eq) u
end
end TripleCount
#print axioms TripleCount.geometricLower
#print axioms TripleCount.integerLower
#print axioms TripleCount.completeLower
#print axioms TripleCount.upperSuffices
