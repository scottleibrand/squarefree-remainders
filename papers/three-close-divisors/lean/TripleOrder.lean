import TripleEndpoint
namespace TripleCount
open Real Filter Finset
noncomputable section

def T (N : ℕ) := log (log N)
def L (N : ℕ) := log (T N)
def price (β C p : ℝ) (N : ℕ) := β*T N + C * (T N)^((1:ℝ)/3) + p*L N

theorem logLimit : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem tLimit : Tendsto T atTop atTop := tendsto_log_atTop.comp logLimit
theorem lLimit : Tendsto L atTop atTop := tendsto_log_atTop.comp tLimit

/-- A geometric upper estimate. Only real interval weights occur here. -/
def Upper (cost s : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ P a b F, BoxFamily w (2*log N) P a b F →
      (∑ S ∈ F, ∏ i ∈ S, (b i-a i)/b i) ≤ log N * exp (-cost N + ε*s N)

/-- A geometric lower estimate. Each cell set needs only one witness.
The label map for the mesh can be defined on all natural numbers. -/
def Lower (cost s : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ a b r F, Mesh a b r (L N) ∧ (∀ I ∈ F, good a b A N (L N) I) ∧
      log N * exp (-cost N - ε*s N) ≤ ∑ I ∈ F, volume a b I

theorem arithmetic {cost s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (low : Lower cost s) (high : Upper cost s) :
    Band exceptions (fun N => log N - cost N) s := by
  intro A ha ε he
  obtain ⟨K,hk,boxes⟩ := upperBoxes ha
  have half : 0 < ε/2 := by positivity
  filter_upwards [boxes, low A ha _ half, high (log A / 2) (half_pos (log_pos ha)) _ half,
    lLimit.eventually lowerMesh,lLimit.eventually (eventually_ge_atTop 0),
    logLimit.eventually (eventually_ge_atTop (128*A)),eventually_ge_atTop 2,
    hs.eventually (eventually_ge_atTop (log K / (ε/2))),
    hs.eventually (eventually_ge_atTop ((log 4+12) / (ε/2)))] with N hb hl hu hm hL hn hn2 sk sl
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have pl : 0 < log N := by linarith
  obtain ⟨a,b,r,F,mesh,ok,lo⟩ := hl
  obtain ⟨P,u,v,G,fam,up⟩ := hb
  constructor
  · have j := (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (N:ℝ)/(4*log N))).trans
      (hm mesh ha hn2 hn F ok)
    have d : 12/exp (L N) ≤ 12 := by
      rw [div_le_iff₀ (exp_pos _)]
      linarith [one_le_exp_iff.mpr hL]
    apply le_of_mul_le_mul_left _ (exp_pos (12 / exp (L N)))
    apply le_trans _ j
    rw [← exp_add,show (N:ℝ)/(4*log N) * (log N * exp (-cost N - ε/2*s N)) =
      exp (log N - log 4 + (-cost N - ε/2*s N)) by
        rw [exp_add,exp_sub (log N) (log 4),exp_log pn,exp_log (by norm_num : (0:ℝ)<4)];field_simp]
    rw [exp_le_exp]
    linarith [(div_le_iff₀ half).mp sl]
  · apply le_of_mul_le_mul_right _ pl
    apply (up.trans (mul_le_mul_of_nonneg_left (hu _ _ _ _ fam) (by positivity))).trans
    rw [show K * (N:ℝ) * (log N * exp (-cost N + ε/2*s N)) =
        exp (log K + log N + (-cost N + ε/2*s N)) * log N by
          rw [exp_add (log K + log N), exp_add (log K) (log N),exp_log hk,exp_log pn];ring]
    apply mul_le_mul_of_nonneg_right _ pl.le
    rw [exp_le_exp]
    linarith [(div_le_iff₀ half).mp sk]

theorem leading {β : ℝ} (lo : Lower (fun N => β*T N) T)
    (hi : Upper (fun N => β*T N) T) :
    Band exceptions (fun N => log N - β*T N) T := arithmetic tLimit lo hi

theorem power {β C p : ℝ} (lo : Lower (price β C p) L)
    (hi : Upper (price β C p) L) :
    Band exceptions (fun N => log N - price β C p N) L := arithmetic lLimit lo hi
end
end TripleCount
#print axioms TripleCount.leading
#print axioms TripleCount.power
