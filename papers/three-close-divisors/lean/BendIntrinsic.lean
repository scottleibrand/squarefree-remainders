import BendRectangle
import BendNovel
namespace TripleBend
open Real Filter TripleCount TripleEntropy AiryODE
noncomputable section
variable {v : ℝ} {K : ℕ}

def elbow (K : ℕ) := ⌊(3:ℝ)/2*K⌋₊+1
def spanSize (v : ℝ) (K : ℕ) := bendIndex v K - elbow K
def height (v : ℝ) (K : ℕ) := root3 K / root3 (centre v)

lemma rootPos {x : ℝ} (p : 0 < x) : 0 < root3 x := by unfold root3;positivity

lemma cubeHeight (h : RootRate v) (K : ℕ) : (height v K)^3 = (K:ℝ) / centre v := by
  rw [height,div_pow,root3_pow (Nat.cast_nonneg _),root3_pow (positiveCentre h).le]

lemma heightTop (h : RootRate v) : Tendsto (height v) atTop atTop :=
  ((tendsto_rpow_atTop (show 0 < ((↑(3:ℕ):ℝ)⁻¹) by positivity)).comp
    tendsto_natCast_atTop_atTop).atTop_div_const (rootPos (positiveCentre h))

lemma elbowSize (K : ℕ) : 3/2*(K:ℝ) < elbow K ∧ (elbow K : ℝ) ≤ 3/2*K+1 := by
  rw [elbow,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (by positivity)) _⟩

lemma endSize (h : RootRate v) (K : ℕ) :
    TripleEntropy.join v * K - 1 < (bendIndex v K:ℝ) ∧
      (bendIndex v K:ℝ) ≤ TripleEntropy.join v * K := by
  have j : 0 < TripleEntropy.join v := by linarith [h.cut.1]
  rw [←cutExact,CapHistory.horizon]
  exact ⟨sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _),Nat.floor_le (by positivity)⟩

lemma sizeCap (h : RootRate v) (K : ℕ) : (bendIndex v K:ℝ) ≤ 2*K :=
  (endSize h K).2.trans (mul_le_mul_of_nonneg_right (by linarith [h.cut.2]) (Nat.cast_nonneg _))

lemma elbowLower (k : 0 < K) : 3/2 ≤ node K (elbow K) :=
  (le_div_iff₀ (by positivity : 0 < (K:ℝ))).mpr (elbowSize K).1.le

theorem spanWide (h : RootRate v) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ elbow K ≤ bendIndex v K ∧
      (height v K)^2 ≤ (spanSize v K:ℝ) := by
  let g := TripleEntropy.join v - 3/2
  have a : 0 < g := sub_pos.mpr h.cut.1
  have p := positiveCentre h
  filter_upwards [eventually_gt_atTop (0:ℕ),(heightTop h).eventually
    (eventually_ge_atTop (max 1 (3/(g*centre v))))] with K k t
  obtain ⟨l,s⟩ := max_le_iff.mp t
  have q : 3 * (height v K)^2 ≤ g * K := by
    have e := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos a p)).mp s)
      (sq_nonneg (height v K))
    have z : centre v * (height v K)^3 = K := by rw [cubeHeight h,mul_div_cancel₀ _ p.ne']
    linarith only [e,congrArg (fun x => g*x) z]
  have u : 1 ≤ (height v K)^2 := one_le_pow₀ l
  have d : (height v K)^2 ≤ (bendIndex v K:ℝ)-elbow K := by
    unfold g at q;linarith only [u,q,(elbowSize K).2,(endSize h K).1]
  have e := Nat.cast_le (α:=ℝ) |>.mp (show (elbow K:ℝ) ≤ bendIndex v K by linarith)
  exact ⟨k,e,by rw [spanSize,Nat.cast_sub e]; exact d⟩

end
end TripleBend
#print axioms TripleBend.heightTop
#print axioms TripleBend.spanWide
