import ShrinkTent

noncomputable section
open Filter Topology DeltaLimit CenterWindow Real Finset
namespace Shrink

def jump (x : ℝ) (i n : ℕ) (y : ℝ) := height x (i+1) n y - height x i n y
def capD (i : ℕ) := slope (i+1) + slope i
def base (x : ℝ) (n : ℕ) := slope 0 / log x ^ 2 * tau n

lemma slope_pos (i : ℕ) : 0 ≤ slope i := mul_nonneg lip_nn (sq_nonneg _)

lemma step {x a b : ℝ} (hx : 1 < x) (i n : ℕ) (hab : |a-b| ≤ 1)
    {F : ℝ → ℕ → ℕ → ℝ} (h : ∀ y, |jump x i n y| ≤ F x i n) :
    jump x i n a - jump x i n b ≤ clip F capD x i n := by
  apply le_min
  · linarith only [(abs_le.mp (h a)).2,(abs_le.mp (h b)).1]
  · have ba : |b-a| ≤ 1 := by rwa [abs_sub_comm]
    unfold capD jump
    rw [add_div,add_mul]
    linarith only [move hx (i+1) n hab,move hx i n ba]

/-- A single L² envelope for each signed dyadic increment is enough.
There is no weak convergence or density reconstruction hypothesis. -/
theorem from_bands {c : ℝ} (hc : HasConstant c) (pc : 0 < c)
    {w : ℝ → ℝ} (pw : ∀ᶠ x in atTop, 0 < w x) (tw : Tendsto w atTop (𝓝 0))
    (m : ℝ → ℕ) (fine : Tendsto (fun x => w x * freq x (m x)) atTop atTop)
    (F : ℝ → ℕ → ℕ → ℝ) (g : ℕ → ℝ) (hg : Summable g)
    (bands : ∀ᶠ x in atTop, ∀ i < m x,
      (∀ n ∈ Icc 1 ⌊x⌋₊, ∀ y, |jump x i n y| ≤ F x i n) ∧ size x (F x i) ≤ g i) :
    Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  let e (x : ℝ) (n : ℕ) := ∑ i ∈ range (m x), clip F capD x i n
  have sm : Tendsto (fun x => size x (e x)) atTop (𝓝 0) := by
    apply osc_cost m (fun i => add_nonneg (slope_pos _) (slope_pos _)) hg
    filter_upwards [bands] with x h i hi
    exact ⟨fun n hn => (abs_nonneg _).trans ((h i hi).1 n hn 0),(h i hi).2⟩
  have cost : Tendsto (fun x => size x (fun n => base x n + e x n)) atTop (𝓝 0) := by
    have a := (drift _ (slope_pos 0)).add sm
    rw [add_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
      (Eventually.of_forall fun _ => by unfold size; positivity)
      (Eventually.of_forall fun x => triangle _ (base x) (e x))
  apply via_noise hc pc pw tw (fun x => blur x (m x))
    ((eventually_gt_atTop (1:ℝ)).mono fun _ hx => Tent.prob (freq_pos hx _))
    (fun _ hd => tails fine hd) _ cost
  filter_upwards [bands,eventually_gt_atTop (1:ℝ)] with x h hx n hn a b hab
  have s := sum_le_sum (s:=range (m x)) (fun i hi =>
    step hx i n hab (F:=F) ((h i (mem_range.mp hi)).1 n hn))
  rw [sum_sub_distrib] at s
  unfold jump at s
  rw [sum_range_sub (fun i => height x i n a),sum_range_sub (fun i => height x i n b)] at s
  change height x (m x) n a - height x (m x) n b ≤ base x n + e x n
  unfold base e
  linarith only [s,move hx 0 n hab]

#print axioms from_bands
end Shrink
