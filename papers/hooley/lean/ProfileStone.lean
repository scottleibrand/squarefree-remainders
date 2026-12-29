import ProfileMean
import ProfileState

/-! A compact method of moments. Keeping a free monomial factor in the
induction makes multiplication legitimate. Convergence of expectations
by itself is not preserved under products. -/
noncomputable section
open Filter Topology Finset
namespace DivisorProfile

def Joint : Prop := ∀ J : List ℕ, ∃ c : ℝ,
    Tendsto (fun x => average x fun n => (J.map (moment x n)).prod) atTop (𝓝 c)

private def coord (j : ℕ) : C(Space,ℝ) :=
  ⟨fun s => s j, (continuous_apply j).subtype_val⟩

private def tests := Algebra.adjoin ℝ (Set.range coord)

private lemma sep : tests.SeparatesPoints := by
  intro s t hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨_,⟨coord j,Algebra.subset_adjoin (Set.mem_range_self j),rfl⟩,
    fun e => hj (Subtype.ext e)⟩

private def good (g : Space → ℝ) : Prop :=
  ∀ J : List ℕ, ∃ c : ℝ, Tendsto (fun x => average x fun n =>
    g (point x n) * (J.map (moment x n)).prod) atTop (𝓝 c)

private lemma stable (f : C(Space,ℝ)) (hf : f ∈ tests) :
    ∀ g : Space → ℝ, good g → good (fun s => g s * f s) := by
  unfold tests at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨j,rfl⟩ := h
    intro g hg J
    obtain ⟨c,hc⟩ := hg (j :: J)
    refine ⟨c,hc.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with x hx
    refine average_congr fun n hn => ?_
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    rw [show coord j (point x n) = moment x n j from point_val (valid_of_mem hx hn) j]
  | algebraMap r =>
    intro g hg J
    obtain ⟨c,hc⟩ := hg J
    refine ⟨r*c,(hc.const_mul r).congr fun x => ?_⟩
    rw [← average_mul]
    refine average_congr fun n _ => ?_
    simp only [show ∀ s : Space, (algebraMap ℝ C(Space,ℝ) r) s = r from fun _ => rfl]
    ring
  | add f k _ _ hf hk =>
    intro g hg J
    obtain ⟨c,hc⟩ := hf g hg J
    obtain ⟨d,hd⟩ := hk g hg J
    refine ⟨c+d,(hc.add hd).congr fun x => ?_⟩
    rw [← average_add]
    refine average_congr fun n _ => ?_
    simp only [ContinuousMap.add_apply]
    ring
  | mul f k _ _ hf hk =>
    intro g hg
    simpa only [mul_assoc,ContinuousMap.mul_apply] using
      hk (fun s => g s * f s) (hf g hg)

theorem continuous_limit (hm : Joint) {f : Space → ℝ} (hf : Continuous f) :
    ∃ c : ℝ, Tendsto (fun x => average x fun n => f (point x n)) atTop (𝓝 c) := by
  have hg : good (fun _ => 1) := by simpa only [good,one_mul,Joint] using hm
  apply by_approx
  intro ε hε
  obtain ⟨g,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    tests sep f hf ε hε
  refine ⟨fun x => average x fun n => (g : C(Space,ℝ)) (point x n),?_,?_⟩
  · simpa only [one_mul,List.map_nil,List.prod_nil,mul_one] using
      stable g g.property (fun _ => 1) hg []
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine average_dist hx fun n _ => ?_
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (h _).le

#print axioms continuous_limit
end DivisorProfile
