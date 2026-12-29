import ProfileTests

/-! A compact method of moments that does not presuppose a limiting law. -/
noncomputable section
open Filter Topology Finset
namespace DivisorProfile

def Joint : Prop := ∀ J : List ℕ, ∃ c : ℝ,
    Tendsto (fun x => average x fun n => (J.map (moment x n)).prod) atTop (𝓝 c)

theorem continuous_limit (hm : Joint) {f : Space → ℝ} (hf : Continuous f) :
    ∃ c : ℝ, Tendsto (fun x => average x fun n => f (point x n)) atTop (𝓝 c) := by
  let ok := fun g : Space → ℝ => ∃ c : ℝ,
    Tendsto (fun x => average x fun n => g (point x n)) atTop (𝓝 c)
  have ho : LinearTest ok := by
    constructor
    · rintro g k ⟨c,hc⟩ ⟨d,hd⟩
      exact ⟨c+d,(hc.add hd).congr fun x => (average_add x _ _).symm⟩
    · rintro r g ⟨c,hc⟩
      exact ⟨r*c,(hc.const_mul r).congr fun x => (average_mul x _ _).symm⟩
  have h : ∀ J, ok (monoTest J) := by
    intro J
    obtain ⟨c,hc⟩ := hm J
    refine ⟨c,hc.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact average_congr fun n hn => (mono_eval (valid_of_mem hx hn) J).symm
  apply by_approx
  intro ε hε
  obtain ⟨g,hg,he⟩ := dense_tests ho h hf hε
  refine ⟨fun x => average x fun n => g (point x n),hg,?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact average_dist hx fun n _ => he _

#print axioms continuous_limit
end DivisorProfile
