import ProfileMean
import ProfileState

/-! Density of tests for any property closed under real linear combinations.
The multiplication step keeps a free monomial, since limits of averages
alone do not determine limits of averages of products. -/
noncomputable section
open Filter Topology Finset
namespace DivisorProfile

def monoTest (J : List ℕ) (s : Space) : ℝ := (J.map fun j => (s j : ℝ)).prod

lemma mono_cont (J : List ℕ) : Continuous (monoTest J) := by
  induction J with
  | nil => exact continuous_const
  | cons j J ih => exact (continuous_apply j).subtype_val.mul ih

lemma mono_eval {x n : ℕ} (h : Valid x n) (J : List ℕ) :
    monoTest J (point x n) = (J.map (moment x n)).prod := by
  simp only [monoTest,point_val h]

private def coord (j : ℕ) : C(Space,ℝ) :=
  ⟨fun s => s j, (continuous_apply j).subtype_val⟩

private def tests := Algebra.adjoin ℝ (Set.range coord)

private lemma sep : tests.SeparatesPoints := by
  intro s t hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact ⟨_,⟨coord j,Algebra.subset_adjoin (Set.mem_range_self j),rfl⟩,
    fun e => hj (Subtype.ext e)⟩

def LinearTest (ok : (Space → ℝ) → Prop) : Prop :=
  (∀ f g, ok f → ok g → ok (fun s => f s + g s)) ∧
  (∀ (r : ℝ) f, ok f → ok (fun s => r * f s))

private def good (ok : (Space → ℝ) → Prop) (g : Space → ℝ) : Prop :=
  ∀ J : List ℕ, ok (fun s => g s * monoTest J s)

private lemma stable {ok : (Space → ℝ) → Prop} (ho : LinearTest ok)
    (f : C(Space,ℝ)) (hf : f ∈ tests) :
    ∀ g : Space → ℝ, good ok g → good ok (fun s => g s * f s) := by
  unfold tests at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨j,rfl⟩ := h
    intro g hg J
    simpa only [monoTest,List.map_cons,List.prod_cons,mul_assoc,coord,
      ContinuousMap.coe_mk] using hg (j :: J)
  | algebraMap r =>
    intro g hg J
    have h := ho.2 r _ (hg J)
    change ok (fun s => g s * r * monoTest J s)
    simpa only [mul_assoc,mul_left_comm (g _) r] using h
  | add f k _ _ hf hk =>
    intro g hg J
    simpa only [ContinuousMap.add_apply,mul_add,add_mul] using
      ho.1 _ _ (hf g hg J) (hk g hg J)
  | mul f k _ _ hf hk =>
    intro g hg
    simpa only [mul_assoc,ContinuousMap.mul_apply] using
      hk (fun s => g s * f s) (hf g hg)

theorem dense_tests {ok : (Space → ℝ) → Prop} (ho : LinearTest ok)
    (hm : ∀ J, ok (monoTest J)) {f : Space → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Space → ℝ, ok g ∧ ∀ s, |f s - g s| ≤ ε := by
  have hg : good ok (fun _ => 1) := by simpa only [good,one_mul] using hm
  obtain ⟨g,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    tests sep f hf ε he
  refine ⟨(g : C(Space,ℝ)),?_,fun s => ?_⟩
  · simpa only [one_mul,monoTest,List.map_nil,List.prod_nil,mul_one] using
      stable ho g g.property (fun _ => 1) hg []
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (h _).le

#print axioms dense_tests
end DivisorProfile
