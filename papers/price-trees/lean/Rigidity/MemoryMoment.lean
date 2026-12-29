import Rigidity.MemoryImage

/-! Internal-edge certificates imply a uniform moment bound
for every finite exact-price optimum. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {L : SplitRows k} {p : Prices k} {u v w : Slot k}
  {I : Type} {A : I → Type} {M : SpectralRows I A} {c : I → ℝ} {z s d : ℝ}

theorem MemoryImage.moment (D : MemoryImage M L p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : ∀ v, 1 ≤ p v) (hs : 0 < s) (hv : ∀ x, 0 < c x)
    {C g : ℝ} (hg : 0 < g) (hm : ∀ i, c i ≤ C)
    (hgap : ∀ i a, g ≤ c i - M.row s c i a) :
    ∑ i, (p i)^(-s) ≤ C/g := by
  let u : Slot k := ⟨0,by omega⟩
  let f (v : Slot k) := (p v)^(-s)*c (D.state v)
  have hpos (i) := zero_lt_one.trans_le (hp i)
  have h (i) : (p i)^(-s)*g ≤ f i - ∑ j ∈ memoryChildren L i, f j := by
    apply le_trans (mul_le_mul_of_nonneg_left (hgap (D.state i) (D.action i))
      (rpow_nonneg (hpos i).le (-s)))
    rw [mul_sub]
    exact sub_le_sub_left (D.row hc hpos hs hv _) _
  have ht := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←sum_mul,sum_sub_distrib,memory_children_sum f L u rfl,sub_sub_cancel] at ht
  apply (le_div_iff₀ hg).mpr
  exact ht.trans ((mul_le_of_le_one_left (hv _).le
    (rpow_le_one_of_one_le_of_nonpos (hp u) (neg_nonpos.mpr hs.le))).trans (hm _))

variable [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem memoryEmbedding.moment (h : memoryEmbedding M) (hs : 0 < s)
    (hM : M.value s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ p : Prices k,
      (∀ i, 1 ≤ p i) ∧ beta k = 1/(1+∑ i, p i) ∧ ∑ i, (p i)^(-s) ≤ C := by
  obtain ⟨c,hc,hh⟩ := M.strict_iff.mpr hM
  have : Nonempty (Sigma A) := ⟨⟨Classical.arbitrary I,Classical.arbitrary _⟩⟩
  let f (x : Sigma A) := c x.1 - M.row s c x.1 x.2
  obtain ⟨u,_,hu⟩ := univ.exists_max_image c univ_nonempty
  obtain ⟨v,_,hv⟩ := univ.exists_min_image f univ_nonempty
  have hg : 0 < f v := sub_pos.mpr (hh v.1 v.2)
  refine ⟨c u / f v,div_pos (hc u) hg,?_⟩
  intro k hk
  obtain ⟨L,p,hL,S,he,_⟩ := sharpBetaMinimum hk
  obtain ⟨D⟩ := h hk L p hL S he
  exact ⟨p,S.base,he,D.moment hk hL S.base hs hc hg
    (fun j => hu _ (mem_univ j)) (fun i a => hv ⟨i,a⟩ (mem_univ _))⟩

end
end Rigidity
