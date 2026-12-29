import Rigidity.SliceInputs
import Rigidity.MeshProof

namespace Rigidity
open Filter Finset
open scoped Classical
noncomputable section
variable {k r : ℕ}

theorem slice_average {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (K : ℝ) (p : ∀ i, X i → ℝ) (ht : ∀ i, ∑ x, p i x = 1) (g : ∀ i, X i → ℝ) :
    (∑ x, (K*independentMass p x) * ∑ i, g i (x i)) =
      K * ∑ i, ∑ y, p i y * g i y := by
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => independentMass_marginal p ht i (g i))

theorem slice_cost_eq (F : EntropyFlag k r) (W : Fin (r+1) → RowSpace k) (b : ℝ) :
    flagPrice F W b = ∑ i, sliceCost F b i (W i) := by
  simp only [flagPrice,sliceCost,add_mul,rankCost,sum_add_distrib,reserve,ite_mul,zero_mul]
  simp

theorem meshTest_of_slices {F : EntropyFlag k r} {b τ E gap bins : ℝ}
    {Z : CellAlphabet k} {S : Finset ℕ} {label : ℕ → Fin Z.size}
    (hs : sliceTest F b Z S τ E gap bins label) : meshTest F b Z S τ E gap bins label := by
  obtain ⟨X,fx,a,p,U,K,hK,hp,ht,hU,hu,ha,hc⟩ := hs
  let _ : DecidableEq (Fin (r+1)) := fun a b => Classical.propDecidable (a = b)
  let W (x : ∀ i, X i) (i : Fin (r+1)) := U i (x i)
  let w (x : ∀ i, X i) := K * independentMass p x
  have price : max gap bins ≤ (∑ x, w x * flagPrice F (W x) b) + E := by
    simp_rw [slice_cost_eq]
    exact hc.trans_eq (congrArg (· + E)
      (slice_average K p ht (fun i y => sliceCost F b i (U i y))).symm)
  refine ⟨∀ i, X i,inferInstance,w,W,fun x => mul_nonneg hK
    (prod_nonneg fun i _ => hp _ _),?_,(le_max_left _ _).trans price,
      (le_max_right _ _).trans price,?_⟩
  · intro x
    refine ⟨?_,fun i => hU _ _⟩
    intro i j hij
    rcases hij.eq_or_lt with e|e
    · subst j; exact le_rfl
    · exact hu _ _ e _ _
  intro f hf
  let G (n : ℕ) := f (Z.law (label n)).mass (Z.rel (label n)) / n
  have hsub : univ.image a ⊆ S := by
    intro n hn
    obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hn
    exact (ha i x).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=G) hsub
    (fun n _ _ => div_nonneg (hf _ _) (Nat.cast_nonneg _)))
  rw [sum_image a.injective.injOn,Fintype.sum_sigma]
  let g (i : Fin (r+1)) (x : X i) :=
    stageLength F b i * f (F.law i) (fun s t => liftBits s - liftBits t ∈ U i x)
  change (1-τ)*(∑ x, K*independentMass p x * ∑ i, g i (x i)) ≤ _
  rw [slice_average K p ht g]
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  obtain ⟨_,hq,hl,hr⟩ := ha i x
  unfold G g
  rw [hl,hr]
  have h := mul_le_mul_of_nonneg_right hq
    (hf (F.law i) (fun s t => liftBits s - liftBits t ∈ U i x))
  simpa only [one_mul,one_div,div_eq_inv_mul,mul_assoc,mul_comm,mul_left_comm] using h

theorem mesh_of_slices (h : splitSlices) : splitMesh := by
  intro k hk r F L b hp hb hl ht hv τ hτ hu
  obtain ⟨Z,hZ⟩ := h k hk r F L b hp hb hl ht hv τ hτ hu
  refine ⟨Z,fun δ hd => ?_⟩
  obtain ⟨A,E,m,hw⟩ := hZ δ hd
  refine ⟨A,E,m,fun α hα J => ?_⟩
  filter_upwards [hw α hα J] with D hD
  obtain ⟨S,hS,hsub,hgrid⟩ := hD
  refine ⟨S,hS,hsub,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hdis,hfresh,hnext,ht⟩ := hgrid j hj
  refine ⟨N,hn,hl,hdis,hfresh,hnext,?_⟩
  obtain ⟨G,μ,I,fi,c,P,H,fh,n,e,q,T,z,hg,hb,hd,hsa,hq,ht,hc,hz,hp⟩ := ht
  exact ⟨G,μ,I,fi,c,P,H,fh,n,e,q,T,z,hg,hb,hd,hsa,hq,ht,hc,hz,
    fun u => meshTest_of_slices (hp u)⟩

theorem not_conjectureOne_of_slices (trees : cutRowAssemblies) (slices : splitSlices) :
    ¬ conjectureOne :=
  not_conjectureOne_of_mesh trees (mesh_of_slices slices)

end
end Rigidity
