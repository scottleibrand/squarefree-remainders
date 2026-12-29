import Rigidity.MeshInputs
import Rigidity.CellProof

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {F : EntropyFlag k r} {b : ℝ}

theorem mesh_price {Z : CellAlphabet k} {S : Finset ℕ} {σ E gap bins : ℝ}
    {label : ℕ → Fin Z.size} (h : fullStrictEntropy F b) (hs : 0 < σ) (hu : σ < 1)
    (hm : ∀ W, subflagTest F W → (1+σ)*flagPrice F W b ≤ (1-σ)*flagPayment F W b)
    (ht : meshTest F b Z S (σ/2) E gap bins label) :
    gap + σ*bins - (1+σ)*E ≤
      (1-σ/2)*∑ x ∈ S, partitionEntropy (Z.law (label x)).mass (Z.rel (label x)) / x := by
  obtain ⟨J,fi,w,W,hw,hW,hg,hb,hf⟩ := ht
  let price := ∑ j, w j * flagPrice F (W j) b
  let pay := ∑ j, w j * flagPayment F (W j) b
  have hp : 0 ≤ pay := sum_nonneg fun j _ =>
    mul_nonneg (hw j) (flagPayment_nonneg h.1 _)
  have hp' : (1+σ)*price ≤ (1-σ)*pay := by
    unfold price pay
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm,mul_left_comm (1-σ)]
    exact mul_le_mul_of_nonneg_left (hm _ (hW j)) (hw j)
  have ha (j : J) (i : Fin (r+1)) :
      0 ≤ partitionEntropy (F.law i) (fun x y => liftBits x - liftBits y ∈ W j i) :=
    cosetEntropy_nonneg F (W j) i
  have hz (x : ℕ) : 0 ≤ partitionEntropy (Z.law (label x)).mass (Z.rel (label x)) := by
    unfold partitionEntropy
    exact neg_nonneg.mpr (sum_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos ((Z.law (label x)).nonneg y) (log_nonpos
        (compatibleMass_unit (Z.law (label x)) (Z.rel (label x)) y).1
        (compatibleMass_unit (Z.law (label x)) (Z.rel (label x)) y).2))
  have hf' := hf (fun p R => max 0 (partitionEntropy p R)) (fun _ _ => le_max_left _ _)
  simp_rw [max_eq_right (ha _ _),max_eq_right (hz _)] at hf'
  change (1-σ/2)*pay ≤ _ at hf'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf' (by linarith : 0 ≤ 1-σ/2))
  change gap ≤ price + E at hg
  change bins ≤ price + E at hb
  linarith only [hg,mul_le_mul_of_nonneg_left hb hs.le,hp',mul_nonneg (sq_nonneg σ) hp]

theorem cells_of_mesh (mesh : splitMesh) : strictToCells := by
  intro k hk r F L b hp h
  obtain ⟨σ,hs,hu,hm⟩ := flag_margin h
  obtain ⟨Z,hZ⟩ := mesh k hk r F L b hp h.1.1 h.1.2.1 h.2.1 h.2.2 (σ/2)
    (by linarith) (by linarith)
  refine ⟨Z,σ/2,by linarith,by linarith,fun δ hd => ?_⟩
  obtain ⟨A,E,m,hw⟩ := hZ δ hd
  refine ⟨σ,A,(1+σ)*E,m,hs,fun α hα J => ?_⟩
  filter_upwards [hw α hα J] with D hD
  obtain ⟨S,hS,hsub,hgrid⟩ := hD
  refine ⟨S,hS,hsub,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hdis,hfresh,hnext,ht⟩ := hgrid j hj
  refine ⟨N,hn,hl,hdis,hfresh,hnext,?_⟩
  obtain ⟨G,μ,I,fi,c,P,H,fh,n,e,q,T,z,hg,hb,hd,hsa,hq,ht,hc,hz,hp⟩ := ht
  exact ⟨G,μ,I,fi,c,P,H,fh,n,e,q,T,z,hg,hb,hd,hsa,hq,ht,hc,hz,
    fun u => mesh_price h hs hu hm (hp u)⟩

/-- Intermediate reduction. TreeEntropy supplies the tree data and
BandTransfer with WholeBands supplies the cells via SliceProof. -/
theorem not_conjectureOne_of_mesh (trees : cutRowAssemblies) (mesh : splitMesh) :
    ¬ conjectureOne :=
  not_conjectureOne_of_cells trees (cells_of_mesh mesh)

end
end Rigidity
