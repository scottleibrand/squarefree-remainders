import Rigidity.CellInputs
import Rigidity.StageProof
import Rigidity.PairTransfer
import Rigidity.PhiSlope

namespace Rigidity
open Filter Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem history_constant {θ ε δ : ℝ} (ht : 0 < θ) (hd : 0 < δ)
    (m d : ℕ) (A E : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V →
      exp ((A+E-log V)*θ) * ((m:ℝ) * (1/(1-exp (-(ε*θ))))^d) ≤ (δ/4)*(C/V)^θ := by
  let K := (m:ℝ) * (1/(1-exp (-(ε*θ))))^d
  let M := max 1 K
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let y := M / (δ/4)
  have hy : 0 < y := div_pos hM (by positivity)
  let C := exp (A+E+log y / θ)
  have hC : 0 < C := exp_pos _
  refine ⟨C,hC,fun V hv => ?_⟩
  have e : (C/V)^θ = exp ((A+E-log V)*θ) * y := by
    rw [rpow_def_of_pos (div_pos hC hv),log_div hC.ne' hv.ne']
    unfold C
    rw [log_exp,show (A+E+log y / θ - log V)*θ = (A+E-log V)*θ+log y by
      rw [show A+E+log y / θ - log V = A+E-log V+log y/θ by ring,
        add_mul,div_mul_cancel₀ _ ht.ne'],exp_add,exp_log hy]
  rw [e,mul_left_comm (δ/4),show δ/4*y = M from mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le

theorem histories_of_cells {L : SplitRows k} {Z : CellAlphabet k} {S : Finset ℕ}
    {D δ σ ε θ A E C : ℝ} {m : ℕ} {N : Fin (k-1) → ℕ}
    (ht : 0 < θ) (he : 0 < ε) (hs : S ⊆ ambient D) (hn : ∀ i, 0 < N i)
    (hts : ∀ i, historyPhi (Z.law i) (Z.rel i) θ ≤
      1 - θ*(1-σ)*partitionEntropy (Z.law i).mass (Z.rel i))
    (hC : ∀ V : ℝ, 0 < V →
      exp ((A+E-log V)*θ) * ((m:ℝ) * (1/(1-exp (-(ε*θ))))^(k-1)) ≤ (δ/4)*(C/V)^θ)
    (h : pricedGrid L Z N D δ σ ε A E m S) : gridHistories L N D δ C θ S := by
  obtain ⟨G,μ,I,fi,counts,P,H,fh,n,j,q,T,label,hg,hb,hd,hS,hq,hp,hc,hl,hcost⟩ := h
  refine gridHistories_of_exponent ht.le hg hb hs hd hS q hq
    (fun u x => Z.rel (label u x)) hc ?_
  refine le_trans ?_ (hC _ (gridVolume_pos hn))
  refine history_sum_bound j q T _ ht he (gridVolume_pos hn) hq hp ?_
  intro u
  let f (x : ℕ) := partitionEntropy (Z.law (label u x)).mass (Z.rel (label u x)) / x
  refine le_trans (b := ∑ x ∈ S, -(θ * (1-σ)) * f x) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    rw [hl u x hx]
    have hφ := hts (label u x)
    unfold f
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · rw [← mul_sum]
    have hc' : log (gridVolume N) - T u + ε*(∑ i, ((j u).2 i).val : ℝ) - E ≤
        (1-σ) * ∑ x ∈ S, f x := hcost u
    linarith only [mul_le_mul_of_nonneg_left hc' ht.le]

theorem historySchedule_of_cells {L : SplitRows k} {b : ℝ} (h : cellSchedule L b) :
    historySchedule k b := by
  obtain ⟨Z,σ,hσ,_,hs⟩ := h
  obtain ⟨t,ht,hu,hphi⟩ := historyPhi_uniform (X:=fun _ => BitColumn k) Z.law hσ
  have ht' : 0 < t/2 := by positivity
  refine ⟨L,t/2,ht',by linarith,fun δ hd => ?_⟩
  obtain ⟨ε,A,E,m,he,hw⟩ := hs δ hd
  obtain ⟨C,hC,hv⟩ := history_constant (ε:=ε) ht' hd m (k-1) A E
  refine ⟨C,hC,fun J => ?_⟩
  filter_upwards [hw (1/(2*C)) (by positivity) J] with D hD
  obtain ⟨S,hS,hsub,hgrid⟩ := hD
  refine ⟨S,hS,hsub,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hdis,hfresh,hnext,hprice⟩ := hgrid j hj
  exact ⟨N,hn,hl,hdis,hfresh,hnext,histories_of_cells ht' he
    ((hsub j).trans (filter_subset _ _)) hn
    (fun i => hphi _ ht'.le (by linarith) i _ (Z.eqv i)) hv hprice⟩

theorem rootCut_multiple {B : ℝ} {T : BinaryTree} (hc : rootCut B T) : 2 ≤ leafCount T := by
  have hp (t : BinaryTree) : 1 ≤ leafCount t := by
    induction t with
    | leaf => exact le_rfl
    | fork l r hl hr => rw [leafCount]; omega
  cases T with
  | leaf => exact False.elim (hc.2.2.not_ge hc.2.1)
  | fork l r => simpa only [leafCount] using Nat.add_le_add (hp l) (hp r)

theorem not_conjectureOne_of_moments
    (h : ∀ B T, rootCut B T → momentSchedule (leafCount T) (freezeRatio * B)) :
    ¬ conjectureOne :=
  not_conjectureOne_of_patterns fun B T hc =>
    pairSchedule_of_momentSchedule (rootCut_multiple hc) (h B T hc)

theorem not_conjectureOne_of_histories
    (h : ∀ B T, rootCut B T → historySchedule (leafCount T) (freezeRatio * B)) :
    ¬ conjectureOne :=
  not_conjectureOne_of_moments fun B T hc => momentSchedule_of_historySchedule (h B T hc)

/-- Intermediate reduction for the tree-specific proof. TreeEntropy and
BandTransfer supply the inputs. See FGKCounterexample for the closed result. -/
theorem not_conjectureOne_of_cells (trees : cutRowAssemblies) (cells : strictToCells) :
    ¬ conjectureOne := by
  apply not_conjectureOne_of_histories
  intro B T hc
  obtain ⟨r,F,L,hL,⟨C⟩⟩ := trees B T hc
  obtain ⟨H,hV,_,ht⟩ := tests_of_assembly hc.1 C
  exact historySchedule_of_cells (cells _ (rootCut_multiple hc) r H L _
    (by rw [hV]; exact hL) (coordinateTests_strict ht))
end
end Rigidity
