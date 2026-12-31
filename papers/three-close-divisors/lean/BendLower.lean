import BendRun

/-! Start at the boundary, cross a straight piece and a curved piece, and
finish in a scaled interval. Both lengths and the cost are explicit. -/
noncomputable section
open MeasureTheory Real Set
namespace AiryODE.Bend
variable {H s T τ V : ℝ} {m : ℕ} {f : ℝ → ℝ}

def lane : Region where
  set := Icc 1 2
  meas := measurableSet_Icc
  R := 3
  lo := 1
  hi := 2
  pos := by norm_num
  gap := by norm_num
  outside := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  inside := fun _ h => ⟨h.1,h.2.le⟩

theorem scaled_lane (hH : 0 < H) : lane.scaled H⁻¹ = Icc H (2*H) := by
  ext x
  change H⁻¹*x ∈ Icc 1 2 ↔ x ∈ Icc H (2*H)
  rw [mem_Icc,mem_Icc,mul_comm,← div_eq_mul_inv,div_le_iff₀ hH,le_div_iff₀ hH,one_mul]

theorem entrance_lane (hs : 0 < s) (hH : 0 < H) (hf : Reward f)
    (hm : 0 < m) (h : (2*H)^2 ≤ (m:ℝ)*s^2) :
    floorCost s * H / scale m * (∫ y in Icc H (2*H), f y) ≤ straight s m f := by
  cases m with
  | zero => contradiction
  | succ n =>
    rw [ballot hs hf,← integral_const_mul]
    have sub : Icc H (2*H) ⊆ Ici 0 := fun y hy => hH.le.trans hy.1
    have iw : IntegrableOn (fun y => entrance s n y * f y) (Ici 0) :=
      (entrance_int hs n).mul_bdd hf.meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hf.bound)
    have nn : ∀ᵐ y ∂volume.restrict (Ici 0), 0 ≤ entrance s n y * f y := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact mul_nonneg (entrance_pos hs hy n).le (hf.nn _)
    refine le_trans ?_ (setIntegral_mono_set iw nn (Filter.Eventually.of_forall sub))
    have ii : IntegrableOn f (Icc H (2*H)) :=
      (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono'
        hf.meas.aestronglyMeasurable (Filter.Eventually.of_forall hf.bound)
    refine setIntegral_mono_on (ii.const_mul _) (iw.mono_set sub) measurableSet_Icc ?_
    intro y hy
    have yp : 0 ≤ y := sub hy
    apply mul_le_mul_of_nonneg_right _ (hf.nn y)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show H ≤ y+s by linarith [hy.1]) (floorCost_pos hs).le)
      (scale_pos hm).le).trans (entrance_lower hs le_rfl yp n
        ((pow_le_pow_left₀ yp hy.2 2).trans h))

theorem interval (B : Box) (ht : 0 < τ) (hT : 0 ≤ T) (hv : 0 ≤ V)
    (I J : Region) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) (s d : ℕ → ℝ) (i n : ℕ),
      B.fits s d i n → τ*H^2 ≤ n → n ≤ T*H^3 → turn s d i n ≤ V →
      let f := (J.scaled H⁻¹).indicator (fun _ => 1)
      let W := ∫ x in I.scaled H⁻¹, run s (scaled d H) f i n x
      H*exp (-C-costSum s d i n/H^2) ≤ W ∧ W ≤ H*exp (C-costSum s d i n/H^2) := by
  have bp := B.hb
  obtain ⟨C,N,hc,hn,q⟩ := forward_spectral line (sq_pos_of_pos B.ha)
    (pow_le_pow_left₀ B.ha.le B.hab 2) B.hu B.huv
    (show 0 ≤ 28*B.b^3 by positivity) hv I J ht hT
  refine ⟨C,N,hc,hn,?_⟩
  intro H hH hN s d i n fit t T' v
  have g := q hH hN (B.laws s d) i n t T' (fit.tv.trans_le v)
  simpa only [Jump.observe,fit.path,fit.bill] using g

theorem lower (B : Box) (ht : 0 < τ) (hT : 0 ≤ T) (hv : 0 ≤ V)
    (J : Region) :
    ∃ c N : ℝ, 0 < c ∧ 0 < N ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : N ≤ H) {σ : ℝ} (_ : σ ∈ Icc B.a B.b)
      (m : ℕ) (_ : 0 < m) (_ : (2*H)^2 ≤ (m:ℝ)*σ^2)
      (s d : ℕ → ℝ) (i n : ℕ),
      B.fits s d i n → τ*H^2 ≤ n → n ≤ T*H^3 → turn s d i n ≤ V →
      let f := (J.scaled H⁻¹).indicator (fun _ => 1)
      c * H^2 / scale m * exp (-(costSum s d i n/H^2)) ≤
        straight σ m (run s (scaled d H) f i n) := by
  obtain ⟨C,N,hc,hn,q⟩ := interval B ht hT hv lane J
  refine ⟨floorCost B.b * exp (-C),N,mul_pos (floorCost_pos B.hb) (exp_pos _),hn,?_⟩
  intro H hH hN σ hσ m hm h s d i n fit t T' v
  have sp := B.ha.trans_le hσ.1
  have a := (q hH hN s d i n fit t T' v).1
  rw [scaled_lane hH,sub_eq_add_neg,exp_add] at a
  have g : floorCost B.b ≤ floorCost σ := by
    unfold floorCost
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ sp.le hσ.2 2) (by norm_num)) (exp_pos 1).le)
  have x := fit.reward hH (reward_flag (J.measurable H⁻¹))
  refine le_trans ?_ (entrance_lane sp hH x hm h)
  have p := scale_pos hm
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right g hH.le) p.le) a (by positivity)
      (div_nonneg (mul_nonneg (floorCost_pos sp).le hH.le) p.le))
  exact le_of_eq (by ring)

#print axioms entrance_lane
#print axioms interval
#print axioms lower
end AiryODE.Bend
