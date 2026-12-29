import Rigidity.BottomStage
import Rigidity.TernaryPressure

/-! The price delay comparison. Only the local assertion about optimal
branch distributions is needed on the pressure side. The saddle point
argument supplies the new timetable for the fixed new chronology. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
open Filter
open scoped Topology
variable {k : ℕ} {L : SplitRows k} {e : Equiv.Perm (Slot k)}
  {w : Fin k → ℝ} {a : ℝ}

private theorem value_of_positive (hk : 2 ≤ k) {d : ℝ}
    (h : ∀ p ∈ conePrices L, (∀ i, 0 < p i) → ∀ T, (∀ j : Fin k, netPressure L j.val p ≤ T) → d ≤ T) :
    d ≤ treeValue L := by
  obtain ⟨p,hp,hT,_⟩ := treeValue_attained L hk
  obtain ⟨q,hq,hq'⟩ := cone_positive L hk
  let M := sSup (Set.range fun i : Fin k => netPressure L i.val q)
  have hM (i : Fin k) : netPressure L i.val q ≤ M :=
    le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
  let g (x : ℝ) := (1-x) * treeValue L + x * M
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (treeValue L)) := by
    have he : g 0 = treeValue L := by simp [g]
    exact he ▸ ((show Continuous g by unfold g; fun_prop).continuousWithinAt :
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)))
  apply ge_of_tendsto hg
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with x hx hx'
  have hx0 : 0 < x := hx
  have hx1 : 0 ≤ 1-x := by linarith
  have hs : 1-x+x = 1 := by ring
  refine h _ (cone_convex L hp hq hx1 hx0.le hs) ?_ _ ?_
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hx1 (hp.1.1 i)) (mul_pos hx0 (hq' i))
  intro i
  apply ((netPressure_convex L i.val).2 hp hq hx1 hx0.le hs).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (hT i) hx1)
    (mul_le_mul_of_nonneg_left (hM i) hx0.le)

private theorem last_weight (hk : 2 ≤ k) (hw : splitProgram L w 0)
    (ht : ∀ v, a ≤ splitTime w 0 v) :
    a ≤ ∑ i : Fin k, (if i.val = k-1 then w i else 0) ∧ a ≤ 1 := by
  have h := ht ⟨k-2,by omega⟩
  rw [splitTime,zero_add] at h
  have he (i : Fin k) : (k-2 < i.val) = (i.val = k-1) := by apply propext; omega
  simp only [he] at h
  refine ⟨h,h.trans ?_⟩
  have hu := hw.2.2.2.1
  rw [sub_zero] at hu
  apply le_trans _ hu.le
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact hw.2.2.1 i

theorem bottom_value (hk : 3 ≤ k) (hb : optimalBranches k) (hc : canonicalRows L)
    (he : bottomSorted L e) (hw : splitProgram L w 0) (ht : ∀ v, a ≤ splitTime w 0 v) :
    a/99 ≤ treeValue (bottomRows L e) := by
  have hk' : 2 ≤ k := by omega
  apply value_of_positive hk'
  intro p hp hp' T hT
  obtain ⟨r,hr⟩ := bottomPrices_exists hk (he.cone hp) (fun _ => hp' _)
  obtain ⟨s,hs,hs',t,ht',hts⟩ := hr.normalize hk'
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (bottom_stage hk hb hc he hp hr hs hs' hts hT i) (hw.2.2.1 i)
  have hw' := hw.2.2.2.1
  rw [sub_zero] at hw'
  have h₁ (i : Fin k) : w i * (t * netPressure L i.val s) = t * (w i * netPressure L i.val s) :=
    mul_left_comm ..
  have h₂ (i : Fin k) : w i * (if i.val = k-1 then 1/99 else 0) =
      (if i.val = k-1 then w i else 0) * (1/99) := by split <;> ring
  simp only [mul_add,h₁,h₂,sum_add_distrib,← mul_sum,← sum_mul,hw',one_mul] at h
  linarith only [h,mul_nonneg ht'.le (splitProgram_net hw s hs),(last_weight hk' hw ht).1]

private theorem two_value (L : SplitRows 2) : 1/99 ≤ treeValue L := by
  obtain ⟨p,hp,hT,_⟩ := treeValue_attained L (by decide)
  have h := hT ⟨1,by decide⟩
  have hu := hp.1.2
  have hl := splitPressure_slot L ⟨0,by decide⟩ p
  norm_num [netPressure,Slot,Fin.sum_univ_one] at h hu hl
  rw [hu] at h
  change (∑ i : Fin 1, p i) = 1 at hu
  rw [Fin.sum_univ_one] at hu
  rw [hu,one_mul] at hl
  linarith [log_three_gt_d9]

private theorem bottom_program (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 1)
    (hv : a/99 ≤ treeValue L) : ∃ z, splitProgram L z (a/100) := by
  apply (program_iff_endpoint L hk (by positivity : 0 ≤ a/100)).mpr
  unfold treeEndpoint
  have hp := treeValue_nonneg L hk
  apply (le_div_iff₀ (by linarith : 0 < 1 + treeValue L)).mpr
  linarith [mul_le_mul_of_nonneg_right ha' hp]

theorem priceDelay_of_optimalBranches (hk : 2 ≤ k) (hb : optimalBranches k) : priceDelay k := by
  intro L w a hc hw ha ht
  have ha' := (last_weight hk hw ht).2
  rcases hk.eq_or_lt with he|hk
  · subst k
    obtain ⟨z,hz⟩ := bottom_program (L := L) le_rfl ha ha' (by linarith [two_value L])
    exact ⟨L,z,hc,hz⟩
  obtain ⟨e,he⟩ := bottom_sort L
  obtain ⟨z,hz⟩ := bottom_program hk.le ha ha' (bottom_value hk hb hc he hw ht)
  exact ⟨_,z,he.canonical hc,hz⟩

end
end Rigidity
