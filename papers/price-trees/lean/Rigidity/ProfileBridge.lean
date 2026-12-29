import Rigidity.ProfileInputs
import Rigidity.DepthAll
import Rigidity.CreditProof

namespace Rigidity
open Finset
open scoped Classical

variable {r k : ℕ}

private theorem sum_prefix_steps {a q : Fin (r+1)} (ha : a ≤ q)
    (f : Fin (r+1) → ℝ) (P : ℕ → ℝ) (hf : ∀ j, a ≤ j → P (j.val+1) - P j.val ≤ f j) :
    P (q.val+1) - P a.val ≤ ∑ j, if a ≤ j ∧ j ≤ q then f j else 0 := by
  rw [← sum_Ico_sub P (show a.val ≤ q.val+1 by omega),← sum_filter]
  let W := univ.filter (fun j => a ≤ j ∧ j ≤ q)
  have ht : (∑ j ∈ W, (P (j.val+1) - P j.val)) =
      ∑ n ∈ Ico a.val (q.val+1), (P (n+1) - P n) := by
    apply sum_bij (fun j _ => j.val)
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      exact mem_Ico.mpr (by omega)
    · exact fun _ _ _ _ he => Fin.ext he
    · intro n hn
      obtain ⟨hn,hq⟩ := mem_Ico.mp hn
      exact ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp only [Fin.le_def]; omega⟩,rfl⟩
    · exact fun _ _ => rfl
  rw [← ht]
  exact sum_le_sum (fun j hj => hf _ (mem_filter.mp hj).2.1)

theorem profile_prefix {F : EntropyFlag k r} {B : ℝ} (hb : 0 < B)
    (hl : freezeRatio*B < F.time (Fin.last r))
    {a q : Fin (r+1)} (ha : a ≤ q) (hs : B ≤ F.time a) (g : Fin 64)
    (h : Fin (r+1) → ℝ)
    (hh : ∀ j, a ≤ j →
      let A := frozenArea g.val (F.time a) B
      A (stageEnd F (freezeRatio*B) (j.val+1)) - A (F.time j) ≤
        stageLength F (freezeRatio*B) j * h j) :
    0 < ∑ j, if a ≤ j ∧ j ≤ q then
      stageLength F (freezeRatio*B) j * (h j - 1) - reserve (freezeRatio*B) j else 0 := by
  let b := freezeRatio*B
  let A := frozenArea g.val (F.time a) B
  let P (n : ℕ) := A (stageEnd F b n) + stageEnd F b n - if n ≤ r then 0 else b
  have atJ (j : Fin (r+1)) : stageEnd F b j.val = F.time j := by
    simp [stageEnd,show j.val ≤ r by omega]
  have ha0 : P a.val = F.time a := by
    have he : A (F.time a) = 0 := by
      have ht := hb.trans_le hs
      simp [A,frozenArea,max_eq_right hs,div_self ht.ne',depthStart g.isLt]
    simp [P,atJ,he,show a.val ≤ r by omega]
  have hend : F.time a < P (q.val+1) := by
    by_cases hx : q.val+1 ≤ r
    · let l : Fin (r+1) := ⟨q.val+1,by omega⟩
      have hu : F.time l < F.time a := F.descending (show a < l by change a.val < q.val+1; omega)
      have hb' := (hl.trans_le (F.descending.antitone (Fin.le_last l))).le
      have hf : F.time a - F.time l < A (F.time l) := frozen_prefix g.isLt hb hs hb' hu
      simpa [P,stageEnd,hx,l] using (sub_lt_iff_lt_add.mp hf)
    · have hf : F.time a < A b := frozen_terminal g.isLt hb hs
      simpa [P,stageEnd,hx] using hf
  refine lt_of_lt_of_le (sub_pos.mpr (ha0.symm ▸ hend : P a.val < P (q.val+1))) ?_
  refine sum_prefix_steps ha _ _ ?_
  intro j hj
  have hw : A (stageEnd F b (j.val+1)) - A (F.time j) ≤ stageLength F b j * h j := hh _ hj
  have hu : stageLength F b j = F.time j - stageEnd F b (j.val+1) := by
    simp only [stageLength,stageEnd,Nat.succ_le_iff]
  have hx : (if j.val+1 ≤ r then (0:ℝ) else b) = reserve b j := by
    simp only [reserve, Fin.ext_iff, Fin.val_last]
    split <;> split <;> first | rfl | omega
  change P (j.val+1) - P j.val ≤ stageLength F b j * (h j-1) - reserve b j
  rw [show P j.val = A (F.time j) + F.time j by
    simp [P,atJ,show j.val ≤ r by omega]]
  unfold P
  rw [hx,mul_sub,mul_one]
  linarith

theorem coordinateTests_of_profile {B : ℝ} (hb : 0 < B) {F : EntropyFlag k r}
    (hp : profileModel F B) : coordinateTests F (freezeRatio * B) := by
  obtain ⟨hl,hf,hv,a,g,h,hs,hh,hm⟩ := hp
  refine ⟨mul_pos (by norm_num [freezeRatio]) hb,hl,hf,hv,a,h,?_,hm⟩
  exact fun i q hq => profile_prefix hb hl hq (hs i) (g i) (h i) (hh i)

theorem cutCredits_of_profiles (h : cutProfiles) : cutCredits := by
  intro B T hc
  obtain ⟨r,F,hf⟩ := h B T hc
  exact ⟨r,F,coordinateTests_of_profile hc.1 hf⟩

theorem not_conjectureOne_of_profiles (laws : cutProfiles) (transfer : fullStrictTransfer) :
    ¬ conjectureOne :=
  not_conjectureOne_of_credits (cutCredits_of_profiles laws) transfer

end Rigidity
