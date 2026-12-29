import Rigidity.StageInputs
import Rigidity.ProfileBridge

namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {B : ℝ}

/-- One simultaneous finite mixture per stage, even when unrelated
external blocks cause the sampler to change during that stage. -/
theorem assemble_stage (C : CutAssembly F B) (j : Fin (r+1)) :
    ∃ law : BitColumn k → ℝ, (∀ x, 0 ≤ law x) ∧ (∑ x, law x) = 1 ∧
      (∀ x, liftBits x ∉ F.V j → law x = 0) ∧
      ∃ G : ReverseStage C.D (F.V j) law, G.n = C.n j ∧
        ∀ i, C.start i ≤ j →
          let A := frozenArea (blockValue (C.context i)) (F.time (C.start i)) B
          A (stageEnd F (freezeRatio*B) (j.val+1)) - A (F.time j) ≤
            stageLength F (freezeRatio*B) j * stageCredit G i.val := by
  let l := stageEnd F (freezeRatio*B) (j.val+1)
  let u := F.time j
  have hl : l < u := by
    unfold l stageEnd
    split
    · exact F.descending (by change j.val < j.val+1; omega)
    · exact C.last.trans_le (F.descending.antitone (Fin.le_last j))
  let row (i : Fin (k-1)) := frozenGrid (blockValue (C.context i)) (F.time (C.start i)) B
  let grid := univ.toList.flatMap row
  obtain ⟨J,fi,w,z,hw,hw1,hz,he⟩ := duration_mesh grid hl
  choose a ha hp using fun x => wiredPiece
    (C.wiring j (z x) (hz x).1 (hz x).2).some (C.pad j)
  let v (x : J) := w x / (u-l)
  have hv : ∀ x, 0 ≤ v x := fun x => div_nonneg (hw x).le (sub_pos.mpr hl).le
  have hv1 : ∑ x, v x = 1 := by
    unfold v
    simp only [div_eq_mul_inv,← sum_mul,hw1,mul_inv_cancel₀ (sub_pos.mpr hl).ne']
  let G : ReverseStage C.D (F.V j) (pieceMix v a) :=
    ⟨C.n j,C.bound j,C.pad j,C.full j,J,fi,v,hv,hv1,a,rfl⟩
  refine ⟨pieceMix v a,pieceMix_nonneg v hv a,pieceMix_total v hv1 a,
    pieceMix_support v a _ ha,G,rfl,?_⟩
  intro i hi
  have ht : max B u ≤ blockTime blockScale (C.path i ++ C.context i) := by
    rw [← C.atPath]
    exact max_le (C.cutoff i) (F.descending.antitone hi)
  have hs : frozenGrid (blockValue (C.context i))
      (blockTime blockScale (C.path i ++ C.context i)) B ⊆ grid := by
    rw [← C.atPath]
    exact fun y hy => List.mem_flatMap.mpr ⟨i,by simp,hy⟩
  have he' := paid_quadrature blockSeed_time.1 (C.path i) (C.context i) (C.six i)
    ht grid hs w z (fun x => (a x).credit i.val) hw (fun x => by simpa [i.isLt] using hp x i.val ((C.active i j).mp hi)) he
  rw [← C.atPath] at he'
  refine he'.trans_eq ?_
  have hlen : stageLength F (freezeRatio*B) j = u-l := by
    simp only [u,l,stageLength,stageEnd,Nat.succ_le_iff]
  rw [hlen]
  change _ = (u-l) * ∑ x, v x * (a x).credit i.val
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,show (u-l) * v x = w x from mul_div_cancel₀ _ (sub_pos.mpr hl).ne']

theorem tests_of_assembly (hb : 0 < B) (C : CutAssembly F B) :
    ∃ H : EntropyFlag k r, H.V = F.V ∧ H.time = F.time ∧ coordinateTests H (freezeRatio * B) := by
  choose law h using assemble_stage C
  let H : EntropyFlag k r := { F with
    law := law
    nonneg := fun j => (h j).1
    total := fun j => (h j).2.1
    supported := fun j => (h j).2.2.1 }
  choose G hg using fun j => (h j).2.2.2
  refine ⟨H,rfl,rfl,coordinateTests_of_reverse H _ (mul_pos (by norm_num [freezeRatio]) hb)
    C.last C.first C.top C.D C.ker G C.start ?_ ?_⟩
  · intro i j
    rw [(hg j).1]
    exact C.active i j
  · intro i q hq
    have hv := blockValue_lt (C.context i)
    rw [C.six] at hv
    exact profile_prefix (F:=H) hb C.last hq (C.cutoff i) ⟨_,hv⟩
      (fun j => stageCredit (G j) i.val) (fun j hj => (hg j).2 i hj)

theorem cutCredits_of_assemblies (h : cutAssemblies) : cutCredits := by
  intro B T hc
  obtain ⟨r,F,⟨C⟩⟩ := h B T hc
  obtain ⟨H,_,_,ht⟩ := tests_of_assembly hc.1 C
  exact ⟨r,H,ht⟩

theorem not_conjectureOne_of_assemblies (h : cutAssemblies) (transfer : fullStrictTransfer) :
    ¬ conjectureOne :=
  not_conjectureOne_of_credits (cutCredits_of_assemblies h) transfer

end
end Rigidity
