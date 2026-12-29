import Rigidity.SharpBetaDeleteStep
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem sharpDelete_eval (q b g : Prices k) (t : ℝ) :
    priceEval q (b - t • g) = priceEval q b - t * priceEval q g := by
  simp only [priceEval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    mul_left_comm (q _) t,sum_sub_distrib,←mul_sum]

theorem SharpSupport.restore (h : SharpSupport L A p g)
    {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (he : lowerSurplus L A q ≤ m)
    (hi : priceEval q (b-t • g) ≤ m * priceEval p (b-t • g)) :
    priceEval q b ≤ m * priceEval p b := by
  have hh : priceEval q g ≤ m * priceEval p g :=
    ((h.upper q).trans he).trans (le_mul_of_one_le_right hm h.active)
  rw [sharpDelete_eval,sharpDelete_eval] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hh ht]

/-- The final inequality is valid even for arbitrary signed price tests.
It therefore suffices to carry the active partial order in the induction. -/
structure SharpDeletion (L : SplitRows k) (p b : Prices k) (A : SplitSet k) where
  idx : Slot k → ℕ
  bound : ∀ v ∈ A, idx v < A.card
  distinct : ∀ v ∈ A, ∀ w ∈ A, idx v = idx w → v = w
  parent : ∀ v w, splitAncestor L v w → w ∈ A → idx v < idx w
  compare : ∀ (q : Prices k) (m : ℝ), 0 ≤ m →
    (∀ i ≤ A.card, lowerSurplus L (A.filter (fun v => idx v < i)) q ≤ m) →
    priceEval q b ≤ m * priceEval p b

theorem sharpDeletion_exists (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (hs : sharpSuper L p) (ha : lowerIdeal L A) (hb : 0 ≤ b) (ho : ∀ i ∉ A, b i = 0) :
    Nonempty (SharpDeletion L p b A) := by
  induction A using Finset.strongInductionOn generalizing b with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · have he : b = 0 := funext fun i => ho _ (by simp)
      exact ⟨⟨fun _ => 0,by simp,by simp,by simp,by simp [he,priceEval]⟩⟩
    obtain ⟨g,hg⟩ := sharpSupport_exists hk hc hp hs ha hne
    obtain ⟨v,hv,ha',t,ht,hb',ho'⟩ := hg.drop hp ha hb ho
    obtain ⟨D⟩ := ih _ (erase_ssubset hv) ha' hb' ho'
    let r (i : Slot k) := if i = v then (A.erase v).card else D.idx i
    have hl := card_lt_card (erase_ssubset hv)
    have hbnd (i) (h : i ∈ A) : r i < A.card := by
      unfold r; split
      · exact hl
      next e => exact (D.bound _ (mem_erase.mpr ⟨e,h⟩)).trans hl
    refine ⟨⟨r,hbnd,?_,?_,?_⟩⟩
    · intro i hi j hj e
      by_cases ei : i = v
      · subst i
        by_contra he
        have hh := D.bound j (mem_erase.mpr ⟨Ne.symm he,hj⟩)
        exact hh.ne (by simpa [r,Ne.symm he] using e.symm)
      have hi' := mem_erase.mpr ⟨ei,hi⟩
      by_cases ej : j = v
      · subst j; exact ((D.bound i hi').ne (by simpa [r,ei] using e)).elim
      exact D.distinct _ hi' _ (mem_erase.mpr ⟨ej,hj⟩) (by simpa [r,ei,ej] using e)
    · intro i j h hj
      have he : i ≠ v := by
        rintro rfl
        by_cases hn : j = i
        · exact h.1.ne hn.symm
        exact (notMem_erase _ _) (ha' _ _ h (mem_erase.mpr ⟨hn,hj⟩))
      by_cases ej : j = v
      · subst j
        simpa [r,he] using D.bound i (mem_erase.mpr ⟨he,ha _ _ h hj⟩)
      simpa [r,he,ej] using D.parent i j h (mem_erase.mpr ⟨ej,hj⟩)
    intro q m hm h
    have ht' : A.filter (fun v => r v < A.card) = A := filter_true_of_mem hbnd
    apply hg.restore hm ht (by simpa [ht'] using h _ le_rfl)
    apply D.compare q m hm
    intro i hi
    have eq : (A.erase v).filter (fun j => D.idx j < i) = A.filter (fun j => r j < i) := by
      ext j
      by_cases e : j = v
      · subst j; simp [r,hi.not_gt]
      simp [r,e]
    rw [eq]
    exact h _ (hi.trans hl.le)

end
end Rigidity
