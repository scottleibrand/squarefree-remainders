import Rigidity.ConvTransport
import Rigidity.ConvAtoms

/-! Ordered suffix tests for an optimal law. The smallest price
forces equality of the full entropy whenever no suffix loses. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k}
  {p : Prices k} {τ : Equiv.Perm (Slot k)} {q r : BitColumn k → ℝ} {v w : Slot k}

private theorem ordered_cuts (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) :
    ∃ C : PressCuts p, C.order = τ := by
  have ho (a b) (h : τ a ≤ τ b) : p a ≤ p b := le_of_not_gt fun h' => h.not_gt (hs b a h')
  have hmono : Monotone (fun j => p (τ.symm j)) := fun a b h => ho _ _ (by simpa)
  let f (n : ℕ) := if h : 0 < n ∧ n ≤ k-1 then p (τ.symm ⟨n-1,by omega⟩) else 0
  have h0 : f 0 = 0 := by simp [f]
  have hj (u : Slot k) : f (u.val+1) = p (τ.symm u) := by
    have h : 0 < u.val+1 ∧ u.val+1 ≤ k-1 := ⟨by omega,u.isLt⟩
    simp only [f,dite_eq_left h,Nat.add_sub_cancel,Fin.eta]
  let w (u : Slot k) := f ((τ u).val+1) - f (τ u).val
  refine ⟨⟨τ,w,ho,?_,?_⟩,rfl⟩
  · intro u
    unfold w
    rw [hj,sub_nonneg]
    unfold f
    split
    · apply hmono
      exact Nat.sub_le _ _
    exact (hp _).le
  intro u
  rw [← τ.symm.sum_comp]
  simp only [w,τ.apply_symm_apply]
  let g (n : ℕ) := f (min n ((τ u).val+1))
  have hg (a : Slot k) :
      (if a ≤ τ u then f (a.val+1) - f a.val else 0) = g (a.val+1) - g a.val := by
    by_cases h : a ≤ τ u
    · simp only [ite_eq_left h,g,min_eq_left (Nat.succ_le_succ h),
        min_eq_left (Nat.le_succ_of_le h)]
    have hh : (τ u).val+1 ≤ a.val := lt_of_not_ge h
    simp [h,g,min_eq_right hh,min_eq_right (Nat.le_succ_of_le hh)]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range (fun n => g (n+1)-g n),sum_range_sub]
  have le : (τ u).val + 1 ≤ k-1 := (τ u).isLt
  simp only [g,min_eq_right le,min_eq_left (Nat.zero_le _),hj,h0,τ.symm_apply_apply,sub_zero]

theorem full_entropy_optimal (v : Slot k) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (hr : r ∈ splitLaws L i.val)
    (h : ∀ n, partitionEntropy q (tailObservation L τ n) ≤
      partitionEntropy r (tailObservation L τ n)) :
    partitionEntropy q (tailObservation L τ 0) = partitionEntropy r (tailObservation L τ 0) := by
  obtain ⟨C,hC⟩ := ordered_cuts hp hs
  have he (x : Slot k) : pressLetters L (C.mask x) = tailObservation L τ (τ x).val := by
    funext a b
    simp only [pressLetters,PressCuts.mask,hC,tailObservation,Fin.le_def,mem_filter,mem_univ,true_and]
  have ha : C.base L r ≤ C.base L q := by
    rw [pressBase_eq L C hq,hC]
    exact (pressBase_le L C hr).trans hm.ge
  unfold PressCuts.base at ha
  simp only [he] at ha
  have hle (x : Slot k) (_ : x ∈ univ) :=
    mul_le_mul_of_nonneg_left (h (τ x).val) (C.pos x)
  have h₀ : 0 < k-1 := Nat.zero_lt_of_lt v.isLt
  let a := τ.symm ⟨0,h₀⟩
  have h₁ := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) ha) a (mem_univ a)
  have h₂ : (τ a).val = 0 := by simp [a]
  rw [h₂] at h₁
  have h₃ : C.w a = p a := by
    rw [← C.recover a,sum_eq_single_of_mem a (mem_univ _),ite_eq_left le_rfl]
    intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb (τ.injective (le_antisymm (by rwa [← hC]) (by rw [Fin.le_def,h₂]; omega)))
  exact mul_left_cancel₀ (h₃.symm ▸ (hp a).ne') h₁


theorem supported_iff {x : BitColumn k} :
    supportedBits L (initialSplits i) x ↔ liftBits x ∈ rowSpace L i.val := by
  change _ ↔ ∀ j : Slot k, i.val ≤ j.val → liftBits x (L.left j) = liftBits x (L.right j)
  simp [supportedBits,initialSplits,splitLetter,sub_eq_zero]
  simp only [eq_comm]

theorem support_nz (hq : q ∈ splitLaws L i.val) {x} (hx : q x ≠ 0) :
    supportedBits L (initialSplits i) x :=
  supported_iff.mpr (by_contra fun h => hx (hq.2 x h))

private theorem tail_eqv (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (n : ℕ) :
    Equivalence (tailObservation L τ n) :=
  ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
    fun h e j hj => (h j hj).trans (e j hj)⟩

theorem optimal_transport (v : Slot k) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (F : BitColumn k → BitColumn k) (E D : BitColumn k → Prop)
    (hsupp : ∀ x, E x → supportedBits L (initialSplits i) (F x))
    (hlater : ∀ x, E x → tailObservation L τ ((τ v).val + 1) x (F x))
    (hmap : ∀ x, E x → ∀ y, tailObservation L τ (τ v).val (F x) y → D y)
    (hinj : ∀ n ≤ (τ v).val, ∀ x, E x → ∀ y, E y →
      tailObservation L τ n (F x) (F y) → tailObservation L τ n x y) :
    eventMass q E ≤ eventMass q D := by
  by_contra! h
  let G := fun x => if E x then F x else x
  obtain ⟨t,ht,ht',hsmall⟩ := transport_small hq.1 h G
  have hg (x) (hx : E x) : G x = F x := ite_eq_left hx
  have hg' (x) (hx : ¬ E x) : G x = x := ite_eq_right hx
  have hr : transportLaw q G t ∈ splitLaws L i.val := by
    refine ⟨transportLaw_prob hq.1 ht ht' G, fun x hx => ?_⟩
    have hzero : finitePush G q x = 0 := by
      rw [finitePush,sum_filter]
      refine sum_eq_zero fun y _ => ?_
      split
      case isFalse => rfl
      rename_i e
      by_cases hh : E y
      · rw [hg y hh] at e
        exact (hx (e ▸ supported_iff.mp (hsupp y hh))).elim
      rw [hg' y hh] at e
      exact e.symm ▸ hq.2 x hx
    simp [transportLaw,hzero,hq.2 x hx]
  have hlow (n) (hn : n ≤ (τ v).val) :
      partitionEntropy q (tailObservation L τ n) <
        partitionEntropy (transportLaw q G t) (tailObservation L τ n) := by
    apply transport_improves hq.1 (tail_eqv L τ n) ht ht' hg' _ _ hsmall
    · intro x hx y hxy
      rw [hg x hx] at hxy
      exact hmap x hx y fun j hj => hxy j (hn.trans hj)
    · intro x hx y hy hxy
      rw [hg x hx,hg y hy] at hxy
      exact hinj n hn x hx y hy hxy
  refine (hlow 0 (Nat.zero_le _)).ne (full_entropy_optimal v hp hs hq hm hr ?_)
  intro n
  rcases le_or_gt n (τ v).val with hn|hn
  · exact (hlow n hn).le
  refine transport_later hq.1 (tail_eqv _ _ _) ht ht' ?_
  intro x
  by_cases hx : E x
  · rw [hg x hx]
    exact fun j hj => hlater x hx j (Nat.le_trans hn hj)
  rw [hg' x hx]
  exact (tail_eqv _ _ _).refl _

end
end Rigidity
