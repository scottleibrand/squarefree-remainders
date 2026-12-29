import Rigidity.ConvDelayInputs
import Rigidity.ReverseEntropy

/-! For fixed input law, swapping an adjacent inversion leaves the whole
gradient unchanged at a pressure maximum. This lets one sort every
maximizing response including those used in a convex certificate. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {L : SplitRows k} {p : Prices k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {a b : Slot k}

private def observed (L : SplitRows k) (n : ℕ) (v : Slot k) (x y : BitColumn k) :=
  v.val < n → splitLetter L v x = splitLetter L v y

private theorem observed_equiv (L : SplitRows k) (n : ℕ) (v : Slot k) :
    Equivalence (observed L n v) :=
  ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h j e => (h e).trans (j e)⟩

private theorem observed_gradient (v : Slot k) :
    splitGradient L n π q v =
      partitionEntropy q (joint (observed L n v) (splitLater L n π v)) -
        partitionEntropy q (splitLater L n π v) := by
  by_cases h : v.val < n
  · have e : observed L n v = fun x y => splitLetter L v x = splitLetter L v y := by
      funext x y; simp [observed,h]
    rw [splitGradient, ite_eq_left h, e]
    rfl
  have e : joint (observed L n v) (splitLater L n π v) = splitLater L n π v := by
    funext x y; simp [joint,observed,h]
  rw [splitGradient, ite_eq_right h, e, sub_self]

private def exchanged (π : Equiv.Perm (Slot k)) (a b : Slot k) :=
  (Equiv.swap a b).trans π

@[simp] private theorem exchanged_a : exchanged π a b a = π b := by simp [exchanged]
@[simp] private theorem exchanged_b : exchanged π a b b = π a := by simp [exchanged]
private theorem exchanged_ne {v : Slot k} (ha : v ≠ a) (hb : v ≠ b) :
    exchanged π a b v = π v := by simp [exchanged,Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem adjacent_histories (e : (π a).val + 1 = (π b).val) :
    let σ := exchanged π a b
    splitLater L n σ a = splitLater L n π b ∧
    splitLater L n π a = joint (observed L n b) (splitLater L n π b) ∧
    splitLater L n σ b = joint (observed L n a) (splitLater L n π b) ∧
    ∀ v, v ≠ a → v ≠ b → splitLater L n σ v = splitLater L n π v := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · funext x y
    unfold splitLater
    rw [exchanged_a]
    apply propext
    apply forall_congr'
    intro v
    by_cases ha : v = a
    · subst v
      simp [show ¬ π b < π a by simp only [Fin.lt_def] at *; omega]
    by_cases hb : v = b
    · subst v
      simp [show ¬ π b < π a by simp only [Fin.lt_def] at *; omega]
    rw [exchanged_ne ha hb]
  · funext x y
    apply propext
    refine ⟨fun h => ⟨fun hb => h b hb (by simp only [Fin.lt_def] at *; omega),fun u hu h' => h u hu (by simp only [Fin.lt_def] at *; omega)⟩,?_⟩
    rintro ⟨h₁,h₂⟩ v hv h
    by_cases h' : (π v).val = (π b).val
    · have := π.injective (Fin.ext h')
      subst v
      exact h₁ hv
    exact h₂ v hv (by simp only [Fin.lt_def] at *; omega)
  · funext x y
    apply propext
    unfold splitLater
    rw [exchanged_b]
    refine ⟨fun h => ⟨fun ha => h a ha (by rw [exchanged_a]; simp only [Fin.lt_def] at *; omega),?_⟩,?_⟩
    · intro v hv h'
      have ha : v ≠ a := by rintro rfl; simp only [Fin.lt_def] at *; omega
      have hb : v ≠ b := by rintro rfl; simp only [Fin.lt_def] at *; omega
      exact h v hv (by rw [exchanged_ne ha hb]; simp only [Fin.lt_def] at *; omega)
    rintro ⟨h₁,h₂⟩ v hv h
    by_cases ha : v = a
    · subst v; exact h₁ hv
    by_cases hb : v = b
    · subst v; rw [exchanged_b] at h; exact (lt_irrefl _ h).elim
    rw [exchanged_ne ha hb] at h
    have h' : (π v).val ≠ (π b).val := fun e => π.injective.ne hb (Fin.ext e)
    exact h₂ v hv (by simp only [Fin.lt_def] at *; omega)
  · intro v ha hb
    funext x y
    unfold splitLater
    rw [exchanged_ne ha hb]
    have ha' : (π v).val ≠ (π a).val := fun e => π.injective.ne ha (Fin.ext e)
    have hb' : (π v).val ≠ (π b).val := fun e => π.injective.ne hb (Fin.ext e)
    apply propext
    apply forall_congr'
    intro u
    have hu : π v < exchanged π a b u ↔ π v < π u := by
      by_cases ea : u = a
      · subst u; rw [exchanged_a]; simp only [Fin.lt_def] at *; omega
      by_cases eb : u = b
      · subst u; rw [exchanged_b]; simp only [Fin.lt_def] at *; omega
      rw [exchanged_ne ea eb]
    rw [hu]


private theorem sum_pair_delta {f g : Slot k → ℝ} (hab : a ≠ b)
    (hd : ∀ v, v ≠ a → v ≠ b → f v = g v) :
    ∑ v, f v = ∑ v, g v + (f a - g a) + (f b - g b) := by
  have eq (v : Slot k) :
      f v = g v + (if v = a then f a - g a else 0) + if v = b then f b - g b else 0 := by
    by_cases ha : v = a
    · subst v; simp [hab]
    by_cases hb : v = b
    · subst v; simp [ha]
    simp [hd v ha hb,ha,hb]
  conv_lhs => arg 2; ext v; rw [eq]
  simp [sum_add_distrib]

private theorem swapped_response (hq : q ∈ splitLaws L n)
    (hm : priceEval p (splitGradient L n π q) = splitPressure L n p)
    (e : (π a).val + 1 = (π b).val) (hab : p b < p a) :
    splitGradient L n (exchanged π a b) q = splitGradient L n π q := by
  let σ := exchanged π a b
  let f := splitGradient L n σ q
  let g := splitGradient L n π q
  have hab' : a ≠ b := fun he => hab.ne (congrArg p he.symm)
  obtain ⟨ea,eb,ec,ed⟩ := adjacent_histories (L := L) (n := n) e
  have hrest (v : Slot k) (ha : v ≠ a) (hb : v ≠ b) : f v = g v := by
    unfold f g σ
    rw [observed_gradient,observed_gradient,ed v ha hb]
  have he := splitPressure_ge L n p σ hq
  rw [← hm] at he
  have hdiff := sum_pair_delta (f := fun v => p v * f v) (g := fun v => p v * g v)
    hab' (fun v ha hb => by rw [hrest v ha hb])
  change ∑ v, p v * f v ≤ ∑ v, p v * g v at he
  rw [hdiff] at he
  let R := splitLater L n π b
  have hR : Equivalence R :=
    ⟨fun _ _ _ _ => rfl, fun h i h₁ h₂ => (h i h₁ h₂).symm,
      fun h h' i h₁ h₂ => (h i h₁ h₂).trans (h' i h₁ h₂)⟩
  have hle : g a ≤ f a := by
    unfold f g σ
    rw [observed_gradient,observed_gradient,eb,ea]
    exact conditioning_nonnegative_law q hq.1.1 _ _ _ (observed_equiv ..) hR
      (jointEquiv _ _ (observed_equiv ..) hR) (fun _ _ h => h.2)
  have hsum : f a + f b = g a + g b := by
    have hcomm : joint (observed L n a) (joint (observed L n b) R) =
        joint (observed L n b) (joint (observed L n a) R) := by
      funext x y
      simp only [joint,and_left_comm]
    unfold R at hcomm
    unfold f g σ
    simp only [observed_gradient,ea,eb,ec,hcomm]
    ring
  have hfa : f a = g a := le_antisymm (by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h),congrArg (p b * ·) hsum]) hle
  change f = g
  ext v
  by_cases ha : v = a
  · subst v; exact hfa
  by_cases hb : v = b
  · subst v; linarith
  exact hrest v ha hb


private theorem fin_mono_of_step {d : ℕ} {f : Fin d → ℝ}
    (h : ∀ a b : Fin d, a.val + 1 = b.val → f a ≤ f b) : Monotone f := by
  cases d with
  | zero => exact fun a => Fin.elim0 a
  | succ d => exact Fin.monotone_iff_le_succ.mpr fun i => h _ _ rfl

theorem sorted_response (hq : q ∈ splitLaws L n)
    (hm : priceEval p (splitGradient L n π q) = splitPressure L n p) :
    ∃ σ : Equiv.Perm (Slot k), (∀ a b, p a < p b → σ a < σ b) ∧
      splitGradient L n σ q = splitGradient L n π q := by
  let S := univ.filter fun σ => splitGradient L n σ q = splitGradient L n π q
  let M := fun σ : Equiv.Perm (Slot k) => ∑ v, p v * (σ v).val
  obtain ⟨σ,hσ,hopt⟩ := S.exists_max_image M ⟨π,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he := (mem_filter.mp hσ).2
  refine ⟨σ,?_,he⟩
  have hmono : Monotone (fun v => p (σ.symm v)) := by
    apply fin_mono_of_step
    intro i j hij
    let a := σ.symm i
    let b := σ.symm j
    change p a ≤ p b
    by_contra! hab
    have hm' : priceEval p (splitGradient L n σ q) = splitPressure L n p := by rw [he,hm]
    have e : (σ a).val + 1 = (σ b).val := by simpa [a,b] using hij
    have hsw := swapped_response hq hm' e hab
    have h := hopt (exchanged σ a b) (mem_filter.mpr ⟨mem_univ _,hsw.trans he⟩)
    have hab' : a ≠ b := fun hh => hab.ne (congrArg p hh.symm)
    unfold M at h
    rw [sum_pair_delta (g := fun v => p v * (σ v).val) hab'
      (fun v ha hb => by rw [exchanged_ne ha hb]),exchanged_a,exchanged_b,← e] at h
    push_cast at h
    linarith
  intro a b h
  by_contra! h'
  have := hmono h'
  simp only [Equiv.symm_apply_apply] at this
  exact h.not_ge this

end
end Rigidity
