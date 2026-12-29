import Rigidity.SpectralRoot

/-! The internal vertices at a budget form a finite ideal of binary
words. The subeigenvector alone gives the cutoff leaf count. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} {A : I → Type} (M : SpectralRows I A)
  (σ : ∀ i, A i) {R d : ℝ}

def SpectralRows.price : I → List Bool → ℝ
  | _, [] => 1
  | i, b :: w => M.ratio i (σ i) b * SpectralRows.price (M.next i (σ i) b) w

theorem SpectralRows.price_lower (i : I) (w : List Bool) : 1 ≤ M.price σ i w := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [SpectralRows.price]
    exact one_le_mul_of_one_le_of_one_le (by linarith [(M.bounds i (σ i) b).1]) (ih _)

theorem SpectralRows.price_prefix (i : I) (u v : List Bool) :
    M.price σ i u ≤ M.price σ i (u ++ v) := by
  induction u generalizing i with
  | nil => exact M.price_lower σ i v
  | cons b u ih =>
    rw [List.cons_append,SpectralRows.price,SpectralRows.price]
    exact mul_le_mul_of_nonneg_left (ih _) (M.pos _ _ _).le

theorem SpectralRows.price_step (i : I) (u v : List Bool) (b : Bool) :
    5/2 * M.price σ i u ≤ M.price σ i (u ++ b :: v) := by
  induction u generalizing i with
  | nil =>
    rw [List.nil_append,SpectralRows.price,SpectralRows.price,mul_one]
    exact (M.bounds _ _ _).1.trans (le_mul_of_one_le_right (M.pos _ _ _).le
      (M.price_lower _ _ _))
  | cons j u ih =>
    rw [List.cons_append,SpectralRows.price,SpectralRows.price,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _) (M.pos _ _ _).le

def spectralJoin (S T : Finset (List Bool)) :=
  insert [] ((S.image (List.cons false)) ∪ (T.image (List.cons true)))

theorem spectralJoin_mem {S T : Finset (List Bool)} (b : Bool) (w : List Bool) :
    b :: w ∈ spectralJoin S T ↔ w ∈ (if b then T else S) := by
  cases b <;> simp [spectralJoin]

theorem spectralJoin_card (S T : Finset (List Bool)) :
    (spectralJoin S T).card + 1 = (S.card + 1) + (T.card + 1) := by
  have hd : Disjoint (S.image (List.cons false)) (T.image (List.cons true)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    simp at h
  rw [spectralJoin,card_insert_of_notMem (by simp),card_union_of_disjoint hd,
    card_image_of_injective _ (by exact fun _ _ h => (List.cons.inj h).2),
    card_image_of_injective _ (by exact fun _ _ h => (List.cons.inj h).2)]
  omega

theorem spectral_budget (r : ℝ) (hr : 5/2 ≤ r) {m : ℕ} (hR : 1 ≤ R)
    (hm : 2*R < ((m+1:ℕ):ℝ)) : 0 < R/r ∧ 2*(R/r) < (m:ℝ) := by
  have hp : 0 < r := by linarith
  have h : R/r ≤ R/2 := (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
  push_cast at hm
  exact ⟨div_pos (by linarith) hp,by linarith⟩


theorem SpectralRows.price_cut {x : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, x i ≤ M.row d x i (σ i)) (hd : 0 ≤ d) (i : I)
    (hR : 0 < R) (m : ℕ) (hm : 2*R < (m:ℝ)) :
    ∃ S : Finset (List Bool), (∀ w, w ∈ S ↔ M.price σ i w ≤ R) ∧
      x i * R^d ≤ (S.card:ℝ) + 1 := by
  induction m generalizing i R with
  | zero => norm_num at hm; linarith
  | succ m ih =>
    by_cases h : 1 ≤ R
    · have e (b : Bool) := spectral_budget _ (M.bounds i (σ i) b).1 h hm
      obtain ⟨S,hs,hS⟩ := ih (M.next i (σ i) false) (e false).1 (e false).2
      obtain ⟨T,ht,hT⟩ := ih (M.next i (σ i) true) (e true).1 (e true).2
      refine ⟨spectralJoin S T,?_,?_⟩
      · rintro (_ | ⟨b,w⟩)
        · simp [SpectralRows.price,spectralJoin,h]
        rw [spectralJoin_mem,SpectralRows.price,mul_comm,←le_div_iff₀ (M.pos _ _ _)]
        cases b
        · exact hs w
        exact ht w
      have g (r : ℝ) (hr : 0 < r) : (R/r)^d = R^d * r^(-d) := by
        rw [div_rpow hR.le hr.le,rpow_neg hr.le,div_eq_mul_inv]
      rw [g _ (M.pos _ _ _)] at hS hT
      have hcard : ((spectralJoin S T).card:ℝ) + 1 = ((S.card:ℝ)+1) + ((T.card:ℝ)+1) := by
        exact_mod_cast spectralJoin_card S T
      rw [hcard]
      apply le_trans (mul_le_mul_of_nonneg_right (he i) (rpow_nonneg hR.le d))
      simp only [SpectralRows.row,Fintype.sum_bool]
      linarith
    refine ⟨∅,fun w => iff_of_false (notMem_empty _) (fun e => h ((M.price_lower _ _ _).trans e)),?_⟩
    simp only [card_empty,Nat.cast_zero,zero_add]
    exact (mul_le_of_le_one_left (rpow_nonneg hR.le d) (hx i).2).trans
      (rpow_le_one hR.le (le_of_not_ge h) hd)


variable [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem SpectralRows.growth (h : M.value d = 1) (hd : 0 ≤ d) :
    ∃ (σ : ∀ i, A i) (i : I), ∀ R : ℝ, 1 ≤ R →
      ∃ S : Finset (List Bool), (∀ w, w ∈ S ↔ M.price σ i w ≤ R) ∧
        R^d ≤ (S.card:ℝ)+1 := by
  obtain ⟨σ,x,i,hx,hi,he⟩ := M.root_policy h
  refine ⟨σ,i,fun R hR => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*R)
  obtain ⟨S,hs,ht⟩ := M.price_cut σ hx he hd i (by linarith : 0 < R) m hm
  rw [hi,one_mul] at ht
  exact ⟨S,hs,ht⟩

end
end Rigidity
