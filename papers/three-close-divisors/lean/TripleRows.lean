import TripleGrid
namespace TripleCount
open Finset Function
open scoped Classical
noncomputable section

variable {α : Type} [Zero α]

def extendRow (S : Tiles) (f : ∀ i ∈ S, α) (i : ℕ) := if h : i ∈ S then f i h else 0

def rows (S : Tiles) (M : ℕ → Finset α) := (S.pi M).image (extendRow S)

lemma rowSpec {S : Tiles} {M : ℕ → Finset α} {x : ℕ → α} :
    x ∈ rows S M ↔ (∀ i ∈ S, x i ∈ M i) ∧ ∀ i ∉ S, x i = 0 := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact ⟨fun i hi => by simpa [extendRow,hi] using mem_pi.mp hf i hi,
      fun i hi => by simp [extendRow,hi]⟩
  · rintro ⟨h,k⟩
    refine mem_image.mpr ⟨fun i _ => x i,mem_pi.mpr h,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [extendRow,hi]
    · simp [extendRow,hi,k i hi]

lemma rowCard (S : Tiles) (M : ℕ → Finset α) :
    (rows S M).card = ∏ i ∈ S, (M i).card := by
  have inj : Injective (extendRow (α:=α) S) := by
    intro x y e
    funext i hi
    simpa [extendRow,hi] using congrFun e i
  rw [rows,card_image_of_injective _ inj,card_pi]

lemma rowUpdate {S : Tiles} {M : ℕ → Finset α} {x : ℕ → α}
    (hx : x ∈ rows S M) {i : ℕ} (hi : i ∈ S) {z : α} (hz : z ∈ M i) :
    update x i z ∈ rows S M := by
  obtain ⟨a,b⟩ := rowSpec.mp hx
  apply rowSpec.mpr
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simpa
    · rw [update_of_ne e];exact a j hj
  · intro j hj
    rw [update_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi))]
    exact b j hj

abbrev Sheet := ℕ → ℕ
/-- Double count one-coordinate resamplings. No conditioning on a later hit. -/
theorem resample (E G : Finset Sheet) (i : ℕ) (M : Tiles)
    (q : ℝ) (pos : 0 < M.card)
    (inM : ∀ x ∈ E, x i ∈ M)
    (target : ∀ x ∈ E, ∀ z ∈ M, update x i z ∈ G)
    (fiber : ∀ y ∈ G, ((M.filter fun a => update y i a ∈ E).card:ℝ) ≤ q*M.card) :
    (E.card:ℝ) ≤ G.card*q := by
  let F (y : Sheet) := M.filter fun a => update y i a ∈ E
  let f (p : Sheet × ℕ) : Σ _ : Sheet, ℕ := ⟨update p.1 i p.2,p.1 i⟩
  have inj : Injective f := by
    let g (p : Σ _ : Sheet, ℕ) := (update p.1 i p.2,p.1 i)
    have inv : LeftInverse g f := by rintro ⟨x,z⟩;simp [g,f]
    exact inv.injective
  have cnt : (E ×ˢ M).card ≤ (G.sigma F).card := by
    apply card_le_card_of_injOn f _ inj.injOn
    rintro ⟨x,z⟩ h
    obtain ⟨hx,hz⟩ := mem_product.mp h
    exact mem_sigma.mpr ⟨target x hx z hz,mem_filter.mpr
      ⟨inM x hx,by simp [f,hx]⟩⟩
  rw [card_product,card_sigma] at cnt
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M.card by exact_mod_cast pos)
  calc
    _ ≤ ∑ y ∈ G, ((F y).card:ℝ) := by exact_mod_cast cnt
    _ ≤ ∑ _y ∈ G, q*M.card := sum_le_sum fiber
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

lemma shortRange {S : Tiles} {d : ℝ} (hd : 0 ≤ d)
    (span : ∀ a ∈ S, ∀ b ∈ S, (a:ℝ)-b ≤ d) : (S.card:ℝ) ≤ d+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h];linarith
  let x := S.min' h
  let y := S.max' h
  have hx := S.min'_mem h
  have hy := S.max'_mem h
  have le : x ≤ y := S.min'_le _ hy
  have cnt := card_le_card (show S ⊆ Icc x y from fun a ha =>
    mem_Icc.mpr ⟨S.min'_le a ha,S.le_max' a ha⟩)
  rw [Nat.card_Icc] at cnt
  have b : (S.card:ℝ) + x ≤ y+1 := by exact_mod_cast (by omega : S.card+x ≤ y+1)
  linarith [span y hy x hx]
end
end TripleCount
#print axioms TripleCount.resample
#print axioms TripleCount.shortRange
