import SmoothLayers
import BoxInteger

/-! A budget for every set of rows with one valuation profile. -/
namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section

def same (d : ℕ → ℕ) (P G : Finset ℕ) :=
  ∀ i ∈ G, ∀ j ∈ G, ∀ p ∈ P, (d i).factorization p = (d j).factorization p

def Cap (d : ℕ → ℕ) (P F : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :=
  ∀ G ⊆ F, same d P G → ∑ i ∈ G, w i ≤ M

lemma shrink {d : ℕ → ℕ} {P F : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} {p : ℕ}
    (hc : Cap d (insert p P) F w M) (a : ℕ) :
    Cap d P (cylinder F (fun i => (d i).factorization p) a) w ((a:ℝ)*M) := by
  intro G sub h
  rw [← sum_fiberwise_of_maps_to (t := range a) (g := fun i => (d i).factorization p)
    (fun i hi => mem_range.mpr (mem_filter.mp (sub hi)).2)]
  have sumM : (a:ℝ)*M = ∑ _ ∈ range a, M := by simp
  rw [sumM]
  refine sum_le_sum fun b _ => hc _ (fun _ hi =>
    (mem_filter.mp (sub (mem_filter.mp hi).1)).1) ?_
  intro i hi j hj q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨hj,hq'⟩ := mem_filter.mp hj
  rcases mem_insert.mp hq with rfl|hq
  · exact hp.trans hq'.symm
  exact h i hi j hj q hq

def watch (d a : ℕ → ℕ) (P : Finset ℕ) (i : ℕ) (x : Point) : Prop :=
  ∀ p ∈ P, x p ≡ a i [MOD p^((d i).factorization p)]

theorem watch_extend (d a : ℕ → ℕ) (P : Finset ℕ) (i q : ℕ) (x : Point)
    (r : ℕ) (no : q ∉ P) :
    watch d a (insert q P) i (Function.update x q r) ↔
      watch d a P i x ∧ r ≡ a i [MOD q^((d i).factorization q)] := by
  constructor
  · intro g
    refine ⟨fun p hp => ?_,by simpa using g q (mem_insert_self ..)⟩
    have ne : p ≠ q := fun e => no (e ▸ hp)
    simpa [ne] using g p (mem_insert_of_mem hp)
  rintro ⟨g,h⟩ p hp
  rcases mem_insert.mp hp with rfl|hp
  · simpa using h
  have ne : p ≠ q := fun e => no (e ▸ hp)
  simpa [ne] using g p hp

def Bounds (n : ℕ) (U : ℕ → ℕ → ℝ) (P : Finset ℕ) (L : Law Point) :=
  ∀ (k : ℕ), 0 < k → ∀ (d a : ℕ → ℕ) (F : Finset ℕ) (w : ℕ → ℝ) (M : ℝ),
    (∀ i ∈ F, 1 < d i ∧ d i < n) →
    (∀ i ∈ F, 0 ≤ w i) → 0 ≤ M → Cap d P F w M →
    L.E (fun x => (∑ i ∈ F, w i * flag (watch d a P i x))^k) ≤
      M^k * ∏ p ∈ P, cost (U p) k n

theorem initial (n : ℕ) (U : ℕ → ℕ → ℝ) : Bounds n U ∅ (Law.point (fun _ => 0)) := by
  intro k _ d a F w M _ nn _ h
  have z := h F (Subset.refl _) (by simp [same])
  rw [prod_empty,mul_one]
  simp only [Law.point,watch,notMem_empty,false_implies,implies_true,flag_yes trivial,mul_one]
  exact pow_le_pow_left₀ (sum_nonneg nn) z k

#print axioms shrink
#print axioms initial
end
end Protected.Moment
