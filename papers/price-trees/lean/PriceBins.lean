import RareBlocks
import Growth

/-! Among marked branches n levels below a vertex, a linear number
forces m comparable buffers. Positions of the tied descendants are
allowed to differ from one buffer to another. -/
namespace Ties
open Finset Real
open scoped Classical
noncomputable section
variable {p : Word → ℝ} {w : Word} {A : Finset Word} {B D m n : ℕ}

def Marked (p : Word → ℝ) (B D : ℕ) (r : Word) : Prop :=
  ∃ u : Word, u.length = B ∧ Tied p D (r++u)

lemma band_cover {x y : ℝ} (u : 0 < x) (a : x ≤ y) (e : y ≤ 5^n*x) :
    ∃ k ≤ n, 5^k*x ≤ y ∧ y ≤ 5*(5^k*x) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul] at e
    exact ⟨0,le_rfl,by simpa using a,by rw [pow_zero]; linarith⟩
  | succ n ih =>
    by_cases z : y ≤ 5^n*x
    · obtain ⟨k,b,t⟩ := ih z
      exact ⟨k,b.trans (Nat.le_succ _),t⟩
    rw [pow_succ',mul_assoc] at e
    exact ⟨n,Nat.le_succ _,(not_le.mp z).le,e⟩

lemma band_count (no : ¬Crowded p n B D m w)
    (sub : ∀ i ∈ A, w <+: i ∧ i.length = w.length+n ∧ Marked p B D i)
    (k : ℕ) :
    #(A.filter (fun i => 5^k*p w ≤ p i ∧ p i ≤ 5*(5^k*p w))) ≤ m := by
  let S := A.filter (fun i => 5^k*p w ≤ p i ∧ p i ≤ 5*(5^k*p w))
  by_contra! e
  have h : Fintype.card (Fin m) ≤ Fintype.card ↥S := by simpa [S] using e.le
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  let f := fun i => (g i).val
  have z (i) := mem_filter.mp (g i).property
  have b i := sub (f i) (z i).1
  apply no
  refine ⟨f,fun i => (b i).2.1,fun i => (b i).1,?_,?_,fun i => (b i).2.2⟩
  · intro i j ne u a v
    have t : (f i).length = (f j).length := (b i).2.1.trans (b j).2.1.symm
    apply ne
    apply g.injective
    apply Subtype.ext
    exact (List.prefix_or_prefix_of_prefix a v).elim
      (fun x => x.eq_of_length t) (fun x => (x.eq_of_length t.symm).symm)
  intro i j _
  exact (z i).2.2.trans (mul_le_mul_of_nonneg_left (z j).2.1 (by norm_num))

theorem sparse_count (H : Growth p) (no : ¬Crowded p n B D m w)
    (sub : ∀ i ∈ A, w <+: i ∧ i.length = w.length+n ∧ Marked p B D i) :
    #A ≤ (n+1)*m := by
  let S := fun k : ℕ => A.filter (fun i => 5^k*p w ≤ p i ∧ p i ≤ 5*(5^k*p w))
  have u : A ⊆ (range (n+1)).biUnion S := by
    intro i h
    have a := sub i h
    have b := H.range (n:=n) (ball_mem.mpr ⟨a.1,a.2.1.le⟩)
    obtain ⟨k,y,f⟩ := band_cover (H.pos w) (H.mono a.1) b
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le y),mem_filter.mpr ⟨h,f⟩⟩
  apply (card_le_card u).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun k (_ : k ∈ range (n+1)) => band_count no sub k)).trans
  simp

#print axioms band_count
#print axioms sparse_count
end
end Ties
