import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! Directed exchanges between two classes of positions. The input family
can be arbitrary. The only structural hypothesis for the comparison is
closure under the indicated one-way swaps. -/
namespace SwapCounts
open Finset
noncomputable section

abbrev Family := Finset (Finset ℕ)
abbrev Edge := Σ _ : Finset ℕ, ℕ × ℕ
def change (s : Finset ℕ) (a b : ℕ) := insert b (s.erase a)
def edges (F : Family) (A B : Finset ℕ) : Finset Edge :=
  F.sigma (fun s => (A ∩ s) ×ˢ (B \ s))
def rev (x : Edge) : Edge := ⟨change x.1 x.2.1 x.2.2, x.2.2, x.2.1⟩
def degree (A B s : Finset ℕ) : ℝ := ((A ∩ s).card:ℝ) * (B \ s).card
def sends (F G : Family) (A B : Finset ℕ) :=
  ∀ s ∈ F, ∀ a ∈ A, a ∈ s → ∀ b ∈ B, b ∉ s → change s a b ∈ G

variable {F G : Family} {U A B s : Finset ℕ} {a b k : ℕ} {x : Edge}

lemma edge_mem : x ∈ edges F A B ↔
    x.1 ∈ F ∧ (x.2.1 ∈ A ∧ x.2.1 ∈ x.1) ∧ x.2.2 ∈ B ∧ x.2.2 ∉ x.1 := by
  simp only [edges,mem_sigma,mem_product,mem_inter,mem_sdiff]

lemma reverse_mem (h : sends F G A B) (hx : x ∈ edges F A B) :
    rev x ∈ edges G B A := by
  obtain ⟨hs,⟨ha,as⟩,hb,bs⟩ := edge_mem.mp hx
  have ne : x.2.1 ≠ x.2.2 := fun e => bs (e ▸ as)
  exact edge_mem.mpr ⟨h _ hs _ ha as _ hb bs,⟨hb,mem_insert_self ..⟩,ha,by
    simp [rev,change,ne]⟩

lemma twice (hx : x ∈ edges F A B) : rev (rev x) = x := by
  obtain ⟨_,⟨_,as⟩,_,bs⟩ := edge_mem.mp hx
  have out : x.2.2 ∉ x.1.erase x.2.1 := fun h => bs (mem_of_mem_erase h)
  simp only [rev,change,erase_insert out,insert_erase as]

lemma edge_weight (F : Family) (A B : Finset ℕ) (w : Finset ℕ → ℝ) :
    ∑ x ∈ edges F A B, w x.1 = ∑ s ∈ F, degree A B s * w s := by
  simp only [edges,sum_sigma,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,degree]

lemma edge_size (F : Family) (A B : Finset ℕ) :
    ((edges F A B).card:ℝ) = ∑ s ∈ F, degree A B s := by
  simp only [edges,card_sigma,Nat.cast_sum,card_product,Nat.cast_mul,degree]

lemma comparison (h : sends F G A B) :
    ∑ s ∈ F, degree A B s ≤ ∑ s ∈ G, degree B A s := by
  rw [← edge_size,← edge_size,Nat.cast_le]
  exact card_le_card_of_injOn rev (fun _ hx => reverse_mem h hx)
    (fun _ hx _ hy eq => (twice hx).symm.trans ((congrArg rev eq).trans (twice hy)))

lemma swap_mem (hs : s ∈ powersetCard k U) (as : a ∈ s) (bu : b ∈ U) (bs : b ∉ s) :
    change s a b ∈ powersetCard k U := by
  obtain ⟨sub,len⟩ := mem_powersetCard.mp hs
  refine mem_powersetCard.mpr ⟨insert_subset bu ((erase_subset ..).trans sub),?_⟩
  rw [change,card_insert_of_notMem (fun h => bs (mem_of_mem_erase h)),card_erase_add_one as,len]

lemma all_send (k : ℕ) (A : Finset ℕ) (sub : B ⊆ U) :
    sends (powersetCard k U) (powersetCard k U) A B :=
  fun _ hs _ _ ha _ hb out => swap_mem hs ha (sub hb) out

lemma flip (h : sends F G A B) (g : sends G F B A) (w : Finset ℕ → ℝ) :
    ∑ x ∈ edges F A B, w (rev x).1 = ∑ x ∈ edges G B A, w x.1 := by
  exact sum_nbij' rev rev (fun _ e => reverse_mem h e) (fun _ e => reverse_mem g e)
    (fun _ e => twice e) (fun _ e => twice e) (by intros; rfl)

#print axioms comparison
end
end SwapCounts
