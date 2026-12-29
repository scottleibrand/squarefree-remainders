import Alphabet
import Mathlib.Algebra.BigOperators.Fin

/-! Repeated and buffered ties in an actual labelled binary tree.
No regularity, independence or consistency assumptions on the label
choices at different vertices are used. -/

namespace Ties
open Finset
noncomputable section

abbrev Word := List Bool

def finiteRates (p : Word → ℝ) :=
  ∃ (n : ℕ) (r : Fin n → ℝ) (code : Word → Bool → Fin n),
    ∀ w b, p (w ++ [b]) = p w * r (code w b)

def Tied (p : Word → ℝ) (D : ℕ) (w : Word) :=
  ∃ x y : Word, x.length ≤ D ∧ y.length ≤ D ∧ x ≠ y ∧ p (w++x) = p (w++y)

variable {p : Word → ℝ} {A : Type} {r : A → ℝ} {code : Word → Bool → A}

theorem path_product
    (step : ∀ w b, p (w ++ [b]) = p w * r (code w b))
    (w : Word) {n : ℕ} (x : Choice n) :
    ∃ labels : Fin n → A, p (w ++ List.ofFn x) = p w * ∏ i, r (labels i) := by
  induction n generalizing w with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih (w++[x 0]) (fun i => x i.succ)
    refine ⟨Fin.cons (code w (x 0)) l,?_⟩
    rw [step] at h
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    simpa only [List.append_assoc,List.singleton_append,Fin.cons_zero,Fin.cons_succ,mul_assoc] using h

theorem every_root_tied (hp : finiteRates p) : ∃ D, ∀ w, Tied p D w := by
  obtain ⟨n,r,code,step⟩ := hp
  obtain ⟨D,hD⟩ := force_collision (M := ℝ) (Fin n)
  refine ⟨D,fun w => ?_⟩
  choose label hl using (fun x : Choice D => path_product step w x)
  obtain ⟨x,y,ne,e⟩ := hD label r
  exact ⟨List.ofFn x,List.ofFn y,by simp,by simp,List.ofFn_injective.ne ne,
    by rw [hl x,hl y,e]⟩

theorem many_at_level (hp : finiteRates p) (m : ℕ) :
    ∃ n, ∀ w, ∃ g : Fin m ↪ Word, (∀ i, (g i).length = n) ∧
       ∀ i j, p (w++g i) = p (w++g j) := by
  obtain ⟨k,r,code,step⟩ := hp
  obtain ⟨n,h⟩ := (many_words m (Fintype.card (Fin k))).exists
  refine ⟨n,fun w => ?_⟩
  choose label hl using (fun x : Choice n => path_product step w x)
  obtain ⟨g,e⟩ := many_equal h label r
  refine ⟨g.trans ⟨List.ofFn,List.ofFn_injective⟩,fun i => ?_,fun i j => ?_⟩
  · change (List.ofFn (g i)).length = n
    simp
  · change p (w ++ List.ofFn (g i)) = p (w ++ List.ofFn (g j))
    rw [hl _,hl _,e i j]

/-- Each word v_i designates the root of a buffer of depth B.
The indicated ties may occur below any extension of length B.
The prices of the buffer roots need only be within a factor of five. -/
structure Copies (p : Word → ℝ) (w : Word) (n B D m : ℕ) where
  v : Fin m → Word
  depth : ∀ i, (v i).length = w.length + n
  below : ∀ i, w <+: v i
  separate : ∀ i j, i ≠ j → ∀ u, v i <+: u → ¬ v j <+: u
  near : ∀ i j, 0 < p (v j) → p (v i) ≤ 5*p (v j)
  marked : ∀ i, ∃ u : Word, u.length = B ∧ Tied p D (v i ++ u)

theorem copies (hp : finiteRates p) :
    ∃ D, ∀ m, ∃ n, ∀ B w, Nonempty (Copies p w n B D m) := by
  obtain ⟨D,hd⟩ := every_root_tied hp
  refine ⟨D,fun m => ?_⟩
  obtain ⟨n,hn⟩ := many_at_level hp m
  refine ⟨n,fun B w => ?_⟩
  obtain ⟨g,gl,eq⟩ := hn w
  refine ⟨fun i => w++g i,fun i => by simp [gl],fun i => List.prefix_append _ _,
    ?_,fun i j t => by rw [eq i j]; linarith,
    fun _ => ⟨List.replicate B false,by simp,hd _⟩⟩
  intro i j ne u hi hj
  have len : (w++g i).length = (w++g j).length := by simp [gl]
  apply ne
  apply g.injective
  apply List.append_cancel_left (as:=w)
  rcases List.prefix_or_prefix_of_prefix hi hj with a|a
  · exact a.eq_of_length len
  · exact (a.eq_of_length len.symm).symm

#print axioms every_root_tied
#print axioms copies
end
end Ties
