import Rigidity.BitRecovery
import Rigidity.ProductBits
import Rigidity.LocalPayments

/-! Discrete data needed for one simultaneous block reading.
The leaf decoder must work for every assignment that propagates left,
and must have the indicated differences, including on null outcomes. -/
namespace Rigidity
noncomputable section
open scoped Classical

structure BlockWiring {k : ℕ} (V : RowSpace k) (D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ))
    (n : ℕ) (v : ℕ → List Bool) (t : ℝ) where
  m : ℕ
  root : Fin (m+1) → List Bool
  first : ℕ
  old : ∀ i, i < n → i < first → t ≤ blockSigma * blockTime blockScale (v i)
  tag : ℕ → Fin (m+1)
  word : ℕ → List Bool
  pos : ℕ → ℕ
  recent : ∀ i, first ≤ i → i < n →
    root (tag i) ++ word i = v i ∧ blockRoot blockScale t (root (tag i)) (word i) ∧
    pos i < (clockRows blockScale t (root (tag i))).length ∧
    ((clockRows blockScale t (root (tag i))).getD (pos i) (0,[])).1 = blockCode (word i)
  order : ∀ i j, first ≤ i → i < j → j < n → tag j = tag i → pos i < pos j
  read : (Fin (m+1) → ℕ → Bool) → BitColumn k
  decode : ∀ f, (∀ b i (hi : i < (clockRows blockScale t (root b)).length),
      let w := ((clockRows blockScale t (root b))[i]'hi).1
      f b w = f b (2*w)) →
    liftBits (read f) ∈ V ∧ ∀ i, first ≤ i → i < n →
      let w := blockCode (word i)
      D (liftBits (read f)) i = (if f (tag i) (2*w+1) then 1 else 0) -
        (if f (tag i) (2*w) then 1 else 0)

variable {k n : ℕ} {V : RowSpace k} {D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)}
    {v : ℕ → List Bool} {t : ℝ}

theorem wiredPiece (W : BlockWiring V D n v t)
    (pad : ∀ x ∈ V, ∀ j, n ≤ j → D x j = 0) :
    ∃ a : ReversePiece k n D, (∀ x, liftBits (a.bits x) ∈ V) ∧
      ∀ i, i < n → paidAt blockScale t (v i) (a.credit i) := by
  let r (b : Fin (W.m+1)) := trieRun (clockRows blockScale t (W.root b))
  let f (x : ProductSamples r) (b : Fin (W.m+1)) := clockBits blockSeed_time.1 t (W.root b) (x b)
  have dec (x : ProductSamples r) := W.decode (f x)
    (fun b i h => (clockBits_realize blockSeed_time.1 t (W.root b) (x b) i h).1)
  let c (i : ℕ) := if W.first ≤ i then (r (W.tag i)).credit (W.pos i) else 0
  have here (i : ℕ) (hi : W.first ≤ i) (hn : i < n) (x : ProductSamples r) :
      D (liftBits (W.read (f x))) i = (r (W.tag i)).d (x (W.tag i)) (W.pos i) := by
    obtain ⟨_,_,hl,hc⟩ := W.recent i hi hn
    simp only [List.getD,List.getElem?_eq_getElem hl,Option.getD_some] at hc
    rw [(dec x).2 i hi hn]
    have hd := (clockBits_realize blockSeed_time.1 t (W.root (W.tag i))
      (x (W.tag i)) (W.pos i) hl).2
    simp only [hc] at hd
    exact hd.symm
  refine productPiece_exists V (fun a => ∀ i, i < n → paidAt blockScale t (v i) (a i))
    r (fun x => W.read (f x)) (fun x => (dec x).1) pad c ?_ ?_
  · intro i hn
    by_cases hi : W.first ≤ i
    · refine .inr ⟨W.tag i,W.pos i,?_,by simp [c,hi],here i hi hn,?_⟩
      · rw [show (r (W.tag i)).length = _ from trie_length _]
        exact (W.recent i hi hn).2.2.1
      · intro j hj he
        exact ⟨W.tag j,W.pos j,W.order i j hi hj he,here j (hi.trans hj.le) he⟩
    · exact .inl (by simp [c,hi])
  · intro i hn
    by_cases hi : W.first ≤ i
    · obtain ⟨h1,h2,h3,h4⟩ := W.recent i hi hn
      exact .inr ⟨_,_,_,h1,h2,h3,h4,ite_eq_left hi⟩
    · exact .inl ⟨W.old i hn (lt_of_not_ge hi),ite_eq_right hi⟩

end
end Rigidity
