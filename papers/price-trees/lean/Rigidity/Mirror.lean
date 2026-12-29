import Rigidity.ConvRetain

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {L : SplitRows k} {v j : Slot k}

/-- The block immediately before a split. A reflection is applied only
to a nonconstant block, so it preserves lower-price histories. -/
def inBlock (L : SplitRows k) (v : Slot k) (z : Fin k) : Prop :=
  ∀ i, i < v → L.bit z i = L.bit (L.left v) i

def mixedBlock (L : SplitRows k) (v : Slot k) (x : BitColumn k) : Prop :=
  ∃ a b, inBlock L v a ∧ inBlock L v b ∧ x a ≠ x b

def mirror (L : SplitRows k) (v : Slot k) (x : BitColumn k) : BitColumn k :=
  fun z => if inBlock L v z ∧ mixedBlock L v x then !(x z) else x z

theorem block_edge (h : v ≤ j) : inBlock L v (L.left j) ↔ inBlock L v (L.right j) :=
  ⟨fun e i hi => (L.off j i (hi.trans_le h).ne).symm.trans (e i hi),
   fun e i hi => (L.off j i (hi.trans_le h).ne).trans (e i hi)⟩

theorem block_left (L : SplitRows k) (v : Slot k) : inBlock L v (L.left v) :=
  fun _ _ => rfl

theorem block_above (e : j < v) (h : inBlock L v (L.left j) ∨ inBlock L v (L.right j)) :
    splitAncestor L j v := by
  refine ⟨e,fun i hi => ?_⟩
  rcases h with h|h
  · exact h i (hi.trans e)
  exact (L.off j i hi.ne).trans (h i (hi.trans e))

theorem mirror_mixed (L : SplitRows k) (v : Slot k) (x : BitColumn k) :
    mixedBlock L v (mirror L v x) ↔ mixedBlock L v x := by
  by_cases h : mixedBlock L v x
  · refine iff_of_true ?_ h
    obtain ⟨a,b,ha,hb,e⟩ := id h
    exact ⟨a,b,ha,hb,by simpa [mirror,ha,hb,h]⟩
  have he : mirror L v x = x := by ext; simp [mirror,h]
  rw [he]

theorem mirror_twice (L : SplitRows k) (v : Slot k) : Function.Involutive (mirror L v) := by
  intro x
  funext z
  by_cases e : inBlock L v z ∧ mixedBlock L v x
  · simp [mirror,mirror_mixed,e.1,e.2]
  simp only [mirror,mirror_mixed,e,↓reduceIte]

theorem mirror_inside {z : Fin k} (hz : inBlock L v z) {x : BitColumn k} (h : mixedBlock L v x) :
    liftBits (mirror L v x) z = 1 - liftBits x z := by
  cases e : x z <;> simp [mirror,liftBits,h,hz,e]

theorem mirror_sign (L : SplitRows k) (v j : Slot k) (x : BitColumn k)
    (h : ¬ splitAncestor L j v) :
    splitLetter L j (mirror L v x) =
      if v = j ∨ splitAncestor L v j then -splitLetter L j x else splitLetter L j x := by
  by_cases ha : v = j ∨ splitAncestor L v j
  · have hl : inBlock L v (L.left j) := by
      rcases ha with rfl|e
      · exact block_left _ _
      exact fun _ hi => (e.2 _ hi).symm
    have hr := (block_edge (L := L) (show v ≤ j from ha.elim le_of_eq (fun e => e.1.le))).mp hl
    rw [ite_eq_left ha]
    by_cases hm : mixedBlock L v x
    · unfold splitLetter
      rw [mirror_inside hl hm,mirror_inside hr hm]
      ring
    have he : x (L.left j) = x (L.right j) := by
      by_contra ne
      exact hm ⟨_,_,hl,hr,ne⟩
    simp [splitLetter,liftBits,mirror,hm,he]

  have e : ¬ (inBlock L v (L.left j) ∨ inBlock L v (L.right j)) := by
    intro hh
    rcases lt_or_ge j v with hj|hj
    · exact h (block_above hj hh)
    have hl := hh.elim id (block_edge hj).mpr
    exact ha (or_iff_not_imp_left.mpr fun ne => ⟨hj.lt_of_ne ne,fun _ hi => (hl _ hi).symm⟩)
  simp [splitLetter,ha,mirror,liftBits,(not_or.mp e).1,(not_or.mp e).2]

private theorem constant_inside (hc : canonicalRows L) (v : Slot k) (z : Fin k → ℚ)
    (hz : ∀ j, v = j ∨ splitAncestor L v j → rowMap L z j.val = 0)
    {a b : Fin k} (ha : inBlock L v a) (hb : inBlock L v b) : z a = z b := by
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (rowMap_remainder L z)
  have t := (congrFun e a).symm.trans (congrFun e b)
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] at t
  have he (j : Slot k) (hj : ¬ (v = j ∨ splitAncestor L v j)) : L.bit a j = L.bit b j := by
    rcases lt_trichotomy j v with h|h|h
    · exact (ha j h).trans (hb j h).symm
    · exact (hj (.inl h.symm)).elim
    have u {w} (hw : inBlock L v w) : L.bit w j = false := by
      by_contra! hh
      have eh : L.bit w j = true := by simpa using hh
      exact hj (.inr ⟨h, fun i hi => (hw i hi).symm.trans (hc j w eh i (hi.trans h))⟩)
    rw [u ha,u hb]

  have hsum : (∑ j : Slot k, rowMap L z j.val • rowIndicator L j a) =
      ∑ j : Slot k, rowMap L z j.val • rowIndicator L j b := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : v = j ∨ splitAncestor L v j
    · simp [hz j hj]
    simp [rowIndicator,liftBits,he j hj]
  rw [hsum] at t
  exact sub_left_inj.mp t

theorem block_bits (hc : canonicalRows L) {x y : BitColumn k}
    (h : ∀ j, v = j ∨ splitAncestor L v j → splitLetter L j x = splitLetter L j y)
    (hm : mixedBlock L v x) {z} (hz : inBlock L v z) : x z = y z := by
  obtain ⟨a,b,ha,hb,ne⟩ := hm
  have e {u w} (hu : inBlock L v u) (hw : inBlock L v w) :=
    constant_inside hc v (liftBits x - liftBits y) (by
      intro j hj
      rw [map_sub,Pi.sub_apply,rowMap_apply,rowMap_apply]
      exact sub_eq_zero.mpr (h j hj)) hu hw
  have ea := e ha hb
  have eb := e ha hz
  simp only [Pi.sub_apply,liftBits] at ea eb
  have eq : (if x a then (1:ℚ) else 0) - (if y a then 1 else 0) = 0 := by
    split_ifs at ea ⊢ <;> norm_num at * <;> grind
  rw [eq] at eb
  split_ifs at eb <;> norm_num at * <;> grind

theorem mirror_congr (hc : canonicalRows L) {x y : BitColumn k}
    (hj : splitLetter L j x = splitLetter L j y)
    (h : splitAncestor L j v → ∀ i, v = i ∨ splitAncestor L v i →
      splitLetter L i x = splitLetter L i y) :
    splitLetter L j (mirror L v x) = splitLetter L j (mirror L v y) := by
  by_cases e : splitAncestor L j v
  · have flip (z) (hz : inBlock L v z) : mixedBlock L v x → x z = y z :=
      fun hm => block_bits hc (h e) hm hz
    have flip' (z) (hz : inBlock L v z) : mixedBlock L v y → y z = x z :=
      fun hm => block_bits hc (fun i hi => (h e i hi).symm) hm hz
    have eq : mixedBlock L v x ↔ mixedBlock L v y := by
      constructor
      · intro m
        obtain ⟨a,b,ha,hb,ne⟩ := id m
        exact ⟨_,_,ha,hb,by rwa [← flip _ ha m,← flip _ hb m]⟩
      intro m
      obtain ⟨a,b,ha,hb,ne⟩ := id m
      exact ⟨_,_,ha,hb,by rwa [← flip' _ ha m,← flip' _ hb m]⟩
    have add (z) : liftBits (mirror L v x) z - liftBits (mirror L v y) z =
        liftBits x z - liftBits y z := by
      by_cases h' : inBlock L v z ∧ mixedBlock L v x
      · simp [mirror,liftBits,h'.1,h'.2,eq.mp h'.2,flip z h'.1 h'.2]
      simp only [liftBits,mirror,← eq,h',↓reduceIte]
    unfold splitLetter at *
    linarith [add (L.right j),add (L.left j)]
  rw [mirror_sign _ _ _ _ e,mirror_sign _ _ _ _ e,hj]

def supportedBits (L : SplitRows k) (A : SplitSet k) (x : BitColumn k) :=
  ∀ v, v ∉ A → splitLetter L v x = 0

theorem mirror_support {i : Fin k} {A : SplitSet k} (ha : legalSplits L i A)
    (hv : v ∈ A) {x : BitColumn k} (hx : supportedBits L A x) :
    supportedBits L A (mirror L v x) := by
  intro j hj
  rw [mirror_sign _ _ _ _ (fun e => hj (ha.ancestor e hv)),hx j hj]
  simp

def tailObservation (L : SplitRows k) (π : Equiv.Perm (Slot k)) (n : ℕ)
    (x y : BitColumn k) : Prop := ∀ j, n ≤ (π j).val → splitLetter L j x = splitLetter L j y

theorem ancestor_trans {u : Slot k} (h : splitAncestor L j v) (g : splitAncestor L v u) :
    splitAncestor L j u :=
  ⟨h.1.trans g.1,fun i hi => (h.2 i hi).trans (g.2 i (hi.trans h.1))⟩

theorem mirror_tail (hc : canonicalRows L) (v : Slot k) (π : Equiv.Perm (Slot k))
    (ho : ∀ j u, splitAncestor L j u → π j < π u) (n : ℕ) {x y : BitColumn k}
    (h : tailObservation L π n x y) : tailObservation L π n (mirror L v x) (mirror L v y) := by
  intro j hj
  apply mirror_congr hc (h _ hj)
  intro he i hi
  rcases hi with rfl|hi
  · exact h _ (hj.trans (ho _ _ he).le)
  exact h _ (hj.trans (ho _ _ (ancestor_trans he hi)).le)

end
end Rigidity
