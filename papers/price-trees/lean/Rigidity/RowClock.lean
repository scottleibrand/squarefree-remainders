import Rigidity.RowData

namespace Rigidity
open Finset
noncomputable section

variable {k : ℕ} {B : ℝ}

def permuteRows (L : SplitRows k) (e : Equiv.Perm (Fin (k-1))) : SplitRows k where
  left i := L.left (e i)
  right i := L.right (e i)
  bit l i := L.bit l (e i)
  distinct := by
    intro x y h
    apply L.distinct
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun h i
  first i := L.first _
  second i := L.second _
  off i j hn := L.off _ _ (e.injective.ne hn)
  connected f h := L.connected f (by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact h i)

def orderRows (P : RowPaths k B) (e : Equiv.Perm (Fin (k-1))) : RowPaths k B where
  L := permuteRows P.L e
  v i := P.v (e i)
  leaf := P.leaf
  seed i := P.seed (e i)
  distinct := P.distinct.comp e.injective
  times i := P.times (e i)
  left i := P.left (e i)
  right i := P.right (e i)

theorem rowSort (P : RowPaths k B) : ∃ Q : RowPaths k B, rowOrdered Q := by
  let key (i : Fin (k-1)) := toLex (-blockTime blockScale (P.v i),
    toLex ((P.v i).length,(P.v i).reverse))
  have hi : Function.Injective key := by
    intro i j h
    have he := congrArg (fun x => (ofLex (ofLex x).2).2) h
    exact P.distinct (List.reverse_injective he)
  let s := univ.image key
  have hc : s.card = k-1 := by simp [s,card_image_of_injective _ hi]
  have aux (i : Fin (k-1)) : ∃ j, key j = s.orderEmbOfFin hc i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (s.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose a ha using aux
  have hainj : Function.Injective a := by
    intro i j h
    apply (s.orderEmbOfFin hc).injective
    rw [← ha,← ha,h]
  let e := Equiv.ofBijective a ⟨hainj,Finite.surjective_of_injective hainj⟩
  refine ⟨orderRows P e,?_⟩
  intro i j hij
  have h := (s.orderEmbOfFin hc).strictMono hij
  rw [← ha,← ha] at h
  simp only [key,Prod.Lex.toLex_lt_toLex,neg_lt_neg_iff,neg_inj] at h
  unfold blockBefore
  change blockTime blockScale (P.v (a j)) < blockTime blockScale (P.v (a i)) ∨ _
  exact h.imp_right (fun h' => ⟨h'.1.symm,h'.2⟩)

structure RowClock (P : RowPaths k B) (r : ℕ) where
  time : Fin (r+1) → ℝ
  desc : StrictAnti time
  low : ∀ j, B ≤ time j
  high : ∀ j, time j ≤ 1/2
  n : Fin (r+1) → ℕ
  increasing : StrictMono n
  pos : ∀ j, 0 < n j
  last : n (Fin.last r) = k-1
  start : Fin (k-1) → Fin (r+1)
  atPath : ∀ i, time (start i) = blockTime blockScale (P.v i)
  active : ∀ i j, start i ≤ j ↔ i.val < n j

theorem rowTime_bound (P : RowPaths k B) (i : Fin (k-1)) :
    blockTime blockScale (P.v i) ≤ 1/2 := by
  obtain ⟨w,hw⟩ := P.seed i
  rw [hw,blockSeed_time.2.2.2 w]
  exact mul_le_of_le_one_right (by norm_num)
    ((blockProduct_bounds _ _).2.trans
      (pow_le_one₀ (by norm_num [blockMax]) (by norm_num [blockMax])))

theorem rowClock_exists (hk : 2 ≤ k) {P : RowPaths k B} (hp : rowOrdered P) :
    ∃ r, Nonempty (RowClock P r) := by
  let key (i : Fin (k-1)) := -blockTime blockScale (P.v i)
  have hkey : Monotone key := by
    intro i j hij
    rcases hij.eq_or_lt with e|e
    · rw [e]
    exact neg_le_neg ((hp i j e).elim (fun h => h.le) (fun h => h.1.le))
  let s := univ.image key
  have hs : 0 < s.card := card_pos.mpr
    ⟨key ⟨0,by omega⟩,mem_image_of_mem _ (mem_univ _)⟩
  let r := s.card-1
  have hc : s.card = r+1 := by unfold r; omega
  let a := s.orderEmbOfFin hc
  let t (j : Fin (r+1)) := -a j
  have hd : StrictAnti t := fun _ _ h => neg_lt_neg (a.strictMono h)
  have atRow (i : Fin (k-1)) : ∃ j, a j = key i := by
    change key i ∈ Set.range a
    rw [show Set.range a = ↑s from s.range_orderEmbOfFin hc]
    exact mem_image_of_mem key (mem_univ _)
  choose start hstart using atRow
  have ht (j : Fin (r+1)) : ∃ i, key i = a j := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (s.orderEmbOfFin_mem hc j)
    exact ⟨i,hi⟩
  have hst : Monotone start := fun i j h => a.le_iff_le.mp
    (by rw [hstart,hstart]; exact hkey h)
  let active (j : Fin (r+1)) := univ.filter fun i => start i ≤ j
  have hnorm (i : Fin (k-1)) (j : Fin (r+1)) : i ∈ active j ↔ start i ≤ j := by
    simp [active]
  refine ⟨r,⟨⟨t,hd,?_,?_,fun j => (active j).card,?_,?_,?_,start,?_,?_⟩⟩⟩
  · intro j
    obtain ⟨i,hi⟩ := ht j
    simpa [t,← hi,key] using P.times i
  · intro j
    obtain ⟨i,hi⟩ := ht j
    simpa [t,← hi,key] using rowTime_bound P i
  · intro i j hij
    refine card_lt_card ((ssubset_iff_of_subset (show active i ⊆ active j from
      fun x hx => (hnorm x j).mpr (((hnorm x i).mp hx).trans hij.le))).mpr ?_)
    obtain ⟨l,hl⟩ := ht j
    have he : start l = j := a.injective ((hstart l).trans hl)
    exact ⟨l,(hnorm l j).mpr he.le,fun hx => hij.not_ge (he ▸ (hnorm l i).mp hx)⟩
  · intro j
    obtain ⟨l,hl⟩ := ht j
    exact card_pos.mpr ⟨l,(hnorm l j).mpr (a.injective ((hstart l).trans hl)).le⟩
  · simp [active,Fin.le_last]
  · intro i
    simp [t,hstart,key]
  · intro i j
    constructor
    · intro h
      have sub : Iic i ⊆ active j :=
        fun x hx => (hnorm x j).mpr ((hst (mem_Iic.mp hx)).trans h)
      simpa [Fin.card_Iic] using card_le_card sub
    · intro h
      by_contra h'
      have sub : active j ⊆ Iio i := fun x hx =>
        mem_Iio.mpr (lt_of_not_ge fun he => h' ((hst he).trans ((hnorm x j).mp hx)))
      exact h.not_ge (by simpa [Fin.card_Iio] using card_le_card sub)

theorem rowContext (P : RowPaths k B) (i : Fin (k-1)) :
    ∃ p g : List Bool, g.length = 6 ∧ p ++ g = P.v i := by
  have hl : 6 ≤ (P.v i).length := by
    obtain ⟨w,e⟩ := P.seed i
    rw [e,List.length_append,blockSeed_time.2.1]
    omega
  exact ⟨_,_,(List.length_drop.trans (Nat.sub_sub_self hl)),List.take_append_drop _ _⟩
end
end Rigidity
