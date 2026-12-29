import Rigidity.RowData

/-! Simultaneous decoding for the ordered rows of a cut. A single decoder
per leaf serves all rows, including repeated representatives. It stops at
the first unsplit vertex, even if the supplied bits below it disagree. -/
namespace Rigidity
noncomputable section
open scoped Classical

private lemma wire_time (u w : List Bool) :
    blockTime blockScale (u ++ w) ≤ blockTime blockScale u := by
  rw [blockTime_append]
  exact mul_le_of_le_one_right (blockTime_pos blockSeed_time.1 _).le
    ((blockProduct_bounds _ _).2.trans
      (pow_le_one₀ (by norm_num [blockMax]) (by norm_num [blockMax])))

private lemma wire_root {t : ℝ} {u w : List Bool}
    (h : blockRoot blockScale t u w) : blockRoot blockScale t u [] :=
  ⟨h.1, by simpa using h.2.1.trans (wire_time u w),h.2.2⟩

private lemma wire_disjoint {t : ℝ} {u v p q : List Bool}
    (hu : blockRoot blockScale t u []) (hv : blockRoot blockScale t v [])
    (e : u ++ p = v ++ q) : u = v ∧ p = q := by
  have aux {a b : List Bool} (ha : blockRoot blockScale t a []) (hb : blockRoot blockScale t b [])
      (z : List Bool) (hz : b = a ++ z) : b = a := by
    cases z using List.reverseRecOn with
    | nil => simpa using hz
    | append_singleton z i =>
      rw [← List.append_assoc] at hz
      exact (ha.1.not_ge ((hb.2.2 _ _ hz).trans
        (mul_le_mul_of_nonneg_left (wire_time a z) blockSigma_exact.2.2.1.le))).elim
  apply List.append_inj e
  rcases List.append_eq_append_iff.mp e with ⟨z,hz,_⟩ | ⟨z,hz,_⟩
  · rw [aux hu hv z hz]
  · rw [aux hv hu z hz]

/-- Return the label relative to u, stopping at the first inactive node. -/
private def wireLabel (t : ℝ) (u : List Bool) : List Bool → List Bool
  | [] => []
  | b :: w => if t ≤ blockTime blockScale u then b :: wireLabel t (u ++ [b]) w else []

private lemma wireLabel_idle {t : ℝ} (u w z : List Bool)
    (h : blockTime blockScale (u ++ w) < t) : wireLabel t u (w ++ z) = wireLabel t u w := by
  induction w generalizing u with
  | nil =>
    rw [List.append_nil] at h
    cases z <;> simp [wireLabel,h.not_ge]
  | cons b w ih =>
    have he := ih (u ++ [b]) (by simpa using h)
    simp only [List.cons_append,wireLabel,he]

private lemma wireLabel_active {t : ℝ} (u w : List Bool)
    (h : t ≤ blockTime blockScale (u ++ w)) (b : Bool) :
    wireLabel t u w = w ∧ wireLabel t u (w ++ [b]) = w ++ [b] := by
  induction w generalizing u with
  | nil =>
    rw [List.append_nil] at h
    simp [wireLabel,h]
  | cons c w ih =>
    have hu := h.trans (wire_time u _)
    obtain ⟨h1,h2⟩ := ih (u ++ [c]) (by simpa using h)
    simp only [wireLabel,hu,ite_true,List.cons_append,h1,h2,and_self]

private def wireBit (t : ℝ) (f : List Bool → ℕ → Bool) (v : List Bool) : Bool :=
  if h : ∃ x : List Bool × List Bool,
      blockRoot blockScale t x.1 [] ∧ x.1 ++ x.2 = v then
    f h.choose.1 (blockCode (wireLabel t h.choose.1 h.choose.2))
  else false

private lemma wireBit_under {t : ℝ} {u : List Bool} (f : List Bool → ℕ → Bool)
    (h : blockRoot blockScale t u []) (w : List Bool) :
    wireBit t f (u ++ w) = f u (blockCode (wireLabel t u w)) := by
  unfold wireBit
  split
  next he =>
    obtain ⟨eu,ew⟩ := wire_disjoint he.choose_spec.1 h he.choose_spec.2
    rw [eu,ew]
  next he => exact (he ⟨(u,w),h,rfl⟩).elim

/-- This includes inactive paths outside every recent block. -/
private lemma wireBit_idle {t : ℝ} (f : List Bool → ℕ → Bool)
    (v z : List Bool) (h : blockTime blockScale v < t) : wireBit t f (v ++ z) = wireBit t f v := by
  by_cases e : ∃ x : List Bool × List Bool, blockRoot blockScale t x.1 [] ∧ x.1 ++ x.2 = v
  · obtain ⟨⟨u,w⟩,hu,rfl⟩ := e
    rw [List.append_assoc,wireBit_under f hu,wireBit_under f hu,wireLabel_idle _ _ _ h]
  have en : ¬ ∃ x : List Bool × List Bool,
      blockRoot blockScale t x.1 [] ∧ x.1 ++ x.2 = v ++ z := by
    rintro ⟨⟨u,w⟩,hu,he⟩
    change u ++ w = v ++ z at he
    rcases List.append_eq_append_iff.mp he with ⟨q,hq,_⟩|⟨q,hq,_⟩
    · exact e ⟨(u,q),hu,hq.symm⟩
    · have ht : t ≤ blockTime blockScale u := by simpa using hu.2.1
      rw [hq] at ht
      exact h.not_ge (ht.trans (wire_time _ _))
  simp only [wireBit,e,en,dite_false]


private lemma wireCode_edge (w : List Bool) (b : Bool) :
    blockCode (w ++ [b]) = 2 * blockCode w + b.toNat := by
  unfold blockCode
  generalize 1 = q
  induction w generalizing q with
  | nil => rfl
  | cons c w ih => exact ih (2*q + c.toNat)

private lemma wireBit_left {t : ℝ} {u : List Bool} (f : List Bool → ℕ → Bool)
    (hu : blockRoot blockScale t u [])
    (hf : ∀ w, blockRoot blockScale t u w → f u (blockCode w) = f u (2*blockCode w))
    (w : List Bool) (d : ℕ) :
    wireBit t f (u ++ w ++ List.replicate d false) = wireBit t f (u ++ w) := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    by_cases ht : t ≤ blockTime blockScale (u ++ w)
    · have hw : blockRoot blockScale t u w := ⟨hu.1,ht,hu.2.2⟩
      have hz : u ++ w ++ List.replicate (d+1) false =
          u ++ (w ++ [false]) ++ List.replicate d false := by simp [List.replicate_succ]
      rw [hz,ih,wireBit_under f hu,wireBit_under f hu,
        (wireLabel_active _ _ ht false).2,(wireLabel_active _ _ ht false).1,wireCode_edge]
      simpa using (hf w hw).symm
    · exact wireBit_idle f _ _ (lt_of_not_ge ht)

private lemma wireBit_child {t : ℝ} {u w : List Bool} (f : List Bool → ℕ → Bool)
    (h : blockRoot blockScale t u w)
    (hf : ∀ z, blockRoot blockScale t u z → f u (blockCode z) = f u (2*blockCode z))
    (b : Bool) (d : ℕ) :
    wireBit t f (u ++ w ++ [b] ++ List.replicate d false) =
      f u (2 * blockCode w + b.toNat) := by
  rw [List.append_assoc u w [b],wireBit_left f (wire_root h) hf,
    wireBit_under f (wire_root h),(wireLabel_active _ _ h.2.1 b).2,wireCode_edge]

private lemma wireBefore_asymm (T : List Bool → ℝ) {v w : List Bool}
    (h : blockBefore T v w) (h' : blockBefore T w v) : False := by
  rcases h with h|⟨e,h⟩
  · rcases h' with h'|⟨e',_⟩
    · exact h.not_ge h'.le
    · exact h.ne e'.symm
  rcases h' with h'|⟨_,h'⟩
  · exact h'.ne e.symm
  rcases h with h|⟨d,h⟩ <;> rcases h' with h'|⟨d',h'⟩
  · exact h.not_ge h'.le
  · exact h.ne d'.symm
  · exact h'.ne d.symm
  · exact lt_asymm h h'

private lemma wire_row_order {u v w : List Bool} {t : ℝ} {i j : ℕ}
    (hv : blockRoot blockScale t u v) (hw : blockRoot blockScale t u w)
    (h : blockBefore (blockTime blockScale) (u ++ v) (u ++ w))
    (hi : i < (clockRows blockScale t u).length)
    (hj : j < (clockRows blockScale t u).length)
    (ei : ((clockRows blockScale t u).getD i (0,[])).1 = blockCode v)
    (ej : ((clockRows blockScale t u).getD j (0,[])).1 = blockCode w) : i < j := by
  have hb := (blockOrder_iff blockSeed_time.1 u v w).mp h
  have ev := (blockCode_valid _ (blockRoot_short blockSeed_time.1 hv)).2.2
  have ew := (blockCode_valid _ (blockRoot_short blockSeed_time.1 hw)).2.2
  have hs : (clockRows blockScale t u).Pairwise (fun x y =>
      blockBefore (blockProduct (blockType u)) (blockWord x.1) (blockWord y.1)) :=
    List.Pairwise.filter _ (List.pairwise_map.mp (blockWords_sorted _))
  simp only [List.getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
    at ei ej
  by_contra! hji
  apply wireBefore_asymm _ hb
  rcases hji.eq_or_lt with rfl|hlt
  · have he : w = v := by rw [← ew,← ev,← ei,← ej]
    rw [he] at hb ⊢
    exact hb
  · have hl := List.pairwise_iff_getElem.mp hs j i hj hi hlt
    simpa only [ej,ei,ev,ew] using hl


variable {k : ℕ} {B t : ℝ} {n : ℕ}

private lemma wire_ext (P : RowPaths k B) {i : ℕ} (hi : i < k-1) :
    extendPath (k:=k) P.v i = P.v ⟨i,hi⟩ := by simp [extendPath,hi]

private lemma wire_schedule (P : RowPaths k B) (h : rowOrdered P)
    (hn : n ≤ k-1)
    (active : ∀ i : Fin (k-1), i.val < n ↔ t ≤ blockTime blockScale (P.v i)) :
    let v := extendPath (k:=k) P.v
    ∃ first : ℕ, (∀ i, i < n → i < first → t ≤ blockSigma * blockTime blockScale (v i)) ∧
      ∀ i, first ≤ i → i < n → blockSigma * blockTime blockScale (v i) < t ∧
        t ≤ blockTime blockScale (v i) := by
  intro v
  have hex : ∃ i : ℕ, n ≤ i ∨ blockSigma * blockTime blockScale (v i) < t :=
    ⟨n,Or.inl le_rfl⟩
  refine ⟨Nat.find hex,fun i _ hi => le_of_not_gt (fun e => Nat.find_min hex hi (.inr e)),?_⟩
  intro i hi hb
  have hv (j : ℕ) (hj : j < n) : v j = P.v ⟨j,hj.trans_le hn⟩ := wire_ext P _
  refine ⟨?_,by rw [hv i hb]; exact (active _).mp hb⟩
  have h0 := hi.trans_lt hb
  have hlt := (Nat.find_spec hex).resolve_left h0.not_ge
  rcases hi.eq_or_lt with rfl|h1
  · exact hlt
  have ho := h ⟨_,h0.trans_le hn⟩ ⟨_,hb.trans_le hn⟩ h1
  rw [← hv _ h0,← hv _ hb] at ho
  have hle : blockTime blockScale (v i) ≤ blockTime blockScale (v (Nat.find hex)) :=
    ho.elim (fun h' => h'.le) (fun h' => h'.1.le)
  exact (mul_le_mul_of_nonneg_left hle blockSigma_exact.2.2.1.le).trans_lt hlt

private lemma wire_rows (v : ℕ → List Bool) (first : ℕ)
    (recent : ∀ i, first ≤ i → i < n → blockSigma * blockTime blockScale (v i) < t ∧
        t ≤ blockTime blockScale (v i)) :
    ∃ (key word : ℕ → List Bool) (pos : ℕ → ℕ),
      ∀ i, first ≤ i → i < n →
        let u := key i
        u ++ word i = v i ∧ blockRoot blockScale t u (word i) ∧
          pos i < (clockRows blockScale t u).length ∧
          ((clockRows blockScale t u).getD (pos i) (0,[])).1 = blockCode (word i) := by
  have ex (i : ℕ) : ∃ (u w : List Bool) (j : ℕ), first ≤ i → i < n →
      u ++ w = v i ∧ blockRoot blockScale t u w ∧
        j < (clockRows blockScale t u).length ∧
        ((clockRows blockScale t u).getD j (0,[])).1 = blockCode w := by
    by_cases h : first ≤ i ∧ i < n
    · obtain ⟨hr,ht⟩ := recent _ h.1 h.2
      obtain ⟨u,w,e,hu⟩ := blockRoot_exists blockSeed_time.1 _ hr ht
      obtain ⟨j,hj,hc,_⟩ := clockBits_target blockSeed_time.1 _ _ hu
      exact ⟨u,w,j,fun _ _ => ⟨e,hu,hj,hc⟩⟩
    · exact ⟨[],[],0,fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose root word pos hh using ex
  exact ⟨root,word,pos,hh⟩


private def wireColumn (P : RowPaths k B) (t : ℝ) (f : List Bool → ℕ → Bool) : BitColumn k :=
  fun i => wireBit t f (P.leaf i)

private lemma wire_mem (P : RowPaths k B)
    (active : ∀ i : Fin (k-1), i.val < n ↔ t ≤ blockTime blockScale (P.v i))
    (f : List Bool → ℕ → Bool) : liftBits (wireColumn P t f) ∈ rowSpace P.L n := by
  intro i hi
  have ht := lt_of_not_ge (fun he => hi.not_gt ((active i).mpr he))
  obtain ⟨l,el⟩ := P.left i
  obtain ⟨r,er⟩ := P.right i
  simp only [liftBits,wireColumn,el,er,List.append_assoc,wireBit_idle _ _ _ ht]

private lemma wire_map (P : RowPaths k B) {i : ℕ} (hi : i < k-1)
    (f : List Bool → ℕ → Bool) {u w : List Bool}
    (hv : u ++ w = extendPath (k:=k) P.v i)
    (h : blockRoot blockScale t u w)
    (hf : ∀ z, blockRoot blockScale t u z → f u (blockCode z) = f u (2*blockCode z)) :
    rowMap P.L (liftBits (wireColumn P t f)) i =
      (if f u (2 * blockCode w + 1) then 1 else 0) - (if f u (2 * blockCode w) then 1 else 0) := by
  rw [wire_ext P hi] at hv
  obtain ⟨l,el⟩ := P.left ⟨i,hi⟩
  obtain ⟨r,er⟩ := P.right ⟨i,hi⟩
  simp only [rowMap,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi,liftBits,wireColumn,
    el,er,← hv,wireBit_child f h hf, Bool.toNat_true,Bool.toNat_false,Nat.add_zero]

/-- An active prefix of any ordered row geometry admits a simultaneous
wiring. Equal block roots use a common sample via a canonical preimage.
Other slots do not constrain the decoder. -/
theorem rowWiring {k : ℕ} {B t : ℝ} (P : RowPaths k B) (h : rowOrdered P)
    {n : ℕ} (hn : n ≤ k-1) (_ht : 0 < t)
    (active : ∀ i : Fin (k-1), i.val < n ↔ t ≤ blockTime blockScale (P.v i)) :
    Nonempty (BlockWiring (rowSpace P.L n) (rowMap P.L) n (extendPath (k:=k) P.v) t) := by
  -- Positivity is part of the stage interface. The decoder only compares thresholds.
  obtain ⟨first,old,recent⟩ := wire_schedule P h hn active
  obtain ⟨key,word,pos,here⟩ := wire_rows _ _ recent
  let root : Fin (n+1) → List Bool := fun i => key i.val
  let tag : ℕ → Fin (n+1) := fun i => Function.invFun root (key i)
  have tagKey (i : ℕ) (hi : i < n) : root (tag i) = key i :=
    Function.invFun_eq ⟨⟨i,by omega⟩,rfl⟩
  refine ⟨{ m := n, root := root, first := first, old := old, tag := tag,
            word := word, pos := pos, recent := ?_, order := ?_,
            read := fun f => wireColumn P t (fun u => f (Function.invFun root u)), decode := ?_ }⟩
  · intro i hi hb
    rw [tagKey i hb]
    exact here i hi hb
  · intro i j hi hij hj he
    have hi' := hij.trans hj
    have hkey : key j = key i := by rw [←tagKey j hj,he,tagKey i hi']
    obtain ⟨ei,ri,bi,ci⟩ := here i hi hi'
    obtain ⟨ej,rj,bj,cj⟩ := here j (hi.trans hij.le) hj
    rw [hkey] at ej rj bj cj
    refine wire_row_order ri rj ?_ bi bj ci cj
    rw [ei,ej,wire_ext P (hi'.trans_le hn),wire_ext P (hj.trans_le hn)]
    exact h _ _ hij
  · intro f hf
    let g := fun u => f (Function.invFun root u)
    refine ⟨wire_mem P active g,?_⟩
    intro i hi hb
    obtain ⟨e,hr,_⟩ := here i hi hb
    apply wire_map P (hb.trans_le hn) g e hr
    intro z hz
    obtain ⟨j,hj,ej,_⟩ := clockBits_target blockSeed_time.1 _ _ hz
    have hl := tagKey i hb
    have hrow : j < (clockRows blockScale t (root (tag i))).length := hl.symm ▸ hj
    have he := hf (tag i) j hrow
    simp only [List.getD,List.getElem?_eq_getElem hj,Option.getD_some] at ej
    simp only [hl,ej] at he
    exact he

end
end Rigidity
