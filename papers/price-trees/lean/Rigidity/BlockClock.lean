import Rigidity.BlockLocality
import Rigidity.DepthSound
import Rigidity.DepthCheck

/-! Exact change of scale between the binary paths of BlockLocality and
the integer arithmetic of DepthProfile. The clock has no truncation on
any of the four types or the 31 admissible word codes. -/
namespace Rigidity
noncomputable section

/-- Unlike the row code 1w, the six-bit context g has no leading marker. -/
def blockValue := blockCodeFrom 0

private lemma code_value (x : ℕ) (w : List Bool) :
    blockCodeFrom x w = x * 2^w.length + blockValue w := by
  induction w generalizing x with
  | nil => simp [blockValue,blockCodeFrom]
  | cons b w ih =>
    rw [blockCodeFrom,show blockValue (b :: w) = blockCodeFrom b.toNat w by simp [blockValue,blockCodeFrom],
      ih,ih b.toNat,List.length_cons,pow_succ]
    ring

theorem blockValue_lt (w : List Bool) : blockValue w < 2 ^ w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons b w ih =>
    rw [show blockValue (b :: w) = blockCodeFrom b.toNat w by simp [blockValue,blockCodeFrom],
      code_value,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

private lemma code_append (x : ℕ) (a w : List Bool) :
    blockCodeFrom x (a ++ w) = blockCodeFrom (blockCodeFrom x a) w := by
  induction a generalizing x with
  | nil => rfl
  | cons b a ih => exact ih _

theorem blockValue_append (a w : List Bool) :
    blockValue (a ++ w) = blockValue a * 2 ^ w.length + blockValue w :=
  (code_append 0 a w).trans (code_value _ w)

private lemma type_value (x : ℕ) (a : Suffix) (h : x % 4 = blockIndex a) (w : List Bool) :
    blockCodeFrom x w % 4 = blockIndex (blockTypeFrom a w) := by
  induction w generalizing a x with
  | nil => exact h
  | cons b w ih =>
    rw [blockCodeFrom,blockTypeFrom]
    apply ih
    unfold blockIndex at *
    simp only
    have := a.2.toNat_le
    have := b.toNat_le
    omega

theorem ancestorWord_exact (a w : List Bool) :
    ancestorWord (blockValue (a ++ w)) w.length = blockCode w := by
  rw [ancestorWord,blockValue_append,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (blockValue_lt w),blockCode,code_value,one_mul]

theorem ancestorType_exact (a w : List Bool) :
    ancestorType (blockValue (a ++ w)) w.length = blockIndex (blockType a) := by
  rw [ancestorType,blockValue_append,add_comm,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (blockValue_lt w),zero_add]
  exact type_value 0 (false,false) rfl a

private lemma den_pos : (0:ℝ) < treeDen := by norm_num [treeDen]

/-- The exact integer recurrence uses one digit of the suffix table per
step and keeps the same denominator even when the length changes. -/
private def clockRec (a : Suffix) : List Bool → Bool
  | [] => wordTicks (blockIndex a) (blockCode []) == treeDen ^ 5
  | b :: w =>
    wordTicks (blockIndex a) (blockCode (b :: w)) * treeDen ==
      treeRatios[4*a.1.toNat + 2*a.2.toNat + b.toNat]?.getD 0 *
        wordTicks (blockIndex (a.2,b)) (blockCode w)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
private lemma clock_rec_all (a : Suffix) :
    (blockWords a).all (clockRec a) = true := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
private lemma clock_dvd_all (a : Suffix) :
    (blockWords a).all (fun w => decide (0 < wordTicks (blockIndex a) (blockCode w) ∧
      wordTicks (blockIndex a) (blockCode w) ∣ depthClock)) = true := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide +kernel

theorem wordTicks_dvd (a : Suffix) (w : List Bool) (hw : w.length ≤ 4) :
    0 < wordTicks (blockIndex a) (blockCode w) ∧ wordTicks (blockIndex a) (blockCode w) ∣ depthClock :=
  of_decide_eq_true (List.all_eq_true.mp (clock_dvd_all a) _ ((blockWords_iff a w).mpr hw))

theorem wordTicks_exact (a : Suffix) (w : List Bool) (hw : w.length ≤ 4) :
    (wordTicks (blockIndex a) (blockCode w) : ℝ) / treeDen ^ 5 = blockProduct a w := by
  induction w generalizing a with
  | nil =>
    have h := List.all_eq_true.mp (clock_rec_all a) [] ((blockWords_iff a []).mpr hw)
    rw [clockRec,beq_iff_eq] at h
    rw [h,Nat.cast_pow,div_self (pow_pos den_pos _).ne',blockProduct]
  | cons b w ih =>
    have h := List.all_eq_true.mp (clock_rec_all a) _ ((blockWords_iff a _).mpr hw)
    rw [clockRec,beq_iff_eq] at h
    rw [List.length_cons] at hw
    rw [blockProduct,edge_table,← ih _ (by omega)]
    have hd := den_pos
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_right_comm]
    rw [div_eq_div_iff (pow_pos hd _).ne' hd.ne']
    rw [mul_comm _ ((treeDen:ℝ)^5),← mul_div_assoc]
    field_simp
    exact_mod_cast h


private lemma tick_ratio (m n : ℕ) (hn : 0 < n) (hd : n ∣ depthClock) :
    tick (m * depthClock / n) = (m : ℝ) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [tick,Nat.cast_div (dvd_mul_of_dvd_right hd m) hn'.ne',Nat.cast_mul,
    div_right_comm,mul_div_cancel_right₀ _ clock_pos.ne']

private lemma sigma_ratio : (sigmaNumer : ℝ) / treeDen ^ 5 = blockSigma := by
  rw [sigmaNumer,blockSigma,blockMax,div_pow,Nat.cast_pow]
  norm_num [treeDen]

theorem sigmaTick_exact : tick sigmaTick = blockSigma := by
  rw [sigmaTick,tick_ratio _ _ (by decide +kernel) (by decide +kernel),Nat.cast_pow,sigma_ratio]

/-- Change scale in the bound for an arbitrary row of the table, relative
to target label w. Both natural-number divisions are exact. -/
theorem wordBound_exact (a : Suffix) (v w : List Bool) (hv : v.length ≤ 4) (hw : w.length ≤ 4) :
    tick (wordTicks (blockIndex a) (blockCode v) * depthClock /
      wordTicks (blockIndex a) (blockCode w)) = blockProduct a v / blockProduct a w := by
  obtain ⟨hn,hd⟩ := wordTicks_dvd a w hw
  rw [tick_ratio _ _ hn hd,← wordTicks_exact a v hv,← wordTicks_exact a w hw,
    div_div_div_cancel_right₀ (pow_pos den_pos _).ne']

theorem blockLow_exact (a w : List Bool) (hw : w.length ≤ 4) :
    tick (blockLow (blockValue (a ++ w)) w.length) =
      blockSigma / blockProduct (blockType a) w := by
  obtain ⟨hn,hd⟩ := wordTicks_dvd (blockType a) w hw
  rw [blockLow,ancestorType_exact,ancestorWord_exact,tick_ratio _ _ hn hd,
    ← sigma_ratio,← wordTicks_exact _ w hw,div_div_div_cancel_right₀ (pow_pos den_pos _).ne']

private lemma tick_min (x y : ℕ) : tick (min x y) = min (tick x) (tick y) := by
  rw [tick,tick,tick,Nat.cast_min,min_div_div_right clock_pos.le]

private lemma tick_max (x y : ℕ) : tick (max x y) = max (tick x) (tick y) := by
  rw [tick,tick,tick,Nat.cast_max,max_div_div_right clock_pos.le]

theorem blockHigh_four (g : ℕ) : tick (blockHigh g 4) = 1 := by
  simp only [blockHigh,beq_self_eq_true,ite_true]
  exact div_self clock_pos.ne'

theorem blockHigh_lt_four (q : List Bool) (b : Bool) (w : List Bool) (hw : w.length < 4) :
    tick (blockHigh (blockValue (q ++ [b] ++ w)) w.length) =
      min 1 (blockSigma / (blockProduct (blockType (q ++ [b])) w * edge (blockType q) b)) := by
  have he : (w.length == 4) = false := by simp [hw.ne]
  have hq : blockType (q ++ [b]) = ((blockType q).2,b) := by
    unfold blockType
    generalize (false,false) = a
    induction q generalizing a with
    | nil => rfl
    | cons c q ih => exact ih (a.2,c)
  simp only [blockHigh,he,Bool.false_eq_true,ite_false]
  rw [tick_min,
    show tick depthClock = 1 from div_self clock_pos.ne',List.append_assoc]
  change min 1 (tick (blockLow (blockValue (q ++ (b :: w))) (b :: w).length)) = _
  rw [blockLow_exact q _ (by simp [hw]),blockProduct,hq,mul_comm (edge (blockType q) b)]

/-- The clock interval is exactly the half-open geometric slice, including
the case j = 4 in which no parent bit is available in the six-letter context. -/
theorem blockSlice_clock {s : ℝ} (a w : List Bool) (hlen : a.length + w.length = 6)
    (hw : w.length ≤ 4) :
    blockSlice s a w ↔
      tick (blockLow (blockValue (a ++ w)) w.length) < s ∧
        s ≤ tick (blockHigh (blockValue (a ++ w)) w.length) := by
  rw [blockSlice,blockLow_exact a w hw,div_lt_iff₀ (blockProduct_bounds _ _).1]
  refine and_congr_right fun _ => ?_
  rcases hw.eq_or_lt with h4|h4
  · rw [h4,blockHigh_four]
    simp
  cases a using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton q b =>
    rw [blockHigh_lt_four q b w h4,le_min_iff,le_div_iff₀
      (mul_pos (blockProduct_bounds _ _).1 (edge_bounds _ _).1),←mul_assoc]
    refine and_congr_right fun _ => ⟨fun h => h h4 q b rfl,?_⟩
    intro h _ q' b' e
    have hl := congrArg List.length e
    simp at hl
    obtain ⟨rfl,rfl⟩ : q = q' ∧ b = b' := by simpa using List.append_inj e hl
    exact h

theorem blockRoot_clock {R t s : ℝ} (hR : 0 < R) (p a w : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w)) :
    blockRoot R t (p ++ a) w ↔
      tick (blockLow (blockValue (a ++ w)) w.length) < s ∧
        s ≤ tick (blockHigh (blockValue (a ++ w)) w.length) :=
  (blockRoot_iff_slice hR p a w hlen hw hs).trans (blockSlice_clock a w hlen hw)


private lemma table_at (a : Suffix) : treeLaw.getD (blockIndex a) [] = blockRows a := by
  have h := blockIndex_lt a
  rw [← treeTableDomain.1] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

private lemma rows_shape (a : Suffix) :
    (blockRows a).length = 31 ∧ (blockRows a).all
      (fun r => blockCode (blockWord r.1) == r.1) = true := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide +kernel

private def rowAt (a : Suffix) (i : ℕ) := (blockRows a).getD i (1,[])

private def rowBound (a : Suffix) (w : List Bool) (i : ℕ) :=
  wordTicks (blockIndex a) (rowAt a i).1 * depthClock / wordTicks (blockIndex a) (blockCode w)

private lemma rowAt_eq {a : Suffix} {i : ℕ} (hi : i < (blockRows a).length) :
    rowAt a i = (blockRows a)[i] := by
  rw [rowAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

private lemma rowBound_exact (a : Suffix) (w : List Bool) (hw : w.length ≤ 4) (i : ℕ)
    (hi : i < (blockRows a).length) :
    tick (rowBound a w i) =
      blockProduct a (blockWord (rowAt a i).1) / blockProduct a w := by
  have hm : rowAt a i ∈ blockRows a := by rw [rowAt_eq hi]; exact List.getElem_mem hi
  have he := beq_iff_eq.mp (List.all_eq_true.mp (rows_shape a).2 _ hm)
  have hv : blockWord (rowAt a i).1 ∈ blockWords a := List.mem_map.mpr ⟨_,hm,rfl⟩
  have h := wordBound_exact a _ w ((blockWords_iff a _).mp hv) hw
  rw [he] at h
  exact h

private lemma rowBound_anti (a : Suffix) (w : List Bool) (hw : w.length ≤ 4) (i j : ℕ)
    (hij : i ≤ j) (hj : j < (blockRows a).length) :
    tick (rowBound a w j) ≤ tick (rowBound a w i) := by
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  have hi := h.trans hj
  rw [rowBound_exact _ _ hw _ hi,rowBound_exact _ _ hw _ hj,rowAt_eq hi,rowAt_eq hj,
    div_le_div_iff_of_pos_right (blockProduct_bounds _ _).1]
  have hs := List.pairwise_map.mp (blockWords_sorted a)
  rcases List.pairwise_iff_getElem.mp hs i j hi hj h with hlt | ⟨he,_⟩
  · exact hlt.le
  · exact he.le

private lemma piece_shape (a w : List Bool) (x : DepthPiece)
    (hx : x ∈ depthPiecesAt (blockValue (a ++ w)) w.length) :
    ∃ i < 31,
      x.lo = max (blockLow (blockValue (a ++ w)) w.length)
        (if i == 30 then 0 else rowBound (blockType a) w (i+1)) ∧
      x.hi = min (blockHigh (blockValue (a ++ w)) w.length) (rowBound (blockType a) w i) ∧
      x.credit = blockCredit (blockCode w) ((blockRows (blockType a)).take (i+1)) := by
  rw [depthPiecesAt] at hx
  simp only [ancestorType_exact,ancestorWord_exact,table_at,List.mem_filterMap,List.mem_range] at hx
  obtain ⟨i,hi,hx⟩ := hx
  refine ⟨i,hi,?_⟩
  have val {p : Prop} [Decidable p] {y : DepthPiece}
      (h : (if p then some y else none) = some x) : x = y := by
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
  rw [val hx]
  exact ⟨rfl,rfl,rfl⟩


/-- Genuine active rows at a split threshold. The rows retain the
geometric order including ties, and the inequality includes equality. -/
def clockRows (R t : ℝ) (u : List Bool) : BlockRows :=
  (blockRows (blockType u)).filter fun r => decide (t ≤ blockTime R (u ++ blockWord r.1))

private lemma filter_prefix {α : Type} (rows : List α) (f : α → Bool) (i : ℕ)
    (h : ∀ n (hn : n < rows.length), f rows[n] = true ↔ n ≤ i) :
    rows.filter f = rows.take (i+1) := by
  have ha : (rows.take (i+1)).filter f = rows.take (i+1) := by
    refine List.filter_eq_self.mpr ?_
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hr
    exact (h j (lt_min_iff.mp hj).2).mpr (Nat.le_of_lt_succ (lt_min_iff.mp hj).1)
  have hb : (rows.drop (i+1)).filter f = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_drop,h]
    omega
  calc
    _ = (rows.take (i+1) ++ rows.drop (i+1)).filter f := by rw [List.take_append_drop]
    _ = _ := by rw [List.filter_append,ha,hb,List.append_nil]

private lemma clockRows_eq {R t s : ℝ} (hR : 0 < R) (p a w : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w))
    (i : ℕ) (hi : i < 31) (hl : i < 30 → tick (rowBound (blockType a) w (i+1)) < s)
    (hu : s ≤ tick (rowBound (blockType a) w i)) :
    clockRows R t (p ++ a) = (blockRows (blockType a)).take (i+1) := by
  have ha : 2 ≤ a.length := by omega
  have hm := (rows_shape (blockType a)).1
  rw [clockRows,blockType_suffix p a ha]
  apply filter_prefix
  intro n hn
  have he : t ≤ blockTime R (p ++ a ++ blockWord ((blockRows (blockType a))[n]).1) ↔
      s ≤ tick (rowBound (blockType a) w n) := by
    rw [hs,blockTime_append R (p ++ a) w,blockTime_append R (p ++ a),
      blockType_suffix _ _ ha,mul_left_comm, mul_le_mul_iff_right₀ (blockTime_pos hR _),
      rowBound_exact _ _ hw _ hn,rowAt_eq hn,le_div_iff₀ (blockProduct_bounds _ _).1]
  rw [decide_eq_true_eq,he]
  refine ⟨fun hu' => ?_,fun h => hu.trans (rowBound_anti _ _ hw _ _ h (by omega))⟩
  by_contra! hh
  have ht := rowBound_anti _ _ hw (i+1) n hh hn
  exact (hl (by omega)).not_ge (hu'.trans ht)

/-- A checked numeric piece uses exactly the credit on the actual block
rows, with no regularity or generic-position assumption on the split time. -/
theorem blockPiece_clock {R t s : ℝ} (hR : 0 < R) (p a w : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w))
    (x : DepthPiece) (hx : x ∈ depthPiecesAt (blockValue (a ++ w)) w.length)
    (hl : tick x.lo < s) (hu : s ≤ tick x.hi) :
    blockRoot R t (p ++ a) w ∧
      x.credit = blockCredit (blockCode w) (clockRows R t (p ++ a)) := by
  obtain ⟨i,hi,el,eu,ec⟩ := piece_shape a w x hx
  rw [el,tick_max,max_lt_iff] at hl
  rw [eu,tick_min,le_min_iff] at hu
  have hlt : i < 30 → tick (rowBound (blockType a) w (i+1)) < s := by
    intro h
    simpa [h.ne] using hl.2
  exact ⟨(blockRoot_clock hR p a w hlen hw hs).mpr ⟨hl.1,hu.1⟩,by
    rw [ec,clockRows_eq hR p a w hlen hw hs i hi hlt hu.2]⟩


private lemma read_location {xs : List DepthPiece} {r t : ℕ} {s : ℝ}
    (h : depthOK xs r t = true) (hu : s ≤ tick r) :
    (s ≤ blockSigma ∧ (depthRead s xs).2 = 0) ∨
      ∃ x ∈ xs, tick x.lo < s ∧ s ≤ tick x.hi ∧ (depthRead s xs).2 = reward x.credit := by
  induction xs generalizing r t with
  | nil =>
    simp only [depthOK,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,sigmaTick_exact] at hu
    exact Or.inl ⟨hu,rfl⟩
  | cons x xs ih =>
    simp only [depthOK,Bool.and_eq_true,beq_iff_eq] at h
    have hr := h.1.1.1.1.1
    rw [depthRead]
    split
    next hl => exact Or.inr ⟨x,List.mem_cons_self,hl,hr.symm ▸ hu,rfl⟩
    next hl =>
      rcases ih h.2 (le_of_not_gt hl) with hs|⟨y,hy,hl',hu',e⟩
      · exact Or.inl hs
      exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,hl',hu',e⟩

/-- The point value of the checked profile is either zero in the old
region or the rational credit computed from exactly the active rows of
the unique geometric block. No entropy interpretation of blockCredit is
assumed or asserted here. -/
theorem blockRead_clock {R t s : ℝ} (hR : 0 < R) (p g : List Bool)
    (hg : g.length = 6) (hs : t = s * blockTime R (p ++ g)) (hu : s ≤ 1) :
    let value := (depthRead s (depthPieces (blockValue g))).2
    (s ≤ blockSigma ∧ value = 0) ∨
    ∃ a w, a ++ w = g ∧ blockRoot R t (p ++ a) w ∧
      value = reward (blockCredit (blockCode w) (clockRows R t (p ++ a))) := by
  intro value
  have h64 := blockValue_lt g
  rw [hg] at h64
  have h := depthChecked _ h64
  unfold suffixOK at h
  have ht : s ≤ tick depthClock := by rwa [show tick depthClock = 1 from div_self clock_pos.ne']
  rcases read_location h ht with ho|⟨x,hx,hl,hu',e⟩
  · exact Or.inl ho
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
  have hj' : j ≤ 4 := by simp at hj; omega
  let a := g.take (6-j)
  let w := g.drop (6-j)
  have eg : a ++ w = g := List.take_append_drop _ _
  have ew : w.length = j := by simp only [w,List.length_drop,hg]; omega
  have hw : w.length ≤ 4 := ew.trans_le hj'
  have hlen : a.length + w.length = 6 := by rw [←List.length_append,eg,hg]
  have hs' : t = s * blockTime R (p ++ a ++ w) := by rw [List.append_assoc,eg,hs]
  have hx' : x ∈ depthPiecesAt (blockValue (a ++ w)) w.length := by rw [eg,ew]; exact hx
  obtain ⟨hr,hc⟩ := blockPiece_clock hR p a w hlen hw hs' x hx' hl hu'
  exact Or.inr ⟨a,w,eg,hr,e.trans (congrArg reward hc)⟩

/-- Evaluation at any recent target, from its actual block root. -/
theorem blockRead_recent {R t : ℝ} (hR : 0 < R) (p g u w : List Bool)
    (hg : g.length = 6) (hv : u ++ w = p ++ g) (hr : blockRoot R t u w) :
    (depthRead (t / blockTime R (p ++ g)) (depthPieces (blockValue g))).2 =
      reward (blockCredit (blockCode w) (clockRows R t u)) := by
  have hp := blockTime_pos hR (p ++ g)
  obtain ⟨hl,hu⟩ := blockRoot_recent hR hr
  rw [hv] at hl hu
  rcases blockRead_clock hR p g hg (div_mul_cancel₀ t hp.ne').symm
    ((div_le_one hp).mpr hu) with ho|⟨a,w',eg,h',e⟩
  · exact ((lt_div_iff₀ hp).mpr hl).not_ge ho.1 |>.elim
  have hjoin : p ++ a ++ w' = u ++ w := by rw [List.append_assoc,eg,hv]
  obtain ⟨eu,ew⟩ := blockRoot_unique hR h' hr hjoin
  rw [e,eu,ew]

theorem blockRead_old {R t : ℝ} (hR : 0 < R) (p g : List Bool) (hg : g.length = 6)
    (ho : t ≤ blockSigma * blockTime R (p ++ g)) :
    (depthRead (t / blockTime R (p ++ g)) (depthPieces (blockValue g))).2 = 0 := by
  have hp := blockTime_pos hR (p ++ g)
  have hu := ((div_le_iff₀ hp).mpr ho).trans blockSigma_exact.2.2.2.le
  rcases blockRead_clock hR p g hg (div_mul_cancel₀ t hp.ne').symm hu with h|⟨a,w,eg,h',_⟩
  · exact h.2
  have hr := (blockRoot_recent hR h').1
  rw [List.append_assoc,eg] at hr
  exact (hr.not_ge ho).elim


private lemma read_at_top {xs : List DepthPiece} {r t : ℕ} (h : depthOK xs r t = true) :
    (depthRead (tick r) xs).1 = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [depthOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hr,hl⟩,_⟩,_⟩,_⟩,_⟩ := h
    have hx : tick x.lo < tick x.hi := (div_lt_div_iff_of_pos_right clock_pos).mpr
      (by exact_mod_cast hl)
    rw [← hr]
    simp only [depthRead,hx,ite_true,sub_self,zero_mul]

/-- On a half-open cell with no interior breakpoint the antiderivative
uses the right endpoint, even if the left endpoint belongs to another cell. -/
private lemma depthRead_cell {xs : List DepthPiece} {r t : ℕ} {u v : ℝ}
    (hOK : depthOK xs r t = true) (hu : u < v)
    (h : ∀ x ∈ xs, ¬ (u < tick x.lo ∧ tick x.lo < v)) :
    (depthRead u xs).1 - (depthRead v xs).1 = (v-u) * (depthRead v xs).2 := by
  induction xs generalizing r t with
  | nil => simp [depthRead]
  | cons x xs ih =>
    simp only [depthOK,Bool.and_eq_true] at hOK
    by_cases hv : tick x.lo < v
    · have ha : tick x.lo ≤ u := le_of_not_gt fun e => h _ List.mem_cons_self ⟨e,hv⟩
      rcases ha.eq_or_lt with ha|ha
      · subst u
        simp only [depthRead,hv,ite_true,lt_self_iff_false,ite_false,read_at_top hOK.2]
        ring
      · simp only [depthRead,hv,ha,ite_true]
        ring
    · have ha : ¬tick x.lo < u := fun e => hv (e.trans hu)
      simp only [depthRead,hv,ha,ite_false,add_sub_add_left_eq_sub]
      exact ih hOK.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))


/-- The only extra breakpoint needed for freezing is B. -/
def frozenGrid (g : ℕ) (s B : ℝ) :=
  B :: (depthPieces g).map fun x => tick x.lo * s

theorem frozenArea_cell {g : ℕ} {s B l r : ℝ} (hg : g < 64) (hs : 0 < s)
    (hl : l < r) (h : ∀ z ∈ frozenGrid g s B, ¬ (l < z ∧ z < r)) :
    frozenArea g s B l - frozenArea g s B r =
      (r-l) * (depthRead (max B r / s) (depthPieces g)).2 := by
  by_cases hB : B < r
  · have hb : B ≤ l := le_of_not_gt fun e => h B List.mem_cons_self ⟨e,hB⟩
    have ha : l/s < r/s := (div_lt_div_iff_of_pos_right hs).mpr hl
    have hgap : ∀ x ∈ depthPieces g, ¬ (l/s < tick x.lo ∧ tick x.lo < r/s) := by
      rintro x hx ⟨h1,h2⟩
      exact h (tick x.lo*s) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
        ⟨(div_lt_iff₀ hs).mp h1,(lt_div_iff₀ hs).mp h2⟩
    have hh := depthRead_cell (depthChecked _ hg) ha hgap
    simp only [frozenArea,max_eq_right hb,max_eq_right hB.le,sub_self,zero_mul,add_zero]
    rw [← mul_sub,hh,← mul_assoc,← sub_div,mul_div_cancel₀ _ hs.ne']
  · have hb := le_of_not_gt hB
    simp only [frozenArea,max_eq_left hb,max_eq_left (hl.le.trans hb)]
    ring

private lemma merge_cells (grid : List ℝ) (A : ℝ → ℝ) (M : ℝ) {l r : ℝ}
    (hl : l < r)
    (h : ∀ u v, l ≤ u → u < v → v ≤ r → (∀ z ∈ grid, ¬ (u < z ∧ z < v)) →
      A u - A v ≤ (v-u)*M) : A l - A r ≤ (r-l)*M := by
  induction grid generalizing l r with
  | nil => exact h l r le_rfl hl le_rfl (by simp)
  | cons z zs ih =>
    have part (u v : ℝ) (hu : l ≤ u) (huv : u < v) (hv : v ≤ r)
        (hz : ¬ (u < z ∧ z < v)) : A u - A v ≤ (v-u)*M := by
      refine ih huv ?_
      intro a b ha hab hb gap
      refine h a b (hu.trans ha) hab (hb.trans hv) ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact fun ⟨h1,h2⟩ => hz ⟨ha.trans_lt h1,h2.trans_le hb⟩
      · exact gap _ hx
    by_cases hz : l < z ∧ z < r
    · have h1 := part l z le_rfl hz.1 hz.2.le (by simp)
      have h2 := part z r hz.1.le hz.2 le_rfl (by simp)
      linarith
    · exact part l r le_rfl hl le_rfl hz

/-- A common stage may have different target times and different suffixes.
A pointwise bound on the sum of simultaneous credits suffices for the same
bound on their stage averages. The proof refines all grids at once. -/
theorem frozenArea_sum {ι : Type} (S : Finset ι) (g : ι → ℕ) (s : ι → ℝ)
    {l r B M : ℝ} (hl : l < r) (hg : ∀ i ∈ S, g i < 64) (hs : ∀ i ∈ S, 0 < s i)
    (h : ∀ z, l < z → z ≤ r →
      ∑ i ∈ S, (depthRead (max B z / s i) (depthPieces (g i))).2 ≤ M) :
    ∑ i ∈ S, (frozenArea (g i) (s i) B l - frozenArea (g i) (s i) B r) ≤ (r-l)*M := by
  let grid := S.toList.flatMap (fun i => frozenGrid (g i) (s i) B)
  rw [Finset.sum_sub_distrib]
  apply merge_cells grid (fun z => ∑ i ∈ S, frozenArea (g i) (s i) B z) M hl
  intro u v hu huv hv gap
  have h' := mul_le_mul_of_nonneg_left (h v (hu.trans_lt huv) hv) (sub_nonneg.mpr huv.le)
  rw [Finset.mul_sum] at h'
  rw [← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h'
  intro i hi
  exact frozenArea_cell (hg i hi) (hs i hi) huv
    (fun z hz => gap z (List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr hi,hz⟩))


open scoped Classical

/-- Pointwise reward in the ambient tree, defined without the depth grid.
Outside every recent block the reward is zero. The decomposition inside a
block is unique by blockRoot_unique. -/
def geometricCredit (R t : ℝ) (v : List Bool) : ℝ :=
  if h : ∃ x : List Bool × List Bool, x.1 ++ x.2 = v ∧ blockRoot R t x.1 x.2 then
    reward (blockCredit (blockCode h.choose.2) (clockRows R t h.choose.1))
  else 0

theorem geometricCredit_recent {R t : ℝ} (hR : 0 < R) (u w : List Bool)
    (h : blockRoot R t u w) :
    geometricCredit R t (u ++ w) = reward (blockCredit (blockCode w) (clockRows R t u)) := by
  unfold geometricCredit
  split
  next he =>
    obtain ⟨eu,ew⟩ := blockRoot_unique hR he.choose_spec.2 h he.choose_spec.1
    rw [eu,ew]
  next he => exact (he ⟨(u,w),rfl,h⟩).elim

theorem geometricCredit_old {R t : ℝ} (hR : 0 < R) (v : List Bool)
    (ho : t ≤ blockSigma * blockTime R v) : geometricCredit R t v = 0 := by
  unfold geometricCredit
  split
  next he =>
    obtain ⟨⟨u,w⟩,rfl,h⟩ := he
    exact ((blockRoot_recent hR h).1.not_ge ho).elim
  next => rfl

/-- Exact agreement between the integer certificate and the geometric
algorithm on every active target, before and after freezing. -/
theorem geometricCredit_clock {R t : ℝ} (hR : 0 < R) (p g : List Bool) (hg : g.length = 6)
    (ht : t ≤ blockTime R (p ++ g)) :
    (depthRead (t / blockTime R (p ++ g)) (depthPieces (blockValue g))).2 =
      geometricCredit R t (p ++ g) := by
  by_cases ho : t ≤ blockSigma * blockTime R (p ++ g)
  · rw [geometricCredit_old hR _ ho,blockRead_old hR p g hg ho]
  obtain ⟨u,w,e,h⟩ := blockRoot_exists hR _ (lt_of_not_ge ho) ht
  rw [blockRead_recent hR p g u w hg e h,← e,geometricCredit_recent hR u w h]

/-- Application to a collection of coordinates in a common stage. Only
the sum of the geometric rewards has to be bounded at any one time. -/
theorem blockStage_clock {ι : Type} (S : Finset ι) (p g : ι → List Bool)
    {R l r B M : ℝ} (hR : 0 < R) (hl : l < r) (hg : ∀ i ∈ S, (g i).length = 6)
    (ht : ∀ i ∈ S, max B r ≤ blockTime R (p i ++ g i))
    (h : ∀ z, l < z → z ≤ r → ∑ i ∈ S, geometricCredit R (max B z) (p i ++ g i) ≤ M) :
    ∑ i ∈ S, (frozenArea (blockValue (g i)) (blockTime R (p i ++ g i)) B l -
      frozenArea (blockValue (g i)) (blockTime R (p i ++ g i)) B r) ≤ (r-l)*M := by
  apply frozenArea_sum S (fun i => blockValue (g i)) (fun i => blockTime R (p i ++ g i)) hl
  · intro i hi
    have hv := blockValue_lt (g i)
    rw [hg i hi] at hv
    exact hv
  · exact fun i _ => blockTime_pos hR _
  · intro z hz hr
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h z hz hr)
    intro i hi
    exact geometricCredit_clock hR _ _ (hg i hi) ((max_le_max_left _ hr).trans (ht i hi))

theorem clockRows_target {R t : ℝ} (hR : 0 < R) (u w : List Bool)
    (h : blockRoot R t u w) : ∃ row, (blockCode w,row) ∈ clockRows R t u := by
  obtain ⟨row,pre,later,_,e,_⟩ := blockRoot_transition hR h (fun _ => false)
  have he := (blockCode_valid w (blockRoot_short hR h)).2.2
  refine ⟨row,List.mem_filter.mpr ⟨by rw [e]; simp,?_⟩⟩
  simpa only [decide_eq_true_eq,he] using h.2.1

end
end Rigidity
