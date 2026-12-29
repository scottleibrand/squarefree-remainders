import Rigidity.TreeGrowth

/-! Six-letter locality in branching.tex §§3–4. Words are written in
forward order. R is the time of the empty word in the ambient tree, not
the time of the target root. It may exceed one. -/
namespace Rigidity
noncomputable section

def blockTypeFrom (a : Suffix) : List Bool → Suffix
  | [] => a
  | b :: w => blockTypeFrom (a.2,b) w

def blockType := blockTypeFrom (false,false)

def blockProduct (a : Suffix) : List Bool → ℝ
  | [] => 1
  | b :: w => edge a b * blockProduct (a.2,b) w

def blockTime (R : ℝ) (v : List Bool) := R * blockProduct (false,false) v

def blockMax : ℝ := 174419120 / 1000000000
def blockSigma : ℝ := blockMax ^ 5

private lemma blockMax_bounds : 0 < blockMax ∧ blockMax < 1 := by
  norm_num [blockMax]

private lemma edge_le_max (a : Suffix) (b : Bool) : edge a b ≤ blockMax := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;> norm_num [edge, blockMax]

theorem blockSigma_exact :
    (∃ a b, edge a b = blockMax) ∧ (∀ a b, edge a b ≤ blockMax) ∧
    0 < blockSigma ∧ blockSigma < 1 := by
  refine ⟨⟨(false,true),false,by norm_num [edge, blockMax]⟩, edge_le_max, ?_, ?_⟩
  · exact pow_pos blockMax_bounds.1 _
  · exact pow_lt_one₀ blockMax_bounds.1.le blockMax_bounds.2 (by decide : 5 ≠ 0)

private lemma type_append (a : Suffix) (v w : List Bool) :
    blockTypeFrom a (v ++ w) = blockTypeFrom (blockTypeFrom a v) w := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih => exact ih (a.2,b)

theorem blockType_suffix (p a : List Bool) (ha : 2 ≤ a.length) :
    blockType (p ++ a) = blockType a := by
  unfold blockType
  rw [type_append]
  match a with
  | [] | [_] => simp at ha
  | _ :: _ :: _ => rfl

private lemma product_append (a : Suffix) (v w : List Bool) :
    blockProduct a (v ++ w) = blockProduct a v * blockProduct (blockTypeFrom a v) w := by
  induction v generalizing a with
  | nil => simp [blockProduct,blockTypeFrom]
  | cons b v ih => simp only [List.cons_append,blockProduct,blockTypeFrom,ih,mul_assoc]

theorem blockTime_append (R : ℝ) (u w : List Bool) :
    blockTime R (u ++ w) = blockTime R u * blockProduct (blockType u) w := by
  rw [blockTime, blockTime, product_append, mul_assoc]
  rfl

private lemma blockTime_step (R : ℝ) (u : List Bool) (b : Bool) :
    blockTime R (u ++ [b]) = blockTime R u * edge (blockType u) b := by
  simp [blockTime_append,blockProduct]

theorem blockProduct_bounds (a : Suffix) (w : List Bool) :
    0 < blockProduct a w ∧ blockProduct a w ≤ blockMax ^ w.length := by
  induction w generalizing a with
  | nil => simp [blockProduct]
  | cons b w ih =>
    rw [blockProduct,List.length_cons,pow_succ']
    have h := ih (a.2,b)
    exact ⟨mul_pos (edge_bounds a b).1 h.1,
      mul_le_mul (edge_le_max a b) h.2 h.1.le blockMax_bounds.1.le⟩

theorem blockTime_pos {R : ℝ} (hR : 0 < R) (v : List Bool) : 0 < blockTime R v :=
  mul_pos hR (blockProduct_bounds _ _).1

private lemma blockTime_mono {R : ℝ} (hR : 0 < R) (u w : List Bool) :
    blockTime R (u ++ w) ≤ blockTime R u := by
  rw [blockTime_append]
  exact mul_le_of_le_one_right (blockTime_pos hR u).le
    ((blockProduct_bounds _ _).2.trans (pow_le_one₀ blockMax_bounds.1.le blockMax_bounds.2.le))

/-- The target uw is split at t, u is recent, and its parent, if any, is old.
Monotonicity then makes every vertex between u and uw recent as well. -/
def blockRoot (R t : ℝ) (u w : List Bool) : Prop :=
  blockSigma * blockTime R u < t ∧ t ≤ blockTime R (u ++ w) ∧
    ∀ q b, u = q ++ [b] → t ≤ blockSigma * blockTime R q

private lemma block_short {a : Suffix} {w : List Bool}
    (h : blockSigma < blockProduct a w) : w.length ≤ 4 := by
  by_contra! hw
  exact h.not_ge ((blockProduct_bounds a w).2.trans
    (pow_le_pow_of_le_one blockMax_bounds.1.le blockMax_bounds.2.le hw))

theorem blockRoot_short {R t : ℝ} {u w : List Bool} (hR : 0 < R) (h : blockRoot R t u w) :
    w.length ≤ 4 := by
  have ht := h.1.trans_le h.2.1
  rw [blockTime_append,mul_comm blockSigma,mul_lt_mul_iff_right₀ (blockTime_pos hR u)] at ht
  exact block_short ht

private lemma snoc_inj {u v : List Bool} {b c : Bool} (h : u ++ [b] = v ++ [c]) :
    u = v ∧ b = c := by
  have hl := congrArg List.length h
  simp at hl
  simpa using List.append_inj h hl

theorem blockRoot_exists {R t : ℝ} (hR : 0 < R) (v : List Bool)
    (hr : blockSigma * blockTime R v < t) (ht : t ≤ blockTime R v) :
    ∃ u w, u ++ w = v ∧ blockRoot R t u w := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, hr, ht, by simp⟩
  | append_singleton v b ih =>
    by_cases hp : blockSigma * blockTime R v < t
    · obtain ⟨u,w, rfl, h⟩ := ih hp (ht.trans (blockTime_mono hR _ _))
      refine ⟨u,w ++ [b],(List.append_assoc ..).symm, h.1, ?_, h.2.2⟩
      rwa [← List.append_assoc]
    · refine ⟨v ++ [b],[],by simp,hr,by simpa,?_⟩
      intro q c e
      obtain ⟨rfl,rfl⟩ := snoc_inj e
      exact le_of_not_gt hp


private lemma root_prefix {R t : ℝ} {u w u' w' : List Bool} (hR : 0 < R)
    (h : blockRoot R t u w) (h' : blockRoot R t u' w') (z : List Bool) (e : u' = u ++ z) :
    u' = u := by
  cases z using List.reverseRecOn with
  | nil => simpa using e
  | append_singleton z b =>
    rw [← List.append_assoc] at e
    exact False.elim (h.1.not_ge ((h'.2.2 _ _ e).trans
      (mul_le_mul_of_nonneg_left (blockTime_mono hR u z) blockSigma_exact.2.2.1.le)))

theorem blockRoot_unique {R t : ℝ} {u w u' w' : List Bool} (hR : 0 < R)
    (h : blockRoot R t u w) (h' : blockRoot R t u' w') (e : u ++ w = u' ++ w') :
    u = u' ∧ w = w' := by
  apply List.append_inj e
  rcases List.append_eq_append_iff.mp e with ⟨z,hz,_⟩ | ⟨z,hz,_⟩
  · rw [root_prefix hR h h' z hz]
  · rw [root_prefix hR h' h z hz]

/-- The normalized interval in check_depth5.py, intervals(g), for g = a ++ w.
The last two letters of a give the type i. For |w| = 4 the preceding
third letter is unavailable and no parent guard is needed. -/
def blockSlice (s : ℝ) (a w : List Bool) : Prop :=
  blockSigma < s * blockProduct (blockType a) w ∧ s ≤ 1 ∧
    (w.length < 4 → ∀ q b, a = q ++ [b] →
      s * blockProduct (blockType a) w * edge (blockType q) b ≤ blockSigma)

private lemma parent_guard (s : ℝ) (p q w : List Bool) (b : Bool)
    (hlen : (q ++ [b]).length + w.length = 6) (hw : w.length ≤ 4) (hs : s ≤ 1) :
    s * blockProduct (blockType (q ++ [b])) w * edge (blockType (p ++ q)) b ≤ blockSigma ↔
    (w.length < 4 → ∀ q' c, q ++ [b] = q' ++ [c] →
      s * blockProduct (blockType (q ++ [b])) w * edge (blockType q') c ≤ blockSigma) := by
  by_cases hw' : w.length < 4
  · have hq : 2 ≤ q.length := by simp at hlen; omega
    rw [blockType_suffix _ _ hq]
    exact ⟨fun h _ _ _ e => by obtain ⟨rfl,rfl⟩ := snoc_inj e; exact h,
      fun h => h hw' q b rfl⟩
  · have h4 : w.length = 4 := by omega
    refine iff_of_true ?_ (fun h => (hw' h).elim)
    have hb := blockProduct_bounds (blockType (q ++ [b])) w
    rw [h4] at hb
    calc
      _ ≤ blockProduct (blockType (q ++ [b])) w * edge (blockType (p ++ q)) b :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb.1.le hs) (edge_bounds _ _).1.le
      _ ≤ blockMax ^ 4 * blockMax :=
        mul_le_mul hb.2 (edge_le_max _ _) (edge_bounds _ _).1.le
          (pow_pos blockMax_bounds.1 _).le
      _ = blockSigma := (pow_succ blockMax 4).symm

/-- Exact equivalence at arbitrary depth, including simultaneous split times.
No upper bound on the ambient root time R is used. -/
theorem blockRoot_iff_slice {R t s : ℝ} (hR : 0 < R) (p a w : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w)) :
    blockRoot R t (p ++ a) w ↔ blockSlice s a w := by
  have ha : 2 ≤ a.length := by omega
  have ht : t ≤ blockTime R (p ++ a ++ w) ↔ s ≤ 1 := by
    rw [hs]
    exact mul_le_iff_le_one_left (blockTime_pos hR _)
  have ht' : t = s * blockProduct (blockType a) w * blockTime R (p ++ a) := by
    rw [hs, blockTime_append R (p ++ a), blockType_suffix p a ha]
    ring
  have hr : blockSigma * blockTime R (p ++ a) < t ↔
      blockSigma < s * blockProduct (blockType a) w := by
    rw [ht',mul_lt_mul_iff_left₀ (blockTime_pos hR _)]
  unfold blockRoot blockSlice
  rw [hr,ht]
  refine and_congr_right fun _ => and_congr_right fun hs' => ?_
  cases a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton q b =>
    rw [← parent_guard s p q w b hlen hw hs',← List.append_assoc]
    rw [← List.append_assoc,blockTime_step] at ht'
    have he : t ≤ blockSigma * blockTime R (p ++ q) ↔
        s * blockProduct (blockType (q ++ [b])) w * edge (blockType (p ++ q)) b ≤ blockSigma := by
      rw [ht',mul_comm (blockTime R (p ++ q)),← mul_assoc, mul_le_mul_iff_left₀ (blockTime_pos hR _)]
    rw [← he]
    exact ⟨fun h => h _ _ rfl, fun h _ _ e => by obtain ⟨rfl,rfl⟩ := snoc_inj e; exact h⟩


/-- The half-open slices partition (σ,1], including all breakpoints on the
closed side. The witness is a split g = a ++ w, with j = w.length. -/
theorem blockSlice_unique {s : ℝ} (g : List Bool) (hg : g.length = 6)
    (hσ : blockSigma < s) (hs : s ≤ 1) :
    ∃! x : List Bool × List Bool, x.1 ++ x.2 = g ∧ x.2.length ≤ 4 ∧ blockSlice s x.1 x.2 := by
  have ht := blockTime_pos (R := 1) one_pos g
  have eq (a w : List Bool) (e : a ++ w = g) (hw : w.length ≤ 4) :
      blockRoot 1 (s * blockTime 1 g) a w ↔ blockSlice s a w := by
    have hlen : a.length + w.length = 6 := by rw [← List.length_append, e, hg]
    simpa only [List.nil_append] using blockRoot_iff_slice (R := 1) (s := s)
      (t := s * blockTime 1 g) one_pos [] a w hlen hw (by simp [e])
  obtain ⟨a,w,e,h⟩ := blockRoot_exists one_pos g (mul_lt_mul_of_pos_right hσ ht)
    (mul_le_of_le_one_left ht.le hs)
  have hw := blockRoot_short one_pos h
  refine ⟨(a,w),⟨e,hw,(eq a w e hw).mp h⟩, ?_⟩
  rintro ⟨a',w'⟩ ⟨e',hw',h'⟩
  have key := blockRoot_unique one_pos ((eq a' w' e' hw').mpr h') h (e'.trans e.symm)
  exact Prod.ext key.1 key.2

/-- Exact local membership test for any possible descendant z, not just
the 31 words in the table. Split descendants are automatically recent. -/
theorem blockActive_iff {R t s : ℝ} (hR : 0 < R) (p a w z : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w)) (h : blockSlice s a w) :
    blockRoot R t (p ++ a) z ↔ z.length ≤ 4 ∧
      s * blockProduct (blockType a) w ≤ blockProduct (blockType a) z := by
  have ha : 2 ≤ a.length := by omega
  have hr := (blockRoot_iff_slice hR p a w hlen hw hs).mpr h
  have ht : t ≤ blockTime R (p ++ a ++ z) ↔
      s * blockProduct (blockType a) w ≤ blockProduct (blockType a) z := by
    rw [hs,blockTime_append R (p ++ a),blockTime_append R (p ++ a) z,
      blockType_suffix _ _ ha,mul_left_comm, mul_le_mul_iff_right₀ (blockTime_pos hR _)]
  exact ⟨fun hz => ⟨blockRoot_short hR hz,ht.mp hz.2.1⟩,
    fun hz => ⟨hr.1,ht.mpr hz.2,hr.2.2⟩⟩

theorem blockRoot_recent {R t : ℝ} {u w : List Bool} (hR : 0 < R) (h : blockRoot R t u w) :
    blockSigma * blockTime R (u ++ w) < t ∧ t ≤ blockTime R (u ++ w) :=
  ⟨(mul_le_mul_of_nonneg_left (blockTime_mono hR u w) blockSigma_exact.2.2.1.le).trans_lt h.1,
    h.2.1⟩

private lemma lex_append (u v p : List Bool) (h : u.length = v.length) :
    u ++ p < v ++ p ↔ u < v := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [hv]
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,List.cons_lt_cons_iff,ih v h]

def blockBefore (time : List Bool → ℝ) (v w : List Bool) : Prop :=
  time w < time v ∨ time w = time v ∧
    (v.length < w.length ∨ v.length = w.length ∧ v.reverse < w.reverse)

/-- Appending the same reversed prefix to two equal-length reversed
labels preserves their lexicographic comparison, even at a time tie. -/
theorem blockOrder_iff {R : ℝ} (hR : 0 < R) (u v w : List Bool) :
    blockBefore (blockTime R) (u ++ v) (u ++ w) ↔
      blockBefore (blockProduct (blockType u)) v w := by
  have hp := blockTime_pos hR u
  unfold blockBefore
  simp only [blockTime_append,mul_lt_mul_iff_right₀ hp,mul_right_inj' hp.ne',
    List.length_append, Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff,List.reverse_append]
  exact or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl
    (and_congr_right fun h => lex_append _ _ _ (by simpa using h)))


/-- Local calculation before or after freezing. Every arbitrary target p ++ g
with the same suffix g uses the same slice at the same normalized time s.
At t = B (and below), the vertex with threshold exactly B remains split. -/
theorem blockFrozen_locality {R B t : ℝ} (hR : 0 < R) (p g : List Bool)
    (hg : g.length = 6) (ht : t ≤ blockTime R (p ++ g)) (hB : B ≤ blockTime R (p ++ g))
    (hr : blockSigma * blockTime R (p ++ g) < max t B) :
    let s := max t B / blockTime R (p ++ g)
    ∃ a w, a ++ w = g ∧ w.length ≤ 4 ∧ blockSlice s a w ∧
      blockRoot R (max t B) (p ++ a) w ∧
      (∀ z, blockRoot R (max t B) (p ++ a) z ↔ z.length ≤ 4 ∧
        s * blockProduct (blockType a) w ≤ blockProduct (blockType a) z) ∧
      ∀ v z, blockBefore (blockTime R) (p ++ a ++ v) (p ++ a ++ z) ↔
        blockBefore (blockProduct (blockType a)) v z := by
  intro s
  have hp := blockTime_pos hR (p ++ g)
  have hσ : blockSigma < s := (lt_div_iff₀ hp).mpr hr
  have hs : s ≤ 1 := (div_le_one hp).mpr (max_le ht hB)
  obtain ⟨⟨a,w⟩,⟨e,hw,h⟩,_⟩ := blockSlice_unique g hg hσ hs
  change a ++ w = g at e
  change w.length ≤ 4 at hw
  have hlen : a.length + w.length = 6 := by rw [← List.length_append, e, hg]
  have he : max t B = s * blockTime R (p ++ a ++ w) := by
    rw [List.append_assoc,e]
    exact (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨a,w,e,hw,h,(blockRoot_iff_slice hR p a w hlen hw he).mpr h,
    fun z => blockActive_iff hR p a w z hlen hw he h,?_⟩
  intro v z
  rw [blockOrder_iff hR,blockType_suffix p a (by omega)]

/-- A six-letter seed specifying the 01 target of CutTree.rootCut. -/
def blockSeed : List Bool := [false,false,false,false,false,true]

def blockScale : ℝ := (1/2) / blockProduct (false,false) blockSeed

theorem blockSeed_time :
    0 < blockScale ∧ blockSeed.length = 6 ∧ blockType blockSeed = (false,true) ∧
    ∀ v, blockTime blockScale (blockSeed ++ v) = (1/2) * blockProduct (false,true) v := by
  have hp := (blockProduct_bounds (false,false) blockSeed).1
  refine ⟨div_pos (by norm_num) hp,rfl,rfl,?_⟩
  intro v
  rw [blockTime_append,blockTime,blockScale,div_mul_cancel₀ _ hp.ne']
  rfl


/-- Binary word coding 1w, in the same orientation as treeLaw. -/
def blockCodeFrom (n : ℕ) : List Bool → ℕ
  | [] => n
  | b :: bs => blockCodeFrom (2*n + b.toNat) bs

def blockCode := blockCodeFrom 1

def blockWord (n : ℕ) : List Bool :=
  (List.range n.log2).reverse.map (fun i => n.testBit i)

def blockIndex (a : Suffix) : ℕ := 2*a.1.toNat + a.2.toNat

theorem blockIndex_lt (a : Suffix) : blockIndex a < 4 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide

def blockRows (a : Suffix) :=
  treeLaw[blockIndex a]'(treeTableDomain.1.symm ▸ blockIndex_lt a)

def blockWords (a : Suffix) := (blockRows a).map (fun r => blockWord r.1)

theorem blockCode_valid (w : List Bool) (hw : w.length ≤ 4) :
    0 < blockCode w ∧ blockCode w ≤ 31 ∧ blockWord (blockCode w) = w := by
  cases w with
  | nil => decide +kernel
  | cons a w =>
    cases w with
    | nil => cases a <;> decide +kernel
    | cons b w =>
      cases w with
      | nil => cases a <;> cases b <;> decide +kernel
      | cons c w =>
        cases w with
        | nil => cases a <;> cases b <;> cases c <;> decide +kernel
        | cons d w =>
          cases w with
          | nil => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
          | cons e w => simp only [List.length_cons] at hw; omega

theorem blockWords_iff (a : Suffix) (w : List Bool) :
    w ∈ blockWords a ↔ w.length ≤ 4 := by
  constructor
  · have h : (blockWords a).all (fun x => decide (x.length ≤ 4)) = true := by
      rcases a with ⟨i,j⟩
      cases i <;> cases j <;> decide +kernel
    intro hw
    exact of_decide_eq_true (List.all_eq_true.mp h _ hw)
  · intro hw
    obtain ⟨hl,hu,e⟩ := blockCode_valid w hw
    obtain ⟨r,p,l,hr⟩ := treeRowExists _ (blockIndex_lt a) (blockCode w - 1) (by omega)
    rw [Nat.sub_add_cancel hl] at hr
    unfold blockWords blockRows
    rw [hr]
    exact List.mem_map.mpr ⟨(blockCode w,r),by simp,e⟩

private def blockNum (a : Suffix) : List Bool → ℕ
  | [] => 1
  | b :: w => treeRatios[4*a.1.toNat + 2*a.2.toNat + b.toNat]?.getD 0 * blockNum (a.2,b) w

private lemma product_num (a : Suffix) (w : List Bool) :
    blockProduct a w = (blockNum a w : ℝ) / treeDen ^ w.length := by
  induction w generalizing a with
  | nil => simp [blockProduct,blockNum]
  | cons b w ih =>
    rw [blockProduct,edge_table,ih,blockNum,Nat.cast_mul,div_mul_div_comm,List.length_cons,pow_succ']

private def blockTickBefore (a : Suffix) (v w : List Bool) : Prop :=
  blockNum a w * treeDen ^ v.length < blockNum a v * treeDen ^ w.length ∨
  blockNum a w * treeDen ^ v.length = blockNum a v * treeDen ^ w.length ∧
  (v.length < w.length ∨ v.length = w.length ∧ v.reverse < w.reverse)

private instance tickDec (a : Suffix) (v w : List Bool) : Decidable (blockTickBefore a v w) := by
  unfold blockTickBefore
  infer_instance

private lemma tickBefore_iff (a : Suffix) (v w : List Bool) :
    blockTickBefore a v w ↔ blockBefore (blockProduct a) v w := by
  have h : 0 < (treeDen : ℝ) := by norm_num [treeDen]
  unfold blockTickBefore blockBefore
  rw [product_num,product_num,div_lt_div_iff₀ (pow_pos h _) (pow_pos h _),
    div_eq_div_iff (pow_pos h _).ne' (pow_pos h _).ne']
  norm_cast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
private lemma ticks_sorted (a : Suffix) :
    (blockWords a).IsChain (blockTickBefore a) := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> decide +kernel


private lemma blockBefore_trans (time : List Bool → ℝ) {x y z : List Bool}
    (h : blockBefore time x y) (h' : blockBefore time y z) : blockBefore time x z := by
  rcases h with h | ⟨e,h⟩
  · rcases h' with h' | ⟨e',_⟩
    · exact Or.inl (h'.trans h)
    · exact Or.inl (e'.trans_lt h)
  rcases h' with h' | ⟨e',h'⟩
  · exact Or.inl (h'.trans_eq e)
  refine Or.inr ⟨e'.trans e,?_⟩
  rcases h with h | ⟨l,h⟩ <;> rcases h' with h' | ⟨l',h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq l')
  · exact Or.inl (l.trans_lt h')
  · exact Or.inr ⟨l.trans l',lt_trans h h'⟩

/-- The actual table order is the geometric order, including exact ties.
Only adjacent comparisons are checked numerically, using integer products. -/
theorem blockWords_sorted (a : Suffix) :
    (blockWords a).Pairwise (blockBefore (blockProduct a)) := by
  let R := blockBefore (blockProduct a)
  have : Trans R R R := ⟨blockBefore_trans _⟩
  exact List.IsChain.pairwise ((ticks_sorted a).imp (fun x y => (tickBefore_iff a x y).mp))

private lemma split_rows (time : List Bool → ℝ) (t : ℝ) (rows : List (ℕ × List ℕ))
    (h : rows.Pairwise (fun x y => blockBefore time (blockWord x.1) (blockWord y.1))) :
    ∃ active inactive, rows = active ++ inactive ∧
      (∀ r ∈ active, t ≤ time (blockWord r.1)) ∧ (∀ r ∈ inactive, time (blockWord r.1) < t) := by
  induction rows with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons r l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    by_cases ht : t ≤ time (blockWord r.1)
    · obtain ⟨a,b,e,ha,hb⟩ := ih h2
      refine ⟨r :: a,b,by rw [e,List.cons_append],?_,hb⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact ha x hx
    · refine ⟨[],r :: l,rfl,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact lt_of_not_ge ht
      rcases h1 x hx with hlt | ⟨e,_⟩
      · exact hlt.trans (lt_of_not_ge ht)
      · exact e.trans_lt (lt_of_not_ge ht)

/-- The actual active rows form a prefix even when the cutoff equals a
split time. The inactive suffix can thus use treeState_padding. -/
theorem blockRows_prefix {R t : ℝ} (hR : 0 < R) (u : List Bool) :
    ∃ active inactive, blockRows (blockType u) = active ++ inactive ∧
      (∀ r ∈ active, t ≤ blockTime R (u ++ blockWord r.1)) ∧
      (∀ r ∈ inactive, blockTime R (u ++ blockWord r.1) < t) := by
  have h := List.pairwise_map.mp (blockWords_sorted (blockType u))
  obtain ⟨a,b,e,ha,hb⟩ := split_rows _ (t / blockTime R u) _ h
  refine ⟨a,b,e,?_,?_⟩
  · intro r hr
    rw [blockTime_append,mul_comm]
    exact (div_le_iff₀ (blockTime_pos hR u)).mp (ha r hr)
  · intro r hr
    rw [blockTime_append,mul_comm]
    exact (lt_div_iff₀ (blockTime_pos hR u)).mp (hb r hr)


/-- Every actual block member has a normalized transition at its own code
and type, including when the root lies above the target subtree. -/
theorem blockRoot_transition {R t : ℝ} {u w : List Bool} (hR : 0 < R)
    (h : blockRoot R t u w) (marked : ℕ → Bool) :
    ∃ (row : List ℕ) (pre later : List (ℕ × List ℕ)) (j : ℕ),
      blockRows (blockType u) = pre ++ (blockCode w,row) :: later ∧
      treeStop (blockCode w) j (treeErase (blockCode w) (treeState marked later)) ∧
      let p := (row.getD j 0 : ℝ) / treeDen
      j < row.length ∧ 0 < p ∧ p < 1 ∧ 0 < (1-p)/2 ∧ p + (1-p)/2 + (1-p)/2 = 1 := by
  obtain ⟨hl,hu,_⟩ := blockCode_valid w (blockRoot_short hR h)
  have hh := treeLaw_total _ (blockIndex_lt (blockType u)) (blockCode w - 1) (by omega) marked
  rw [Nat.sub_add_cancel hl] at hh
  exact hh

/-- The checker samples the active set at the right endpoint of each
piece (l,r]. A split exactly at l is excluded, one at r is included. -/
theorem blockActive_rightEndpoint {R t s l r : ℝ} (hR : 0 < R) (p a w z : List Bool)
    (hlen : a.length + w.length = 6) (hw : w.length ≤ 4)
    (hs : t = s * blockTime R (p ++ a ++ w)) (h : blockSlice s a w)
    (hl : l < s * blockProduct (blockType a) w) (hr : s * blockProduct (blockType a) w ≤ r)
    (hgap : ∀ x ∈ blockWords (blockType a),
      ¬ (l < blockProduct (blockType a) x ∧ blockProduct (blockType a) x < r)) :
    blockRoot R t (p ++ a) z ↔
      z ∈ blockWords (blockType a) ∧ r ≤ blockProduct (blockType a) z := by
  rw [blockActive_iff hR p a w z hlen hw hs h, ← blockWords_iff]
  exact and_congr_right fun hz =>
    ⟨fun ha => le_of_not_gt fun hlt => hgap z hz ⟨hl.trans_le ha,hlt⟩,fun h' => hr.trans h'⟩

/-- The old region includes equality. In particular when B = στ(v),
freezing at B cannot reactivate any block containing v. -/
theorem blockFrozen_old {R B t : ℝ} (hR : 0 < R) (u w : List Bool)
    (ht : t ≤ B) (hB : B ≤ blockSigma * blockTime R (u ++ w)) :
    ¬ blockRoot R (max t B) u w := by
  rw [max_eq_right ht]
  exact fun h => (blockRoot_recent hR h).1.not_ge hB

end
end Rigidity
