import Rigidity.MarginalCredit
import Rigidity.BlockClock
import Rigidity.QuotientChain

/-! Simultaneous bit realization of a sampled block, branching.tex §4.
While an ancestor is unvisited its stored value is only a vacancy flag.
At a visited vertex whose parent is still outside the processed suffix,
a stored bit must be respected. The invariant below only prescribes such
bits and permits both choices at every free representative. -/
namespace Rigidity
open scoped Classical
noncomputable section

/-- An earlier row cannot be below a later row. -/
def recoveryOrder (rs : BlockRows) : Prop :=
  (∀ w ∈ rs.map Prod.fst, 0 < w) ∧
  (rs.map Prod.fst).Pairwise (fun w q => treeBelow q w = false)

private def checkRecoveryOrder (rs : BlockRows) : Bool :=
  (rs.map Prod.fst).all (fun w => decide (0 < w)) &&
  decide ((rs.map Prod.fst).Pairwise (fun w q => treeBelow q w = false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
private theorem ordersChecked : treeLaw.all checkRecoveryOrder = true := by
  decide +kernel

theorem recoveryOrder_table {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw) :
    recoveryOrder rs := by
  have hc := List.all_eq_true.mp ordersChecked _ h
  simp only [checkRecoveryOrder,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.map_append,List.pairwise_append] at hc
  exact ⟨fun w hw => hc.1 w (List.mem_append_left _ hw), hc.2.1⟩

/-- Local bit compatibility, including the spare outcome labels of the
forced and fair cases. No positive-probability condition is needed. -/
theorem trie_child_lift (s : TrieState) (w : ℕ) (ps : List ℕ) (a : Fin 3) (x : Bool)
    (h : ∀ b, nextRepresentative (trieChoice s w ps) a = some b → x = b) :
    (∀ b, s (2*w) = some b → x = b) ∧ ∃ y : Bool,
      (∀ b, s (2*w+1) = some b → y = b) ∧
      chosenDifference (trieChoice s w ps) a =
        ((if y then 1 else 0) - (if x then 1 else 0) : ℚ) := by
  cases hl : s (2*w) <;> cases hr : s (2*w+1) <;> fin_cases a <;>
    simp [trieChoice,hl,hr,nextRepresentative,chosenDifference] at h ⊢
  all_goals first | subst x; simp | cases x <;> simp


def realizesTrie (rs : BlockRows) (d : ℕ → ℚ) (f : ℕ → Bool) : Prop :=
  ∀ i (hi : i < rs.length), let v := (rs[i]'hi).1
    f v = f (2*v) ∧ d i =
      ((if f (2*v+1) then 1 else 0) - (if f (2*v) then 1 else 0) : ℚ)

def rootAgreement (rs : BlockRows) (s : TrieState) (g : ℕ → Bool) : Prop :=
  ∀ q ∈ rs.map Prod.fst, q/2 ∉ rs.map Prod.fst → ∀ b, s q = some b → g q = b

/-- Independently prescribe all exposed representatives. An exposed
position has no processed parent. For processed vertices the agreement
hypothesis protects already specified bits. Exposed terminal positions
have no restriction. -/
theorem trie_extend {rs : BlockRows} (ord : recoveryOrder rs)
    (x : (trieRun rs).sample) (g : ℕ → Bool)
    (agree : rootAgreement rs ((trieRun rs).state x) g) :
    ∃ f : ℕ → Bool, (∀ q, q/2 ∉ rs.map Prod.fst → f q = g q) ∧
      realizesTrie rs ((trieRun rs).d x) f := by
  induction rs generalizing g with
  | nil => exact ⟨g,fun _ _ => rfl,by simp [realizesTrie]⟩
  | cons row rs ih =>
    obtain ⟨w,ps⟩ := row
    obtain ⟨z,a⟩ := x
    let s := (trieRun rs).state z
    let c := trieChoice s w ps
    let b := nextRepresentative c a
    change rootAgreement ((w,ps)::rs) (markAncestors s w b) g at agree
    obtain ⟨pos,pair⟩ := ord
    simp only [List.map_cons,List.pairwise_cons] at pos pair
    have hw : 0 < w := pos w List.mem_cons_self
    have hw' : w ∉ rs.map Prod.fst := by
      intro h
      have hh := pair.1 w h
      simp [treeBelow] at hh
    have hpar : w/2 ∉ rs.map Prod.fst := by
      intro h
      have hh := pair.1 (w/2) h
      simp [treeBelow] at hh
    have hparent : ∀ u, nextRepresentative (trieChoice s w ps) a = some u → g w = u := by
      intro u hu
      apply agree w (by simp)
      · simp only [List.map_cons,List.mem_cons]
        exact fun h => h.elim (by omega) hpar
      · change b = some u at hu
        simp [markAncestors,treeBelow,hu]
    obtain ⟨leftBit,y,rightBit,hd⟩ := trie_child_lift s w ps a (g w) hparent
    let g' := fun q => if q = 2*w then g w else if q = 2*w+1 then y else g q
    have ht : rootAgreement rs s g' := by
      intro q hq hp u hs
      by_cases hl : q = 2*w
      · subst q
        simpa [g'] using leftBit u hs
      by_cases hr : q = 2*w+1
      · subst q
        simpa [g'] using rightBit u hs
      simp only [g',hl,hr,ite_false]
      apply agree q (by simp [hq])
      · simp only [List.map_cons,List.mem_cons]
        exact fun h => h.elim (by omega) hp
      · simpa [markAncestors,pair.1 q hq] using hs
    have ot : recoveryOrder rs :=
      ⟨fun q hq => pos _ (List.mem_cons_of_mem w hq),pair.2⟩
    obtain ⟨f,exposed,real⟩ := ih ot z g' ht
    refine ⟨f,?_,?_⟩
    · intro q h
      simp only [List.map_cons,List.mem_cons,not_or] at h
      rw [exposed q h.2]
      simp [g',show q ≠ 2*w by omega,show q ≠ 2*w+1 by omega]
    intro i hi
    cases i with
    | zero =>
      have f0 : f w = g w := by
        rw [exposed w hpar]
        simp [g',show w ≠ 2*w by omega,show w ≠ 2*w+1 by omega]
      have fl : f (2*w) = g w := by
        rw [exposed _ (by simpa using hw')]
        simp [g']
      have fr : f (2*w+1) = y := by
        rw [exposed _ (by rwa [show (2*w+1)/2 = w by omega])]
        simp [g']
      change f w = f (2*w) ∧ chosenDifference (trieChoice s w ps) a =
        ((if f (2*w+1) then 1 else 0) - (if f (2*w) then 1 else 0) : ℚ)
      rw [f0,fl,fr]
      exact ⟨rfl,hd⟩
    | succ i => exact real i (Nat.lt_of_succ_lt_succ hi)


/-- The finite table is prefix closed in the binary tree, including
when one stops at a tie between two non-ancestral vertices. -/
theorem trie_prefix_closed {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    {v : ℕ} (hv : v ∈ rs.map Prod.fst) (h1 : 1 < v) :
    v/2 ∈ rs.map Prod.fst := by
  have domain := List.all_eq_true.mp treeTableDomain.2 _ h
  rw [Bool.and_eq_true,beq_iff_eq] at domain
  have ord : recoveryOrder (rs ++ tail) :=
    recoveryOrder_table (tail := []) (by simpa)
  have hpart := ord.2
  rw [List.map_append,List.pairwise_append] at hpart
  have incl : ((List.range 31).map (fun i => i+1)) ⊆ (rs ++ tail).map Prod.fst := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨e,he,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp domain.2 _ hi)
    exact List.mem_map.mpr ⟨e,he,beq_iff_eq.mp eq⟩
  have hlen : ((rs ++ tail).map Prod.fst).length =
      ((List.range 31).map (fun i => i+1)).length := by
    rw [List.length_map,List.length_map,List.length_range,domain.1]
  have hv' : v ∈ (rs ++ tail).map Prod.fst :=
    by rw [List.map_append]; exact List.mem_append_left _ hv
  have hsmall : v < 32 := by
    have hn := (List.nodup_range (n:=31)).map (f := fun i => i+1) (by
      intro a b e; exact Nat.succ.inj e)
    have hs := List.subperm_of_subset hn incl
    have hp := hs.perm_of_length_le hlen.le
    obtain ⟨i,hi,e⟩ := List.mem_map.mp (hp.mem_iff.mpr hv')
    have := List.mem_range.mp hi
    change i+1=v at e
    omega
  have hp := incl (List.mem_map.mpr ⟨v/2-1,List.mem_range.mpr (by omega),
    show v/2-1+1 = v/2 by omega⟩)
  rw [List.map_append,List.mem_append] at hp
  rcases hp with done|bad
  · exact done
  · have hq := hpart.2.2 _ hv _ bad
    simp [treeBelow] at hq


/-- Propagate an unsplit position down the full infinite tree. At code
one the initial assignment is retained. Code zero is a sentinel. -/
def copyUnsplit (rs : BlockRows) (f : ℕ → Bool) (q : ℕ) : Bool :=
  if q ≤ 1 ∨ q/2 ∈ rs.map Prod.fst then f q else copyUnsplit rs f (q/2)
termination_by q
decreasing_by omega

private theorem copy_active {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (f : ℕ → Bool) {q : ℕ} (hq : q ∈ rs.map Prod.fst) :
    copyUnsplit rs f q = f q := by
  rw [copyUnsplit,ite_eq_left]
  exact or_iff_not_imp_left.mpr (fun h1 => trie_prefix_closed h hq (Nat.lt_of_not_ge h1))

private theorem copy_child {rs : BlockRows} (f : ℕ → Bool) {q : ℕ}
    (hq : q ∈ rs.map Prod.fst) (j : ℕ) (hj : j/2 = q) :
    copyUnsplit rs f j = f j := by
  rw [copyUnsplit,ite_eq_left]
  exact Or.inr (hj.symm ▸ hq)

private theorem copy_idle {rs : BlockRows} (f : ℕ → Bool) {q : ℕ}
    (hp : 0 < q) (hq : q ∉ rs.map Prod.fst) (j : ℕ) (hj : j/2 = q) :
    copyUnsplit rs f j = copyUnsplit rs f q := by
  rw [copyUnsplit,ite_eq_right (by simp [hj,hq]; omega),hj]

/-- The free root is set to zero, as in the paper. Other choices would
give the same differences. -/
private theorem trie_initial {rs : BlockRows} (ord : recoveryOrder rs)
    (x : (trieRun rs).sample) :
    ∃ f : ℕ → Bool, f 1 = (((trieRun rs).state x) 1).getD false ∧
      realizesTrie rs ((trieRun rs).d x) f := by
  let g := fun q => (((trieRun rs).state x) q).getD false
  obtain ⟨f,hg,hf⟩ := trie_extend ord x g (by
    intro q _ _ b hb
    simp [g,hb])
  exact ⟨f,hg 1 (fun h => by have := ord.1 _ h; omega),hf⟩

/-- One and the same function for every row, extended below the active
cut. All coordinates of zero-probability histories are realized too. -/
def trieBits {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) : ℕ → Bool :=
  copyUnsplit rs (trie_initial (recoveryOrder_table h) x).choose

theorem trieBits_root {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) :
    trieBits h x 1 = (((trieRun rs).state x) 1).getD false := by
  unfold trieBits
  rw [copyUnsplit,ite_eq_left (Or.inl le_rfl)]
  exact (trie_initial (recoveryOrder_table h) x).choose_spec.1

theorem trieBits_realize {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) : realizesTrie rs ((trieRun rs).d x) (trieBits h x) := by
  intro i hi
  have hv : rs[i].1 ∈ rs.map Prod.fst := List.mem_map_of_mem (List.getElem_mem hi)
  simp only [trieBits,copy_active h _ hv,copy_child _ hv (2*rs[i].1) (by omega),
    copy_child _ hv (2*rs[i].1+1) (by omega)]
  exact (trie_initial (recoveryOrder_table h) x).choose_spec.2 i hi

theorem trieBits_idle {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {q : ℕ} (hp : 0 < q) (hq : q ∉ rs.map Prod.fst)
    (j : ℕ) (hj : j/2 = q) :
    trieBits h x j = trieBits h x q := copy_idle _ hp hq j hj

theorem trieBits_left {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {q : ℕ} (hp : 0 < q) :
    trieBits h x (2*q) = trieBits h x q := by
  by_cases hq : q ∈ rs.map Prod.fst
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    exact (trieBits_realize h x i hi).1.symm
  exact trieBits_idle h x hp hq _ (by omega)


/-- If a position has not split, every deeper target position has the
same bit. The descendant path may be arbitrarily long. -/
theorem trieBits_below_idle {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {q : ℕ} (hp : 0 < q) (hq : q ∉ rs.map Prod.fst)
    (path : List Bool) :
    trieBits h x (blockCodeFrom q path) = trieBits h x q := by
  induction path generalizing q with
  | nil => rfl
  | cons b path ih =>
    let j := 2*q + b.toNat
    have hj : j / 2 = q := by have := b.toNat_le; unfold j; omega
    have high : 1 < j := by unfold j; omega
    have absent : j ∉ rs.map Prod.fst :=
      fun ha => hq (hj ▸ trie_prefix_closed h ha high)
    exact (ih (q:=j) (by omega) absent).trans (trieBits_idle h x hp hq j hj)

/-- All leftmost terminal descendants yield the same representative. -/
theorem trieBits_leftmost {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {q : ℕ} (hp : 0 < q) (depth : ℕ) :
    trieBits h x (blockCodeFrom q (List.replicate depth false)) = trieBits h x q := by
  induction depth generalizing q with
  | zero => rfl
  | succ depth ih =>
    rw [List.replicate_succ,blockCodeFrom]
    exact (ih (q:=2*q) (by omega)).trans (trieBits_left h x hp)

theorem trie_length (rs : BlockRows) : (trieRun rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    exact congrArg Nat.succ ih

/-- A table prefix has the exact same certificate lower bound as its
terminal realization. The bound applies to the measured law in trieRun. -/
theorem trieBits_credit {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    {i : ℕ} (hi : i < rs.length) :
    reward (blockCredit rs[i].1 rs) ≤ (trieRun rs).credit i := by
  have hc := cleanRows_prefix h rs.length
  rw [List.take_left] at hc
  simpa [List.getD,List.getElem?_eq_getElem hi] using blockCredit_sound hc.1 hc.2 hi

/-- The certificate controls quotient entropy for every rational
subspace before the final projection to a target subtree. -/
theorem trieBits_entropy {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (U : Submodule ℚ (ℕ → ℚ)) :
    (∑ i ∈ Finset.range rs.length,
      if lacksPivot U i then reward (blockCredit (rs.getD i (0,[])).1 rs) else 0) ≤
    partitionEntropy (trieRun rs).p
      (fun x y => (trieRun rs).d x - (trieRun rs).d y ∈ U) := by
  have hu := sampled_quotient_bound (trieRun rs) U
  rw [trie_length] at hu
  refine le_trans ?_ hu
  apply Finset.sum_le_sum
  intro i hi
  split
  · have hlt := Finset.mem_range.mp hi
    simpa [List.getD,List.getElem?_eq_getElem hlt] using trieBits_credit h hlt
  · exact le_rfl


/-- The 32 code words at depth five, numbered from the left by 0 to 31. -/
def trieColumn {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) : BitColumn 32 :=
  fun i => trieBits h x (32 + i.val)

/-- Leftmost depth-five descendant of the vertex with code q. -/
def leafPosition (q : ℕ) : Fin 32 :=
  ⟨q * 2^(5-q.log2) % 32, Nat.mod_lt _ (by decide)⟩

private theorem position_bound (q : ℕ) (hp : 0 < q) (hu : q < 64) :
    32 + (leafPosition q).val = q * 2^(5-q.log2) := by
  have test : ∀ i : Fin 64, 0 < i.val →
      32 + (leafPosition i.val).val = i.val * 2^(5-i.val.log2) := by decide +kernel
  exact test ⟨q,hu⟩ hp

private theorem left_repeat (d q : ℕ) :
    blockCodeFrom q (List.replicate d false) = q * 2^d := by
  induction d generalizing q with
  | zero => simp [blockCodeFrom]
  | succ d ih =>
    rw [List.replicate_succ,blockCodeFrom,ih,pow_succ]
    simp only [Bool.toNat_false,add_zero]
    ring

theorem trieColumn_representative {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {q : ℕ} (hp : 0 < q) (hu : q < 64) :
    trieColumn h x (leafPosition q) = trieBits h x q := by
  rw [trieColumn,position_bound q hp hu,← left_repeat]
  exact trieBits_leftmost h x hp _

def nodeDelta (f : Fin 32 → ℚ) (w : ℕ) : ℚ :=
  f (leafPosition (2*w+1)) - f (leafPosition (2*w))

/-- Linear readout in forward splitting order. This uses the full table
even when the sample is generated by only an active prefix. -/
def trieReadout (rows : BlockRows) : (Fin 32 → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f i := if hi : i < rows.length then nodeDelta f rows[i].1 else 0
  map_add' f g := by
    ext i
    simp only [Pi.add_apply]
    split <;> simp [nodeDelta]
    ring
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply]
    split <;> simp [nodeDelta,mul_sub]

private theorem row_range {rows : BlockRows} (h : rows ∈ treeLaw)
    {v : ℕ} (he : v ∈ rows.map Prod.fst) : 0 < v ∧ v < 32 := by
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp he
  have ht := (treeRows_clean h).1.2 e hm
  exact ⟨ht.1,ht.2.1⟩

theorem trieColumn_delta {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) {w : ℕ} (hp : 0 < w) (hu : w < 32) :
    nodeDelta (liftBits (trieColumn h x)) w =
      ((if trieBits h x (2*w+1) then 1 else 0) - (if trieBits h x (2*w) then 1 else 0) : ℚ) := by
  simp only [nodeDelta,liftBits,
    trieColumn_representative h x (q:=2*w+1) (by omega) (by omega),
    trieColumn_representative h x (q:=2*w) (by omega) (by omega)]


/-- A true bit-column reconstruction. Every visible difference agrees
with its sampled value and every inactive difference vanishes. -/
theorem trieColumn_readout {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (x : (trieRun rs).sample) :
    trieReadout (rs ++ tail) (liftBits (trieColumn h x)) = (trieRun rs).d x := by
  funext i
  change (if hi : i < (rs ++ tail).length then
    nodeDelta (liftBits (trieColumn h x)) ((rs ++ tail)[i]).1 else 0) = _
  split
  next hi =>
    obtain ⟨hp,hu⟩ := row_range h (List.mem_map_of_mem (List.getElem_mem hi))
    rw [trieColumn_delta h x hp hu]
    by_cases e : i < rs.length
    · simp only [List.getElem_append_left e]
      exact (trieBits_realize h x i e).2.symm
    have ha : ((rs ++ tail)[i]).1 ∉ rs.map Prod.fst := by
      have dis := (List.nodup_append.mp (List.map_append ▸ (treeRows_clean h).1.1 :
        (rs.map Prod.fst ++ tail.map Prod.fst).Nodup)).2.2
      rw [List.getElem_append_right (by omega)]
      intro hh
      exact dis _ hh _ (List.mem_map_of_mem (List.getElem_mem _)) rfl
    rw [trieBits_idle h x hp ha (2*((rs ++ tail)[i]).1+1) (by omega),
      trieBits_left h x hp,sub_self]
    exact ((trieRun rs).pad x i (by rw [trie_length];omega)).symm
  next hi =>
    simp only [List.length_append] at hi
    exact ((trieRun rs).pad x i (by rw [trie_length];omega)).symm

def triePiece {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw) :
    ReversePiece 32 rs.length (trieReadout (rs ++ tail)) where
  state := TrieState
  sampler := trieRun rs
  bits := trieColumn h
  pad := by
    intro x j hj
    rw [trieColumn_readout h]
    exact (trieRun rs).pad x j (by rw [trie_length]; exact hj)
  credit := (trieRun rs).credit
  valid := by
    intro i hi
    right
    refine ⟨i,by rw [trie_length];exact hi,le_rfl,?_,?_⟩
    · intro x
      exact congrFun (trieColumn_readout h x) i
    · intro j hj _
      exact ⟨j,hj,fun x => congrFun (trieColumn_readout h x) _⟩


private theorem readout_zero {rows : BlockRows} (h : rows ∈ treeLaw)
    {f : Fin 32 → ℚ} (hf : f ∈ (trieReadout rows).ker) {q : ℕ}
    (hp : 0 < q) (hu : q < 32) : nodeDelta f q = 0 := by
  have allRows := List.all_eq_true.mp treeTableDomain.2 rows h
  rw [Bool.and_eq_true] at allRows
  obtain ⟨e,he,eq⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp allRows.2 (q-1) (List.mem_range.mpr (by omega)))
  have eq' : e.1 = q := (beq_iff_eq.mp eq).trans (by omega)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  have core := congrFun (LinearMap.mem_ker.mp hf) i
  simpa [trieReadout,hi,eq'] using core

private theorem readout_constant {rows : BlockRows} (h : rows ∈ treeLaw)
    {f : Fin 32 → ℚ} (hf : f ∈ (trieReadout rows).ker) (q : ℕ)
    (hp : 0 < q) (hu : q < 64) : f (leafPosition q) = f (leafPosition 1) := by
  have left : ∀ i : Fin 32, 0 < i.val → leafPosition (2*i.val) = leafPosition i.val :=
    by decide +kernel
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : q = 1
    · rw [e]
    have small : q/2 < 32 := by omega
    have parent := ih (q/2) (by omega) (by omega) (by omega)
    have pl : leafPosition (2*(q/2)) = leafPosition (q/2) :=
      left ⟨q/2,small⟩ (by dsimp; omega)
    have pr : f (leafPosition (2*(q/2)+1)) = f (leafPosition (2*(q/2))) :=
      sub_eq_zero.mp (readout_zero h hf (by omega) small)
    have eq : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
    rcases eq with eq|eq
    · exact (congrArg (fun v => f (leafPosition v)) eq).trans ((congrArg f pl).trans parent)
    · exact (congrArg (fun v => f (leafPosition v)) eq).trans
        (pr.trans ((congrArg f pl).trans parent))

/-- The full difference map loses exactly the common additive constant. -/
theorem trieReadout_kernel {rows : BlockRows} (h : rows ∈ treeLaw) :
    (trieReadout rows).ker = diagonalLine 32 := by
  ext f
  constructor
  · intro hf
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f (leafPosition 1),?_⟩
    funext i
    have last : ∀ i : Fin 32, leafPosition (32+i.val) = i := by decide +kernel
    have hc := readout_constant h hf (32+i.val) (by omega) (by omega)
    rw [last] at hc
    simpa using hc.symm
  · intro hf
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hf
    apply LinearMap.mem_ker.mpr
    funext i
    simp [trieReadout,nodeDelta]

/-- At any active prefix the exact local credits of the sampler bound
the quotient entropy of a law on the actual 32-bit columns. -/
theorem triePiece_exact_chain {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (W : RowSpace 32) (hw : diagonalLine 32 ≤ W) :
    (∑ i ∈ Finset.range rs.length,
      if lacksPivot (W.map (trieReadout (rs ++ tail))) i then (trieRun rs).credit i else 0) ≤
      partitionEntropy (pieceLaw (triePiece h)) (fun x y => liftBits x - liftBits y ∈ W) :=
  pieceLaw_chain (triePiece h) W ((trieReadout_kernel h).le.trans hw)

/-- At any active prefix the certified weights bound the quotient
entropy of the genuine 32-bit law for every admissible subspace W. -/
theorem triePiece_chain {rs tail : BlockRows} (h : rs ++ tail ∈ treeLaw)
    (W : RowSpace 32) (hw : diagonalLine 32 ≤ W) :
    (∑ i ∈ Finset.range rs.length,
      if lacksPivot (W.map (trieReadout (rs ++ tail))) i
        then reward (blockCredit (rs.getD i (0,[])).1 rs) else 0) ≤
      partitionEntropy (pieceLaw (triePiece h)) (fun x y => liftBits x - liftBits y ∈ W) :=
  by
    refine le_trans ?_ (triePiece_exact_chain h W hw)
    apply Finset.sum_le_sum
    intro i hi
    split
    · have hlt := Finset.mem_range.mp hi
      simpa [List.getD,List.getElem?_eq_getElem hlt] using trieBits_credit h hlt
    · exact le_rfl


/-- The active list selected by a real threshold is one of the prefixes
for which simultaneous bit recovery has just been proved. -/
theorem clockRows_recoverable {R : ℝ} (hR : 0 < R) (t : ℝ) (u : List Bool) :
    ∃ tail : BlockRows, clockRows R t u ++ tail = blockRows (blockType u) := by
  obtain ⟨a,b,e,ha,hb⟩ := blockRows_prefix (t:=t) hR u
  let f := fun r : ℕ × List ℕ => decide (t ≤ blockTime R (u ++ blockWord r.1))
  have ea : a.filter f = a := List.filter_eq_self.mpr (fun r hr => decide_eq_true (ha r hr))
  have eb : b.filter f = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr he => (hb r hr).not_ge (of_decide_eq_true he))
  refine ⟨b,?_⟩
  change (blockRows (blockType u)).filter f ++ b = _
  rw [e,List.filter_append,ea,eb,List.append_nil]

private theorem clockRows_table {R : ℝ} (hR : 0 < R) (t : ℝ) (u : List Bool) :
    clockRows R t u ++ (clockRows_recoverable hR t u).choose ∈ treeLaw := by
  rw [(clockRows_recoverable hR t u).choose_spec]
  exact List.getElem_mem _

def clockBits {R : ℝ} (hR : 0 < R) (t : ℝ) (u : List Bool)
    (x : (trieRun (clockRows R t u)).sample) : ℕ → Bool :=
  trieBits (clockRows_table hR t u) x

theorem clockBits_realize {R : ℝ} (hR : 0 < R) (t : ℝ) (u : List Bool)
    (x : (trieRun (clockRows R t u)).sample) :
    realizesTrie (clockRows R t u) ((trieRun (clockRows R t u)).d x) (clockBits hR t u x) :=
  trieBits_realize (clockRows_table hR t u) x

/-- A recent target position has one and the same index for every
sample. Its geometric credit is certified on the actual local sampler. -/
theorem clockBits_target {R t : ℝ} (hR : 0 < R) (u w : List Bool)
    (h : blockRoot R t u w) :
    ∃ i < (clockRows R t u).length,
      ((clockRows R t u).getD i (0,[])).1 = blockCode w ∧
      geometricCredit R t (u ++ w) ≤ (trieRun (clockRows R t u)).credit i ∧
      ∀ x, let f := clockBits hR t u x
        f (blockCode w) = f (2*blockCode w) ∧
        (trieRun (clockRows R t u)).d x i =
          ((if f (2*blockCode w+1) then 1 else 0) - (if f (2*blockCode w) then 1 else 0) : ℚ) := by
  obtain ⟨row,hr⟩ := clockRows_target hR u w h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i,hi,by simp [List.getD,List.getElem?_eq_getElem hi,he],?_,?_⟩
  · rw [geometricCredit_recent hR u w h]
    simpa only [he] using trieBits_credit (clockRows_table hR t u) hi
  · intro x
    simpa only [he] using clockBits_realize hR t u x i hi


private theorem code_concat (q : ℕ) (v w : List Bool) :
    blockCodeFrom q (v ++ w) = blockCodeFrom (blockCodeFrom q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih => exact ih _

private theorem code_positive (q : ℕ) (hq : 0 < q) (v : List Bool) :
    0 < blockCodeFrom q v := by
  induction v generalizing q with
  | nil => exact hq
  | cons b v ih => exact ih _ (by omega)

private theorem code_word (w : List Bool) (hw : blockCode w < 32) :
    blockWord (blockCode w) = w := by
  have lower (q : ℕ) (v : List Bool) : q * 2^v.length ≤ blockCodeFrom q v := by
    induction v generalizing q with
    | nil => simp [blockCodeFrom]
    | cons b v ih =>
      rw [blockCodeFrom,List.length_cons,pow_succ]
      refine le_trans ?_ (ih _)
      rw [add_mul]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.le_add_right _ _)
  apply (blockCode_valid w _).2.2
  by_contra! he
  have hl := lower 1 w
  have hp : (2:ℕ)^5 ≤ 2^w.length := Nat.pow_le_pow_right (by decide) (by omega)
  change blockCodeFrom 1 w < 32 at hw
  omega

theorem clockBits_idle {R t : ℝ} (hR : 0 < R) (u w path : List Bool)
    (ht : blockTime R (u ++ w) < t) (x : (trieRun (clockRows R t u)).sample) :
    clockBits hR t u x (blockCode (w ++ path)) = clockBits hR t u x (blockCode w) := by
  have absent : blockCode w ∉ (clockRows R t u).map Prod.fst := by
    intro e
    obtain ⟨v,hv,hq⟩ := List.mem_map.mp e
    have small : blockCode w < 32 := hq ▸ (show v.1 < 32 from
        ((treeRows_clean (show blockRows (blockType u) ∈ treeLaw from List.getElem_mem _)).1.2 v
          (List.mem_filter.mp hv).1).2.1)
    have active := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [hq,code_word w small] at active
    exact ht.not_ge active
  unfold blockCode
  rw [code_concat]
  exact trieBits_below_idle (clockRows_table hR t u) x (code_positive 1 (by decide) w)
    absent path

private theorem time_restrict {R : ℝ} (hR : 0 < R) (u v : List Bool) :
    blockTime R (u ++ v) ≤ blockTime R u := by
  rw [blockTime_append]
  exact mul_le_of_le_one_right (blockTime_pos hR u).le
    ((blockProduct_bounds _ _).2.trans
      (pow_le_one₀ (by norm_num [blockMax]) (by norm_num [blockMax])))

private theorem root_contains {R t : ℝ} (hR : 0 < R) {u w : List Bool}
    (h : blockRoot R t u w) : blockRoot R t u [] :=
  ⟨h.1,by simpa using h.2.1.trans (time_restrict hR u w),h.2.2⟩

private theorem root_disjoint {R t : ℝ} (hR : 0 < R) {u v : List Bool}
    (hu : blockRoot R t u []) (hv : blockRoot R t v [])
    (p q : List Bool) (e : u ++ p = v ++ q) : u = v ∧ p = q := by
  have prefixAux {a b : List Bool} (ha : blockRoot R t a []) (hb : blockRoot R t b [])
      (z : List Bool) (hz : b = a ++ z) : b = a := by
    cases z using List.reverseRecOn with
    | nil => simpa using hz
    | append_singleton z i =>
      rw [← List.append_assoc] at hz
      exact (ha.1.not_ge ((hb.2.2 _ _ hz).trans
        (mul_le_mul_of_nonneg_left (time_restrict hR a z) blockSigma_exact.2.2.1.le))).elim
  apply List.append_inj e
  rcases List.append_eq_append_iff.mp e with ⟨z,hz,_⟩ | ⟨z,hz,_⟩
  · rw [prefixAux hu hv z hz]
  · rw [prefixAux hv hu z hz]

end
end Rigidity
