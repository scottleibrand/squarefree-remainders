import Rigidity.RowLinear
import Rigidity.VariationalInputs

/-! Extract the chronological splits of a cube-spanned flag.
The representative of each old part stays on the zero side. Simultaneous
branches use the earliest remaining separating stage. -/
namespace Rigidity
open Finset Module
open scoped Classical
noncomputable section

variable {k r n : ℕ} {F : EntropyFlag k r}

private def pressEqual (b : Fin k → Fin (k-1) → Bool)
    (d : ℕ) (u v : Fin k) := ∀ j : Fin (k-1), j.val < d → b u j = b v j

private structure PartialSplits (F : EntropyFlag k r) (n : ℕ) where
  bit : Fin k → Fin (k-1) → Bool
  left : Fin (k-1) → Fin k
  right : Fin (k-1) → Fin k
  start : Fin (k-1) → Fin (r+1)
  S : Finset (Fin k)
  count : S.card = n+1
  lmem : ∀ i, i.val < n → left i ∈ S
  rmem : ∀ i, i.val < n → right i ∈ S
  rep : ∀ u, ∃ v ∈ S, pressEqual bit n u v
  inj : ∀ u ∈ S, ∀ v ∈ S, pressEqual bit n u v → u = v
  conn : ∀ f : Fin k → ℕ, (∀ i, i.val < n → f (left i) = f (right i)) →
    ∀ u ∈ S, ∀ v ∈ S, f u = f v
  first : ∀ i, i.val < n → bit (left i) i = false
  second : ∀ i, i.val < n → bit (right i) i = true
  off : ∀ i, i.val < n → ∀ j, j.val < n → j ≠ i → bit (left i) j = bit (right i) j
  ordered : ∀ i j, i ≤ j → j.val < n → start i ≤ start j
  frozen : ∀ i, i.val < n → ∀ q < start i, ∀ x ∈ F.V q, x (left i) = x (right i)
  early : ∀ i, i.val < n → ∀ q, separatesRows (F.V q) → start i ≤ q
  done : ∀ i, i.val < n → ∀ q < start i, ∀ u v, pressEqual bit n u v →
    ∀ x ∈ F.V q, x u = x v
  inside : ∀ i, i.val < n → ∀ u, bit u i = true → pressEqual bit i.val u (left i)
  witness : ∀ i, i.val < n → ∃ x ∈ F.V (start i), x (left i) ≠ x (right i) ∧
    ∀ u v, pressEqual bit i.val (left i) u → pressEqual bit i.val (left i) v →
      bit u i = bit v i → x u = x v

private def pressInit (F : EntropyFlag k r) (u : Fin k) : PartialSplits F 0 where
  bit := fun _ _ => false
  left := fun _ => u
  right := fun _ => u
  start := fun _ => 0
  S := {u}
  count := card_singleton _
  rep := fun v => ⟨u,mem_singleton_self _,fun _ _ => rfl⟩
  inj := by simp
  conn := by simp
  lmem := by simp
  rmem := by simp
  first := by simp
  second := by simp
  off := by simp
  ordered := by simp
  frozen := by simp
  early := by simp
  done := by simp
  inside := by simp
  witness := by simp

private theorem pressDistinguish (F : EntropyFlag k r) (q : Fin (r+1)) {u v : Fin k}
    (h : ∃ x ∈ F.V q, x u ≠ x v) :
    ∃ b, liftBits b ∈ F.V q ∧ b u ≠ b v := by
  by_contra! h'
  obtain ⟨x,hx,hne⟩ := h
  let U : RowSpace k := {
    carrier := { y | y u = y v }
    add_mem' := by intro a b ha hb; change a u = a v at ha; change b u = b v at hb
                   simp [ha,hb]
    zero_mem' := rfl
    smul_mem' := by intro a b hb; change b u = b v at hb; simp [hb] }
  apply hne
  change x ∈ U
  refine (show F.V q ≤ U from ?_) hx
  rw [←F.generated q]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b,rfl⟩,hb⟩
  change liftBits b u = liftBits b v
  simp [liftBits,h' b hb]

private theorem pressNext (P : PartialSplits F n) (hn : n < k-1)
    (hs : separatesRows (F.V (Fin.last r))) :
    ∃ (q : Fin (r+1)) (u l : Fin k) (b : BitColumn k),
      u ∉ P.S ∧ l ∈ P.S ∧ pressEqual P.bit n u l ∧ liftBits b ∈ F.V q ∧ b l ≠ b u ∧
      (∀ i, i.val < n → P.start i ≤ q) ∧
      (∀ e, separatesRows (F.V e) → q ≤ e) ∧
      (∀ e < q, ∀ v w, pressEqual P.bit n v w → ∀ x ∈ F.V e, x v = x w) := by
  let D := fun q : Fin (r+1) => ∃ v w, pressEqual P.bit n v w ∧ ∃ x ∈ F.V q, x v ≠ x w
  have hst (q) (h : separatesRows (F.V q)) : D q := by
    obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card (s := P.S) (t := univ)
      (by rw [P.count,card_univ,Fintype.card_fin];omega)
    obtain ⟨w,hw,e⟩ := P.rep v
    exact ⟨v,w,e,h v w (by rintro rfl; exact hv.2 hw)⟩
  let choices := univ.filter D
  have hc : choices.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,hst _ hs⟩⟩
  let q := choices.min' hc
  have minq (e) (h : D e) : q ≤ e := min'_le _ _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨v,w,he,hd⟩ := (mem_filter.mp (min'_mem choices hc)).2
  obtain ⟨l,hl,vl⟩ := P.rep v
  have wl : pressEqual P.bit n w l := fun i hi => (he i hi).symm.trans (vl i hi)
  obtain ⟨b,hb,hne⟩ := pressDistinguish F q hd
  have ho (i) (hi : i.val < n) : P.start i ≤ q := by
    by_contra! hq
    obtain ⟨x,hx,ne⟩ := hd
    exact ne (P.done i hi q hq _ _ he x hx)
  have ho' : ∀ e, separatesRows (F.V e) → q ≤ e := fun e h => minq e (hst _ h)
  have eq' : ∀ e < q, ∀ v w, pressEqual P.bit n v w → ∀ x ∈ F.V e, x v = x w :=
    fun e he v w hi x hx => by
      by_contra h
      exact he.not_ge (minq e ⟨v,w,hi,x,hx,h⟩)
  have pick (u) (hu : pressEqual P.bit n u l) (ne : b l ≠ b u) : u ∉ P.S :=
    fun h => ne (congrArg b (P.inj u h _ hl hu).symm)
  by_cases e : b l = b v
  · rw [← e] at hne
    exact ⟨q,w,l,b,pick w wl hne,hl,wl,hb,hne,ho,ho',eq'⟩
  exact ⟨q,v,l,b,pick v vl e,hl,vl,hb,e,ho,ho',eq'⟩

private theorem pressAdvance (P : PartialSplits F n) (hn : n < k-1)
    (hs : separatesRows (F.V (Fin.last r))) : Nonempty (PartialSplits F (n+1)) := by
  obtain ⟨q,u,l,b,hu,hl,ul,hb,blu,ord,ear,fr⟩ := pressNext P hn hs
  let c (v : Fin k) : Bool :=
    if pressEqual P.bit n v l ∧ b l ≠ b v then true else false
  have cu : c u = true := by simp [c,ul,blu]
  have cs (v) (hv : v ∈ P.S) : c v = false := by
    unfold c
    exact ite_eq_right fun h => h.2 (congrArg b (P.inj v hv l hl h.1).symm)
  let bit (v : Fin k) (i : Fin (k-1)) := if i.val = n then c v else P.bit v i
  let left (i : Fin (k-1)) := if i.val = n then l else P.left i
  let right (i : Fin (k-1)) := if i.val = n then u else P.right i
  let start (i : Fin (k-1)) := if i.val = n then q else P.start i
  have pre {v w : Fin k} {d : ℕ} (hd : d ≤ n) :
      pressEqual bit d v w ↔ pressEqual P.bit d v w := by
    constructor <;> intro h j hj <;>
      simpa only [bit, ite_eq_right (hj.trans_le hd).ne] using h j hj
  have reduce {v w : Fin k} :
      pressEqual bit (n+1) v w ↔ pressEqual P.bit n v w ∧ c v = c w := by
    constructor
    · intro h
      exact ⟨(pre le_rfl).mp fun i hi => h i (by omega),by
        simpa only [bit,ite_eq_left] using h ⟨n,hn⟩ (Nat.lt_succ_self n)⟩
    · rintro ⟨h,e⟩ i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with h'|h'
      · simpa only [bit,ite_eq_left h'] using e
      simpa only [bit,ite_eq_right h'.ne] using h i h'
  have extend (f : Fin k → ℕ)
      (h : ∀ i, i.val < n+1 → f (left i) = f (right i)) :
      ∀ v ∈ insert u P.S, f v = f l := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · simpa only [left,right,ite_eq_left] using (h ⟨n,hn⟩ (Nat.lt_succ_self n)).symm
    apply P.conn f _ v hv _ hl
    exact fun i hi => by
      simpa only [left,right,ite_eq_right hi.ne] using h i (Nat.lt_succ_of_lt hi)
  refine ⟨⟨bit,left,right,start,insert u P.S,by rw [card_insert_of_notMem hu,P.count],
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    unfold left
    split
    · exact mem_insert_of_mem hl
    exact mem_insert_of_mem (P.lmem _ (by omega))
  · intro i hi
    unfold right
    split
    · exact mem_insert_self ..
    exact mem_insert_of_mem (P.rmem _ (by omega))
  · intro v
    by_cases e : c v = true
    · have h : pressEqual P.bit n v l := by
        by_contra h
        simp [c,h] at e
      exact ⟨u,mem_insert_self ..,reduce.mpr ⟨fun i hi =>
        (h i hi).trans (ul i hi).symm,e.trans cu.symm⟩⟩
    obtain ⟨w,hw,vw⟩ := P.rep v
    exact ⟨w,mem_insert_of_mem hw,reduce.mpr ⟨vw,by simp [cs _ hw,Bool.eq_false_iff.mpr e]⟩⟩
  · intro v hv w hw h
    obtain ⟨vw,e⟩ := reduce.mp h
    rcases mem_insert.mp hv with rfl|hv₁ <;> rcases mem_insert.mp hw with rfl|hw₁
    · rfl
    · simp [cu,cs _ hw₁] at e
    · simp [cu,cs _ hv₁] at e
    exact P.inj _ hv₁ _ hw₁ vw
  · intro f h v hv w hw
    exact (extend f h v hv).trans (extend f h w hw).symm
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simp [bit,left,e,cs _ hl]
    simp [bit,left,e.ne,P.first i e]
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simp [bit,right,e,cu]
    simp [bit,right,e.ne,P.second i e]
  · intro i hi j hj ne
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e <;>
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with f|f
    · exact (ne (Fin.ext (f.trans e.symm))).elim
    · simp [bit,left,right,e,f.ne,ul j f]
    · simp [bit,left,right,e.ne,f,cs _ (P.lmem i e),cs _ (P.rmem i e)]
    simp [bit,left,right,e.ne,f.ne,P.off i e j f ne]
  · intro i j h hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e|e
    · simp only [start,ite_eq_left e]
      split
      · exact le_rfl
      exact ord _ (by omega)
    simpa only [start,ite_eq_right e.ne,ite_eq_right (show i.val ≠ n by omega)] using P.ordered i j h e
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simp only [start,left,right,ite_eq_left e]
      exact fun t ht x hx => (fr t ht _ _ ul _ hx).symm
    simpa only [start,left,right,ite_eq_right e.ne] using P.frozen i e
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simpa only [start,ite_eq_left e] using ear
    simpa only [start,ite_eq_right e.ne] using P.early i e
  · intro i hi t ht v w vw x hx
    apply fr _ _ _ _ (reduce.mp vw).1 x hx
    unfold start at ht
    split at ht
    · exact ht
    exact ht.trans_le (ord _ (by omega))
  · intro i hi v hv
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simp only [bit,left,ite_eq_left e,e] at hv ⊢
      apply (pre le_rfl).mpr
      by_contra hh
      simp [c,hh] at hv
    simp only [bit,left,ite_eq_right e.ne] at hv ⊢
    exact (pre e.le).mpr (P.inside i e v hv)
  · intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · simp only [start,left,right,ite_eq_left e,e,bit]
      refine ⟨liftBits b,hb,?_,?_⟩
      · cases h1 : b l <;> cases h2 : b u <;> simp [liftBits,h1,h2] at blu ⊢
      intro v w hv hw h
      have vl : pressEqual P.bit n v l := fun j hj => ((pre le_rfl).mp hv j hj).symm
      have wl : pressEqual P.bit n w l := fun j hj => ((pre le_rfl).mp hw j hj).symm
      have eq : b v = b w := by
        simp [c,vl,wl] at h
        cases he : b l <;> cases h1 : b v <;> cases h2 : b w <;> simp [he,h1,h2] at h ⊢
      simp [liftBits,eq]
    obtain ⟨x,hx,ne,hw⟩ := P.witness i e
    simp only [start,left,right,ite_eq_right e.ne]
    exact ⟨x,hx,ne,fun v w hv hw' q => hw v w ((pre e.le).mp hv)
      ((pre e.le).mp hw') (by simpa only [bit,ite_eq_right e.ne] using q)⟩


/-- The first stage separating each pair. A witness for the new
coordinate is constant on both children, including simultaneous ties. -/
structure PressLayout (F : EntropyFlag k r) where
  L : SplitRows k
  start : Slot k → Fin (r+1)
  ordered : Monotone start
  frozen : ∀ i q, q < start i → ∀ x ∈ F.V q, x (L.left i) = x (L.right i)
  early : ∀ i q, separatesRows (F.V q) → start i ≤ q
  inside : ∀ i u, L.bit u i = true → ∀ j, j < i → L.bit u j = L.bit (L.left i) j
  witness : ∀ i, ∃ x ∈ F.V (start i), x (L.left i) ≠ x (L.right i) ∧
    ∀ j, splitAncestor L i j → x (L.left j) = x (L.right j)

theorem pressLayout_exists (hk : 2 ≤ k) (hs : separatesRows (F.V (Fin.last r))) :
    Nonempty (PressLayout F) := by
  have build (n : ℕ) (hn : n ≤ k-1) : Nonempty (PartialSplits F n) := by
    induction n with
    | zero => exact ⟨pressInit F ⟨0,by omega⟩⟩
    | succ n ih =>
      obtain ⟨P⟩ := ih (by omega)
      exact pressAdvance P hn hs
  obtain ⟨P⟩ := build (k-1) le_rfl
  have h : P.S = univ := eq_univ_of_card P.S (by rw [P.count,Fintype.card_fin]; omega)
  have mem (i) : i ∈ P.S := h.symm ▸ mem_univ i
  let L : SplitRows k := {
    left := P.left
    right := P.right
    bit := P.bit
    distinct := fun {u v} he => P.inj _ (mem u) _ (mem v) (fun i _ => congrFun he i)
    first := fun i => P.first i i.isLt
    second := fun i => P.second i i.isLt
    off := fun i j => P.off i i.isLt j j.isLt
    connected := fun f hf u v => P.conn f (fun i _ => hf i) _ (mem u) _ (mem v) }
  refine ⟨⟨L,P.start,fun i j h => P.ordered i j h j.isLt,
    fun i => P.frozen i i.isLt,fun i => P.early i i.isLt,fun i => P.inside i i.isLt,?_⟩⟩
  intro i
  obtain ⟨x,hx,ne,hw⟩ := P.witness i i.isLt
  refine ⟨x,hx,ne,fun j hij => hw _ _ hij.2 ?_ (L.off j i hij.1.ne)⟩
  exact fun u hu => (hij.2 u hu).trans (L.off j u (lt_trans (show u < i from hu) hij.1).ne)

end
end Rigidity
