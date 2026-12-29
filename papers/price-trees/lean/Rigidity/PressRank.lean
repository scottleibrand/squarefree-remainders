import Rigidity.PressTree

/-! At any price cut the excess of active labels over rank is exactly
the total rank of all common linear quotients. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

def pressMask (L : SplitRows k) (V : RowSpace k) (S : Finset (Slot k)) : RowSpace k where
  carrier := {x | x ∈ V ∧ ∀ i ∈ S, x (L.left i) = x (L.right i)}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨V.add_mem hx.1 hy.1,fun i hi => by
    simp [hx.2 i hi,hy.2 i hi]⟩
  smul_mem' := fun a x hx => ⟨V.smul_mem a hx.1,fun i hi => by simp [hx.2 i hi]⟩

def pressBelow (L : SplitRows k) (n : ℕ) (u : Fin k) : Finset (Slot k) :=
  univ.filter fun i : Slot k => n ≤ i.val ∧
    ∀ j : Slot k, j.val < n → L.bit u j = L.bit (L.left i) j

def pressChild (L : SplitRows k) (i : Slot k) (d : Bool) :=
  pressBelow L (i.val+1) (if d then L.right i else L.left i)

def pressCommon (L : SplitRows k) (V : RowSpace k) (S : Finset (Slot k)) (i : Slot k) :=
  pressMask L V (S ∩ pressChild L i false) ⊔ pressMask L V (S ∩ pressChild L i true)

def pressRank (V W : RowSpace k) : ℝ := (finrank ℚ V : ℝ) - finrank ℚ W

variable (L : SplitRows k) (V : RowSpace k) (S : Finset (Slot k)) (P : PressLayout F)

theorem pressMask_subflag (F : EntropyFlag k r) :
    subflagTest F (fun q => pressMask L (F.V q) S) := by
  refine ⟨fun i j h x hx => ⟨F.growing.monotone h hx.1,hx.2⟩,fun i => ⟨?_,fun _ hx => hx.1⟩⟩
  intro x hx
  refine ⟨(F.aboveDiagonal i).le hx,?_⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact fun _ _ => rfl

theorem pressCommon_subflag (F : EntropyFlag k r) (i : Slot k) :
    subflagTest F (fun q => pressCommon L (F.V q) S i) := by
  have l := pressMask_subflag L (S ∩ pressChild L i false) F
  have h := pressMask_subflag L (S ∩ pressChild L i true) F
  exact ⟨fun _ _ a => sup_le_sup (l.1 a) (h.1 a),fun q =>
    ⟨(l.2 q).1.trans le_sup_left,sup_le (l.2 q).2 (h.2 q).2⟩⟩

theorem pressMask_union (T : Finset (Slot k)) :
    pressMask L V (S ∪ T) = pressMask L V S ⊓ pressMask L V T := by
  ext x
  simp [pressMask,and_assoc,and_left_comm]
  grind

private lemma pressRank_union (T : Finset (Slot k)) :
    pressRank V (pressMask L V (S ∪ T)) + pressRank V (pressMask L V S ⊔ pressMask L V T) =
    pressRank V (pressMask L V S) + pressRank V (pressMask L V T) := by
  have h := congrArg (Nat.cast (R := ℝ))
    (Submodule.finrank_sup_add_finrank_inf_eq (pressMask L V S) (pressMask L V T))
  rw [Nat.cast_add,Nat.cast_add] at h
  rw [pressMask_union]
  unfold pressRank
  linarith

private lemma pressRank_insert (i : Slot k) (q : Fin (r+1))
    (h : ∀ j ∈ S, splitAncestor P.L i j) :
    pressRank (F.V q) (pressMask P.L (F.V q) (insert i S)) =
    pressRank (F.V q) (pressMask P.L (F.V q) S) + if P.start i ≤ q then 1 else 0 := by
  by_cases e : P.start i ≤ q
  · rw [ite_eq_left e]
    obtain ⟨x,hx,hne,hj⟩ := P.witness i
    let A := pressMask P.L (F.V q) S
    let B := pressMask P.L (F.V q) (insert i S)
    have xa : x ∈ A := ⟨F.growing.monotone e hx,fun j h' => hj j (h _ h')⟩
    have xb : x ∉ B := fun H => hne (H.2 i (mem_insert_self ..))
    have eq : A = B ⊔ Submodule.span ℚ {x} := by
      refine le_antisymm ?_ (sup_le (fun y hy => ⟨hy.1,fun j hh =>
        hy.2 j (mem_insert_of_mem hh)⟩) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr xa)))
      intro y hy
      let t := (y (P.L.left i) - y (P.L.right i)) / (x (P.L.left i) - x (P.L.right i))
      refine Submodule.mem_sup.mpr ⟨y - t • x,?_,t • x,Submodule.mem_span_singleton.mpr
        ⟨t,rfl⟩,sub_add_cancel ..⟩
      have hy' := A.sub_mem hy (A.smul_mem t xa)
      refine ⟨hy'.1,fun j hj' => ?_⟩
      rcases mem_insert.mp hj' with rfl|hj'
      · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        have hh := div_mul_cancel₀ (y (P.L.left j) - y (P.L.right j)) (sub_ne_zero.mpr hne)
        unfold t
        linarith
      exact hy'.2 j hj'
    have hd : finrank ℚ A = finrank ℚ B + 1 := by
      rw [eq,Submodule.finrank_sup_span_singleton xb]
    change pressRank _ B = pressRank _ A + _
    simp [pressRank,hd]
    ring
  · have h' : pressMask P.L (F.V q) (insert i S) = pressMask P.L (F.V q) S := by
      ext y
      refine ⟨fun hy => ⟨hy.1,fun j hj => hy.2 j (mem_insert_of_mem hj)⟩,fun hy => ?_⟩
      refine ⟨hy.1,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact P.frozen _ q (lt_of_not_ge e) _ hy.1
      exact hy.2 j hj
    rw [h',ite_eq_right e,add_zero]

theorem pressChild_mem (i j : Slot k) (d : Bool) :
    j ∈ pressChild L i d ↔ splitAncestor L i j ∧ L.bit (L.left j) i = d := by
  simp only [pressChild,pressBelow,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨⟨h,fun u hu => ?_⟩,?_⟩
    · have e := h' u (Nat.lt_succ_of_lt hu)
      cases d <;> simpa [←L.off i u hu.ne] using e
    · have e := h' i (by omega)
      cases d <;> simpa [L.first,L.second] using e.symm
  · rintro ⟨⟨h,h'⟩,e⟩
    refine ⟨h,fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with he|he
    · obtain rfl := Fin.ext he
      cases d <;> simp [e,L.first,L.second]
    have hji : j < i := he
    cases d <;> simp [←L.off i j hji.ne,h' j hji]

theorem pressPass (hc : canonicalRows L) (i : Slot k) (u : Fin k)
    (hi : i ∉ pressBelow L i.val u) :
    pressBelow L i.val u = pressBelow L (i.val+1) u := by
  ext j
  simp only [pressBelow,mem_filter,mem_univ,true_and] at hi ⊢
  constructor
  · rintro ⟨h,h'⟩
    have ne : i.val ≠ j.val := by
      intro e
      obtain rfl := Fin.ext e
      exact hi ⟨le_rfl,h'⟩
    refine ⟨Nat.succ_le_of_lt (lt_of_le_of_ne h ne),fun z hz => ?_⟩
    rcases (Nat.lt_succ_iff.mp hz).eq_or_lt with e|e
    · have hz : z = i := Fin.ext e
      subst z
      by_contra eq
      have hu : ∀ m, m < i → L.bit u m = L.bit (L.left i) m := by
        cases he : L.bit u i
        · have h1 : L.bit (L.left j) i = true := by simpa [he] using Ne.symm eq
          exact fun m hm => (h' m hm).trans (hc i _ h1 m hm)
        exact hc _ _ he
      exact hi ⟨le_rfl,hu⟩
    exact h' _ e
  exact fun h => ⟨by omega,fun m hm => h.2 _ (by omega)⟩

theorem pressFork (i : Slot k) (u : Fin k)
    (hi : i ∈ pressBelow L i.val u) :
    pressBelow L i.val u = insert i (pressChild L i false ∪ pressChild L i true) := by
  have h := (mem_filter.mp hi).2.2
  ext j
  rw [mem_insert,mem_union,pressChild_mem,pressChild_mem]
  simp only [pressBelow,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨le,he⟩
    rcases le.eq_or_lt with e|e
    · exact Or.inl (Fin.ext e).symm
    have a : splitAncestor L i j := ⟨e,fun v hv => (h v hv).symm.trans (he v hv)⟩
    cases d : L.bit (L.left j) i <;> simp [a]
  · rintro (rfl|⟨a,_⟩|⟨a,_⟩)
    · exact ⟨le_rfl,h⟩
    · exact ⟨a.1.le,fun v hv => (h _ hv).trans (a.2 v hv)⟩
    · exact ⟨a.1.le,fun v hv => (h _ hv).trans (a.2 v hv)⟩

theorem pressRank_below (q : Fin (r+1)) (n : ℕ) (u : Fin k) :
    (∑ i ∈ pressBelow P.L n u, ((if i ∈ S ∧ P.start i ≤ q then (1:ℝ) else 0) -
       pressRank (F.V q) (pressCommon P.L (F.V q) S i))) =
    pressRank (F.V q) (pressMask P.L (F.V q) (S ∩ pressBelow P.L n u)) := by
  by_cases hn : n < k-1
  · let i : Slot k := ⟨n,hn⟩
    by_cases hi : i ∈ pressBelow P.L i.val u
    · have hl := pressRank_below q (n+1) (P.L.left i)
      have hr := pressRank_below q (n+1) (P.L.right i)
      let A := pressChild P.L i false
      let B := pressChild P.L i true
      let W := S ∩ (A ∪ B)
      have desc (j) (h : j ∈ A ∪ B) : splitAncestor P.L i j :=
        (mem_union.mp h).elim (fun h => ((pressChild_mem _ _ _ _).mp h).1)
          (fun h => ((pressChild_mem _ _ _ _).mp h).1)
      have no : i ∉ A ∪ B := fun h => lt_irrefl i (desc _ h).1
      have dis : Disjoint A B := by
        refine disjoint_left.mpr fun j ha hb => ?_
        exact Bool.false_ne_true (((pressChild_mem _ _ _ _).mp ha).2.symm.trans
          ((pressChild_mem _ _ _ _).mp hb).2)
      have add := pressRank_insert W P i q (fun _ h => desc _ (mem_inter.mp h).2)
      have joint := pressRank_union P.L (F.V q) (S ∩ A) (S ∩ B)
      rw [← inter_union_distrib_left] at joint
      rw [pressFork P.L i u hi,sum_insert no,sum_union dis]
      change (∑ j ∈ A, _) = pressRank _ (pressMask _ _ (S ∩ A)) at hl
      change (∑ j ∈ B, _) = pressRank _ (pressMask _ _ (S ∩ B)) at hr
      rw [hl,hr,←joint]
      change ((if i ∈ S ∧ P.start i ≤ q then (1:ℝ) else 0) -
        pressRank (F.V q) (pressCommon P.L (F.V q) S i)) +
        (pressRank (F.V q) (pressMask P.L (F.V q) W) +
          pressRank (F.V q) (pressCommon P.L (F.V q) S i)) = _
      by_cases m : i ∈ S
      · have e : S ∩ insert i (A ∪ B) = insert i W := by ext; simp [W]; grind
        rw [e,add]
        simp only [m,true_and]
        ring
      have e : S ∩ insert i (A ∪ B) = W := by ext; simp [W]; grind
      rw [e,ite_eq_right (fun h => m h.1)]
      ring
    · rw [pressPass P.L P.inside i u hi]
      exact pressRank_below q (n+1) u
  · have e : pressBelow P.L n u = ∅ := by
      ext j
      simp only [pressBelow, mem_filter, notMem_empty, iff_false]
      exact fun h => (not_lt_of_ge h.2.1) (lt_of_lt_of_le j.isLt (not_lt.mp hn))
    have z : pressMask P.L (F.V q) ∅ = F.V q := by ext; simp [pressMask]
    rw [e,inter_empty,z,sum_empty]
    simp [pressRank]
termination_by k-1-n

theorem pressRank_exact (q : Fin (r+1)) :
    (∑ i, if i ∈ S ∧ P.start i ≤ q then (1:ℝ) else 0) =
    pressRank (F.V q) (pressMask P.L (F.V q) S) +
      ∑ i, pressRank (F.V q) (pressCommon P.L (F.V q) S i) := by
  obtain ⟨u⟩ : Nonempty (Fin k) := by
    by_contra h
    have vac : F.V 0 ≤ diagonalLine k := by
      intro x _
      rw [show x = 0 from funext fun i => (h ⟨i⟩).elim]
      exact Submodule.zero_mem _
    exact (F.aboveDiagonal 0).not_ge vac
  have he := pressRank_below S P q 0 u
  have hu : pressBelow P.L 0 u = univ := by ext; simp [pressBelow]
  rw [hu,inter_univ,sum_sub_distrib] at he
  exact sub_eq_iff_eq_add.mp he
end
end Rigidity
