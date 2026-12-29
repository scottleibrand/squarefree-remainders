import Rigidity.RowData

/-! Construct the split rows directly from the binary cutoff tree.
Internal paths are relative to the current node until the final
reindexing. The recursive witness keeps the leftmost leaf and the fact
that its entire row is zero, which makes the root edge compatible with
all lower splits. No ordering by time is used here. -/
namespace Rigidity
noncomputable section

private structure SplitWitness (B : ℝ) (a : Suffix) (t : ℝ) (k : ℕ) where
  leaf : Type
  node : Type
  [leafFinite : Fintype leaf]
  [nodeFinite : Fintype node]
  leaf_count : Fintype.card leaf = k
  split_count : Fintype.card node + 1 = k
  first : leaf
  path : leaf → List Bool
  vertex : node → List Bool
  left : node → leaf
  right : node → leaf
  bit : leaf → node → Bool
  first_path : ∃ d : ℕ, path first = List.replicate d false
  first_row : ∀ i, bit first i = false
  paths_inj : Function.Injective path
  vertex_inj : Function.Injective vertex
  branch_time : ∀ i, B ≤ t * blockProduct a (vertex i)
  terminal_time : ∀ u, t * blockProduct a (path u) < B
  left_path : ∀ i, ∃ d : ℕ, path (left i) = vertex i ++ [false] ++ List.replicate d false
  right_path : ∀ i, ∃ d : ℕ, path (right i) = vertex i ++ [true] ++ List.replicate d false
  rows_inj : Function.Injective bit
  left_bit : ∀ i, bit (left i) i = false
  right_bit : ∀ i, bit (right i) i = true
  off : ∀ i j, j ≠ i → bit (left i) j = bit (right i) j
  connected : ∀ f : leaf → ℕ, (∀ i, f (left i) = f (right i)) → ∀ u v, f u = f v

attribute [instance] SplitWitness.leafFinite SplitWitness.nodeFinite

variable {B t : ℝ} {a : Suffix} {m n k : ℕ}

private def splitSingle (a : Suffix) (h : t < B) : SplitWitness B a t 1 where
  leaf := Unit
  node := Empty
  leaf_count := rfl
  split_count := rfl
  first := ()
  path := fun _ => []
  vertex := Empty.elim
  left := Empty.elim
  right := Empty.elim
  bit := fun _ => Empty.elim
  first_path := ⟨0,rfl⟩
  first_row := fun i => i.elim
  paths_inj := fun _ _ _ => Subsingleton.elim _ _
  vertex_inj := fun i => i.elim
  branch_time := fun i => i.elim
  terminal_time := fun _ => by simpa [blockProduct] using h
  left_path := fun i => i.elim
  right_path := fun i => i.elim
  rows_inj := fun _ _ _ => Subsingleton.elim _ _
  left_bit := fun i => i.elim
  right_bit := fun i => i.elim
  off := fun i => i.elim
  connected := fun _ _ u v => by cases u; cases v; rfl

private def splitJoin (h : B ≤ t)
    (l : SplitWitness B (a.2,false) (t * edge a false) m)
    (r : SplitWitness B (a.2,true) (t * edge a true) n) :
    SplitWitness B a t (m+n) where
  leaf := l.leaf ⊕ r.leaf
  node := Option (l.node ⊕ r.node)
  leaf_count := by rw [Fintype.card_sum,l.leaf_count,r.leaf_count]
  split_count := by
    rw [Fintype.card_option,Fintype.card_sum]
    have hl := l.split_count
    have hr := r.split_count
    omega
  first := .inl l.first
  path := fun
    | .inl u => false :: l.path u
    | .inr v => true :: r.path v
  vertex := fun
    | none => []
    | some (.inl i) => false :: l.vertex i
    | some (.inr i) => true :: r.vertex i
  left := fun
    | none => .inl l.first
    | some (.inl i) => .inl (l.left i)
    | some (.inr i) => .inr (r.left i)
  right := fun
    | none => .inr r.first
    | some (.inl i) => .inl (l.right i)
    | some (.inr i) => .inr (r.right i)
  bit := fun u i => match u,i with
    | .inl _, none => false
    | .inr _, none => true
    | .inl x, some (.inl j) => l.bit x j
    | .inr y, some (.inr j) => r.bit y j
    | _, _ => false
  first_path := by
    obtain ⟨d,hd⟩ := l.first_path
    exact ⟨d+1,by simp [hd,List.replicate_succ]⟩
  first_row := by
    rintro (_ | (j|j))
    · rfl
    · exact l.first_row j
    · rfl
  paths_inj := by
    rintro (u|u) (v|v) he <;> simp only [List.cons.injEq] at he
    · exact congrArg Sum.inl (l.paths_inj he.2)
    · exact Bool.false_ne_true he.1 |>.elim
    · exact (Ne.symm Bool.false_ne_true) he.1 |>.elim
    · exact congrArg Sum.inr (r.paths_inj he.2)
  vertex_inj := by
    rintro (_ | (i|i)) (_ | (j|j)) he <;> simp at he ⊢
    · exact l.vertex_inj he
    · exact r.vertex_inj he
  branch_time := by
    rintro (_ | (i|i))
    · simpa [blockProduct] using h
    · simpa [blockProduct,mul_assoc] using l.branch_time i
    · simpa [blockProduct,mul_assoc] using r.branch_time i
  terminal_time := by
    rintro (u|u)
    · simpa [blockProduct,mul_assoc] using l.terminal_time u
    · simpa [blockProduct,mul_assoc] using r.terminal_time u
  left_path := by
    rintro (_ | (i|i))
    · obtain ⟨d,hd⟩ := l.first_path
      exact ⟨d,by simp [hd]⟩
    · obtain ⟨d,hd⟩ := l.left_path i
      exact ⟨d,by simp [hd]⟩
    · obtain ⟨d,hd⟩ := r.left_path i
      exact ⟨d,by simp [hd]⟩
  right_path := by
    rintro (_ | (i|i))
    · obtain ⟨d,hd⟩ := r.first_path
      exact ⟨d,by simp [hd]⟩
    · obtain ⟨d,hd⟩ := l.right_path i
      exact ⟨d,by simp [hd]⟩
    · obtain ⟨d,hd⟩ := r.right_path i
      exact ⟨d,by simp [hd]⟩
  rows_inj := by
    rintro (u|u) (v|v) he
    · exact congrArg Sum.inl (l.rows_inj (funext fun j => congrFun he (some (.inl j))))
    · exact Bool.false_ne_true (congrFun he none) |>.elim
    · exact (Ne.symm Bool.false_ne_true) (congrFun he none) |>.elim
    · exact congrArg Sum.inr (r.rows_inj (funext fun j => congrFun he (some (.inr j))))
  left_bit := by
    rintro (_ | (i|i))
    · rfl
    · exact l.left_bit i
    · exact r.left_bit i
  right_bit := by
    rintro (_ | (i|i))
    · rfl
    · exact l.right_bit i
    · exact r.right_bit i
  off := by
    rintro (_ | (i|i)) (_ | (j|j)) hne <;> simp [l.first_row,r.first_row] at hne ⊢
    · exact l.off i j hne
    · exact r.off i j hne
  connected := by
    intro f h
    have hl := l.connected (fun x => f (.inl x)) (fun i => h (some (.inl i)))
    have hr := r.connected (fun y => f (.inr y)) (fun i => h (some (.inr i)))
    have root : f (.inl l.first) = f (.inr r.first) := h none
    rintro (u|u) (v|v)
    · exact hl u v
    · exact (hl u l.first).trans (root.trans (hr r.first v))
    · exact (hr u r.first).trans (root.symm.trans (hl l.first v))
    · exact hr u v


private theorem splitWitnessOfCut {T : BinaryTree} (h : cutoff B T a t) :
    Nonempty (SplitWitness B a t (leafCount T)) := by
  induction T generalizing a t with
  | leaf => exact ⟨splitSingle a h⟩
  | fork l r hl hr =>
    rw [cutoff] at h
    obtain ⟨L⟩ := hl h.2.1
    obtain ⟨R⟩ := hr h.2.2
    exact ⟨splitJoin (a:=a) h.1 L R⟩

private def indexSplitRows (T : SplitWitness B a t k)
    (u : T.leaf ≃ Fin k) (v : T.node ≃ Fin (k-1)) : SplitRows k where
  left i := u (T.left (v.symm i))
  right i := u (T.right (v.symm i))
  bit x i := T.bit (u.symm x) (v.symm i)
  distinct := by
    intro x y h
    apply u.symm.injective
    apply T.rows_inj
    funext i
    simpa using congrFun h (v i)
  first := by
    intro i
    simpa using T.left_bit (v.symm i)
  second := by
    intro i
    simpa using T.right_bit (v.symm i)
  off := by
    intro i j h
    simpa using T.off _ _ (v.symm.injective.ne h)
  connected := by
    intro f h x y
    have core (i : T.node) : f (u (T.left i)) = f (u (T.right i)) := by
      simpa using h (v i)
    simpa using T.connected (fun z => f (u z)) core (u.symm x) (u.symm y)

private def seedRows (T : SplitWitness B (false,true) (1/2) k)
    (u : T.leaf ≃ Fin k) (v : T.node ≃ Fin (k-1)) : RowPaths k B where
  L := indexSplitRows T u v
  v i := blockSeed ++ T.vertex (v.symm i)
  leaf x := blockSeed ++ T.path (u.symm x)
  seed i := ⟨T.vertex (v.symm i),rfl⟩
  distinct := by
    intro i j h
    exact v.symm.injective (T.vertex_inj (List.append_cancel_left h))
  times := by
    intro i
    rw [blockSeed_time.2.2.2]
    exact T.branch_time _
  left := by
    intro i
    obtain ⟨d,e⟩ := T.left_path (v.symm i)
    exact ⟨d,by simp [indexSplitRows,e]⟩
  right := by
    intro i
    obtain ⟨d,e⟩ := T.right_path (v.symm i)
    exact ⟨d,by simp [indexSplitRows,e]⟩

/-- In addition to the RowPaths interface, these leaves have distinct
paths, are strictly below the cutoff, and start with the target seed. -/
theorem rowPaths_cut_witness {T : BinaryTree} (hc : rootCut B T) :
    ∃ P : RowPaths (leafCount T) B, Function.Injective P.leaf ∧
      (∀ i, blockTime blockScale (P.leaf i) < B) ∧
      ∀ i, ∃ w, P.leaf i = blockSeed ++ w := by
  obtain ⟨A⟩ := splitWitnessOfCut hc.2.2
  let u := Fintype.equivFinOfCardEq A.leaf_count
  have count : Fintype.card A.node = leafCount T - 1 := by
    have := A.split_count
    omega
  let v := Fintype.equivFinOfCardEq count
  refine ⟨seedRows A u v,?_,?_,?_⟩
  · intro x y h
    exact u.symm.injective (A.paths_inj (List.append_cancel_left h))
  · intro i
    change blockTime blockScale (blockSeed ++ A.path (u.symm i)) < B
    rw [blockSeed_time.2.2.2]
    exact A.terminal_time _
  · exact fun i => ⟨A.path (u.symm i),rfl⟩

theorem rowPaths_exists {B : ℝ} {T : BinaryTree} (hc : rootCut B T) :
    Nonempty (RowPaths (leafCount T) B) := by
  obtain ⟨P,_⟩ := rowPaths_cut_witness hc
  exact ⟨P⟩

end
end Rigidity
