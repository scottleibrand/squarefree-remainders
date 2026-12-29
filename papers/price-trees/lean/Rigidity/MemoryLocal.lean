import Rigidity.MemoryTrace

/-! A residual at i only reads the update list in i's subtree.
Tied prices may use any common tie break on that subtree. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryDown (L : SplitRows k) (D : SplitSet k) :=
  ∀ i ∈ D, ∀ j, splitAncestor L i j → j ∈ D

def memoryTree (L : SplitRows k) (u : Slot k) := insert u (pressDesc L u)

theorem memoryTree_mem : i ∈ memoryTree L u ↔ i = u ∨ splitAncestor L u i := by
  rw [memoryTree,mem_insert,pressDesc_iff]

theorem memoryTree_down : memoryDown L (memoryTree L u) := by
  intro i hi j hj
  apply memoryTree_mem.mpr
  right
  rcases memoryTree_mem.mp hi with rfl|hi
  · exact hj
  exact (hi.trans_child hj).1

theorem memory_update_congr (hD : memoryDown L D) (hp : p v = q v)
    (hl : exchL L p v = exchL L q v) (hc : ∀ i ∈ D, c i = d i) :
    ∀ i ∈ D, exchUpdate L p v c i = exchUpdate L q v d i := by
  intro i hi
  by_cases h : i ∈ exchAnc L v
  · have he (a : ℕ) (ha : i.val ≤ a) :
        exchCost c (exchAnc L v) a k = exchCost d (exchAnc L v) a k := by
      refine exchCost_congr (fun _ _ _ => Iff.rfl) ?_
      intro j hj hj' _
      rcases (ha.trans hj').eq_or_lt with rfl'|g
      · exact hc j (Fin.ext rfl' ▸ hi)
      exact hc j (hD i hi j (exchAnc_chain.2 _ h _ hj g))
    simp only [exchUpdate,exchRun,exchNext,h,↓reduceIte,hp,hl,he _ le_rfl,
      he _ (Nat.le_succ i.val)]
  simp only [exchUpdate,exchRun,exchNext,h,↓reduceIte,hp,hl,hc i hi]

theorem memory_update_out (hD : memoryDown L D) (hv : v ∉ D) :
    ∀ i ∈ D, exchUpdate L p v c i = c i := by
  intro i hi
  have h : i ∉ exchAnc L v := fun h => hv (hD _ hi _ (exchAnc_mem.mp h))
  have h' : i ≠ v := fun e => hv (e ▸ hi)
  simp only [exchUpdate,exchRun,exchNext,h,h',↓reduceIte]

theorem memory_fold_congr (hD : memoryDown L D)
    (hp : ∀ j ∈ D, p j = q j) (hl : ∀ j ∈ D, exchL L p j = exchL L q j)
    (hc : ∀ i ∈ D, c i = d i) (s : List (Slot k)) :
    ∀ i ∈ D, memoryFold L p c s i =
      memoryFold L q d (s.filter fun j => decide (j ∈ D)) i := by
  induction s generalizing c d with
  | nil => exact hc
  | cons v s ih =>
    by_cases hv : v ∈ D
    · rw [List.filter_cons_of_pos (by simp [hv])]
      exact ih (memory_update_congr hD (hp _ hv) (hl _ hv) hc)
    rw [List.filter_cons_of_neg (by simp [hv])]
    exact ih fun i hi => (memory_update_out hD hv _ hi).trans (hc i hi)

theorem MemoryTrace.congr (hc : MemoryTrace L p τ A c) (hd : MemoryTrace L q σ B d)
    (hD : memoryDown L D) (hs : ∀ j ∈ D, j ∈ A ↔ j ∈ B)
    (hp : ∀ j ∈ D, p j = q j) (hl : ∀ j ∈ D, exchL L p j = exchL L q j)
    (ho : ∀ i ∈ D, ∀ j ∈ D, τ i < τ j → σ i < σ j) :
    ∀ i ∈ D, c i = d i := by
  obtain ⟨s,hs',hs'',es⟩ := hc.order
  obtain ⟨t,ht',ht'',et⟩ := hd.order
  let : Std.Antisymm (fun i j => σ i < σ j) :=
    ⟨fun _ _ ha hb => (ha.not_ge hb.le).elim⟩
  let : Std.Irrefl (fun i j => σ i < σ j) := ⟨fun _ => lt_irrefl _⟩
  let f (j : Slot k) := decide (j ∈ D)
  have e : s.filter f = t.filter f := by
    apply List.Pairwise.eq_of_mem_iff (r := fun i j => σ i < σ j) _
      (ht''.filter f)
    · intro i
      simp only [List.mem_filter,f,decide_eq_true_eq,hs',ht']
      exact and_congr_left (hs i)
    apply (hs''.filter f).imp_of_mem
    simp only [List.mem_filter,f,decide_eq_true_eq]
    intro a b hi hj
    exact ho _ hi.2 _ hj.2
  intro i hi
  rw [←es,←et,memory_fold_congr hD hp hl (d:=0) (fun _ _ => rfl) s i hi,
    memory_fold_congr hD (q:=q) (fun _ _ => rfl) (fun _ _ => rfl)
      (d:=0) (fun _ _ => rfl) t i hi]
  rw [show s.filter (fun j => decide (j ∈ D)) = t.filter f from e]

theorem MemoryTrace.off (hc : MemoryTrace L p τ A c) (hd : MemoryTrace L p τ (insert w A) d)
    (hi : i ∉ exchAnc L w) (hi' : i ≠ w) : c i = d i := by
  have hw : w ∉ memoryTree L i := fun h => (memoryTree_mem.mp h).elim
    (fun e => hi' e.symm) (fun g => hi (exchAnc_mem.mpr g))
  refine hc.congr hd memoryTree_down ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ h => h) i (mem_insert_self ..)
  intro j hj
  simp [show j ≠ w by intro e; exact hw (e ▸ hj)]

end
end Rigidity
