import Rigidity.ReverseEntropy
import Rigidity.DepthRounding
import Rigidity.DepthFields

/-! A vacancy flag for each unvisited ancestor. When a vertex is visited
its stored flag is replaced by its representative bit. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

abbrev TrieState := ℕ → Option Bool

def vacancy (s : TrieState) (q : ℕ) : ℕ :=
  if 0 < q ∧ s q = none then 1 else 0

def markAncestors (s : TrieState) (w : ℕ) (b : Option Bool) (q : ℕ) : Option Bool :=
  if treeBelow q w ∧ b.isSome then b else s q

def stopPay (s : TrieState) (w : ℕ) (ps : List ℕ) :=
  mergeSum (vacancy s) (fun _ p => p) w ps

def pairChance (n : ℕ) : ℝ := min 1 ((n:ℝ)/treeDen)

def trieChoice (s : TrieState) (w : ℕ) (ps : List ℕ) : ReverseChildren :=
  match s (2*w), s (2*w+1) with
  | some x, some y => .fixed x y
  | none, some y => .freeLeft y
  | some x, none => .freeRight x
  | none, none => .freePair (pairChance (stopPay s w ps))
      (le_min zero_le_one (by positivity)) (min_le_left _ _)

def trieAction (w : ℕ) (ps : List ℕ) : ReverseAction TrieState :=
  ⟨fun s => trieChoice s w ps,fun s b => markAncestors s w b⟩

def trieRun : BlockRows → ReverseProcess TrieState
  | [] => reverseStart (fun _ => none)
  | (w,ps)::rs => reverseAdvance (trieRun rs) (trieAction w ps)

def cleanRows (rs : BlockRows) : Prop :=
  (rs.map Prod.fst).Nodup ∧ ∀ e ∈ rs, 0 < e.1 ∧ e.1 < 32 ∧ ∀ p ∈ e.2, p < treeDen

theorem cleanRows_tail {w : ℕ} {ps : List ℕ} {rs : BlockRows}
    (hc : cleanRows ((w,ps)::rs)) : cleanRows rs :=
  ⟨(List.nodup_cons.mp hc.1).2,fun _ he => hc.2 _ (List.mem_cons_of_mem _ he)⟩

theorem vacancy_update (s : TrieState) (w q : ℕ) (b : Option Bool) :
    vacancy (markAncestors s w b) q =
      if treeBelow q w ∧ b.isSome then 0 else vacancy s q := by
  cases b <;> by_cases h : treeBelow q w = true <;> simp [vacancy,markAncestors,h]

theorem vacancy_le (s : TrieState) (q : ℕ) : vacancy s q ≤ 1 := by
  unfold vacancy
  split <;> decide

theorem trieVacancy_mono {rs : BlockRows} (hc : cleanRows rs)
    (x : (trieRun rs).sample) (q : ℕ) :
    vacancy ((trieRun rs).state x) (q/2) ≤ vacancy ((trieRun rs).state x) q := by
  induction rs generalizing q with
  | nil =>
    change vacancy (fun _ => none) (q/2) ≤ vacancy (fun _ => none) q
    simp [vacancy]; split <;> split <;> omega
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    obtain ⟨y,i⟩ := x
    let s := (trieRun rs).state y
    let b := nextRepresentative (trieChoice s w ps) i
    change vacancy (markAncestors s w b) (q/2) ≤ vacancy (markAncestors s w b) q
    rw [vacancy_update,vacancy_update]
    have hw : w < 32 := (hc.2 (w,ps) List.mem_cons_self).2.1
    split
    · exact Nat.zero_le _
    next h =>
      split
      next hh =>
        by_cases hq : q/2 = 0
        · simp [hq,vacancy]
        exfalso
        apply h
        refine ⟨?_,hh.2⟩
        have ht := hh.1
        simp only [treeBelow,Bool.or_eq_true,beq_iff_eq] at ht ⊢
        omega
      exact ih (cleanRows_tail hc) y q

theorem trie_unseen {rs : BlockRows} (hc : cleanRows rs)
    (x : (trieRun rs).sample) (q : ℕ) (hp : 0 < q) (h : q ∉ rs.map Prod.fst) :
    vacancy ((trieRun rs).state x) q =
    vacancy ((trieRun rs).state x) (2*q) * vacancy ((trieRun rs).state x) (2*q+1) := by
  induction rs with
  | nil =>
    change vacancy (fun _ => none) q = vacancy (fun _ => none) (2*q) * vacancy (fun _ => none) (2*q+1)
    simp [vacancy,hp]
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    obtain ⟨y,i⟩ := x
    let s := (trieRun rs).state y
    let b := nextRepresentative (trieChoice s w ps) i
    change vacancy (markAncestors s w b) q = vacancy (markAncestors s w b) (2*q) *
      vacancy (markAncestors s w b) (2*q+1)
    have hw : w < 32 := (hc.2 (w,ps) List.mem_cons_self).2.1
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have hchild : treeBelow q w = true ↔ treeBelow (2*q) w = true ∨ treeBelow (2*q+1) w = true := by
      simp only [treeBelow,Bool.or_eq_true,beq_iff_eq]
      omega
    rw [vacancy_update,vacancy_update,vacancy_update]
    have hh : vacancy s q = vacancy s (2*q) * vacancy s (2*q+1) := ih (cleanRows_tail hc) y h.2
    by_cases hb : b.isSome = true
    · simp only [hb,and_true,hchild]
      split_ifs <;> first | exact hh | simp_all only [zero_mul,mul_zero] <;> tauto
    · simpa [hb] using hh

end
end Rigidity
