import CapDeadline
namespace CapHistory
open StefGeom Finset
noncomputable section
abbrev Word := List ℤ
def prepend (s : ℤ) : Word ↪ Word where
  toFun := List.cons s
  inj' := by intro a b h; exact (List.cons.inj h).2
def put (s : ℤ) (F : Finset Word) := F.map (prepend s)
lemma put_mem (s : ℤ) (F : Finset Word) (w : Word) :
    w ∈ put s F ↔ ∃ z ∈ F, s::z = w := mem_map
lemma separate {a b : ℤ} (h : a ≠ b) (F G : Finset Word) :
    Disjoint (put a F) (put b G) := by
  apply disjoint_left.mpr
  intro w u v
  obtain ⟨z,_,rfl⟩ := (put_mem ..).mp u
  obtain ⟨y,_,e⟩ := (put_mem ..).mp v
  exact h (List.cons.inj e).1.symm

def words : ℕ → ℕ → Finset Word
  | 0,_ => {[]}
  | n+1,0 => put 0 (words n 0)
  | n+1,k+1 => (put 0 (words n (k+1)) ∪ put 1 (words n k)) ∪ put (-1) (words n k)

theorem wordCount (n k : ℕ) : ((words n k).card : ℝ) = count n k := by
  induction n generalizing k with
  | zero => simp [words,countZero]
  | succ n ih =>
    cases k with
    | zero => simp [words,put,ih,countNone]
    | succ k =>
      rw [words,card_union_of_disjoint (disjoint_union_left.mpr
        ⟨separate (by decide) _ _,separate (by decide) _ _⟩),
        card_union_of_disjoint (separate (by decide) _ _),countStep]
      simp only [put,card_map,Nat.cast_add,ih]
      ring

def dot : Word → Hist → ℝ
  | [],_ => 0
  | a::w,h => a*h 0 + dot w (fun i => h (i+1))

def valid : Word → ℕ → ℕ → Prop
  | [],n,_ => n=0
  | _::_,0,_ => False
  | a::w,n+1,k => (a=0 ∧ valid w n k) ∨
      ((a=1 ∨ a= -1) ∧ 0<k ∧ valid w n (k-1))

theorem exactly (u : Word) (n k : ℕ) : u ∈ words n k ↔ valid u n k := by
  induction n generalizing u k with
  | zero => cases u <;> simp [words,valid]
  | succ n ih =>
    cases k <;> cases u <;> simp [words,put_mem,valid,ih] <;> aesop

theorem window (M : Model) (n k : ℕ) (h : Hist) (y : ℝ) :
    y ∈ M.build n h k ↔ ∃ w ∈ words n k, y-dot w h ∈ M.seed := by
  induction n generalizing k h y with
  | zero => simp [Model.build,words,dot]
  | succ n ih =>
    have add (F : Finset Word) (a : ℤ) :
        (∃ w ∈ put a F, y-dot w h ∈ M.seed) ↔
        ∃ w ∈ F, (y-a*h 0)-dot w (fun i => h (i+1)) ∈ M.seed := by
      constructor
      · rintro ⟨w,hw,r⟩
        obtain ⟨z,hz,rfl⟩ := (put_mem ..).mp hw
        rw [dot,← sub_sub] at r
        exact ⟨z,hz,r⟩
      · rintro ⟨w,hw,r⟩
        exact ⟨a::w,(put_mem ..).mpr ⟨w,hw,rfl⟩,by rw [dot,← sub_sub];exact r⟩
    have union (F G : Finset Word) :
        (∃ w ∈ F ∪ G, y-dot w h ∈ M.seed) ↔
          (∃ w ∈ F, y-dot w h ∈ M.seed) ∨ (∃ w ∈ G, y-dot w h ∈ M.seed) := by
      simp only [mem_union,or_and_right,exists_or]
    cases k with
    | zero =>
      rw [words,add]
      simp [Model.build,advance,capped,sh,side,ih]
    | succ k =>
      rw [words,union,union,add,add,add]
      simp only [Int.cast_zero,zero_mul,sub_zero,Int.cast_one,one_mul,Int.cast_neg,
        neg_mul,sub_neg_eq_add,← ih]
      simp [Model.build,advance,capped,side,sh,sub_eq_add_neg,add_comm]
end
end CapHistory
#print axioms CapHistory.wordCount
#print axioms CapHistory.exactly
#print axioms CapHistory.window
