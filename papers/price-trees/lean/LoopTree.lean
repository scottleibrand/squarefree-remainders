import ResetPrices
import Island

/-! A finite automaton. At level n take either output edge at
ratio five, then restart the same block. The word indexing a state
is its address within the current copy. -/
namespace Ties
open Finset Real
noncomputable section
namespace LoopTree
variable {n : ℕ} {p : Word → ℝ} {w r i : Word}

abbrev Addr (n : ℕ) := ↥(nodes n)
def start (n : ℕ) : Addr n := ⟨[],nodes_mem.mpr (Nat.zero_le _)⟩

def step (i : Addr n) (b : Bool) : Addr n :=
  if h : i.val.length < n then
    ⟨i.val++[b],nodes_mem.mpr (by simp; omega)⟩ else start n

def rate (p : Word → ℝ) (i : Addr n) (b : Bool) : ℝ :=
  if i.val.length < n then p (door++(i.val++[b])) / p (door++i.val) else 5

def run (p : Word → ℝ) (n : ℕ) (w : Word) : Addr n × ℝ :=
  w.foldl (fun z b => (step z.1 b,z.2*rate p z.1 b)) (start n,1)

def addr (p n w) := (run p n w).1
def price (p n w) := (run p n w).2

lemma next (p n w b) : addr p n (w++[b]) = step (addr p n w) b := by
  simp [addr,run,List.foldl_append]

lemma price_next (p n w b) :
    price p n (w++[b]) = price p n w * rate p (addr p n w) b := by
  simp [price,addr,run,List.foldl_append]

def graph (p n) : Presentation (Addr n) (price p n) where
  state := addr p n
  child := step
  rate := rate p
  orient _ := false
  root := rfl
  next w b := by simpa using next p n w b
  price w b := by simpa using price_next p n w b

lemma rate_bounds (G : Growth p) (i : Addr n) (b) :
    5/2 ≤ rate p i b ∧ rate p i b ≤ 5 := by
  unfold rate
  split
  · rw [←List.append_assoc,le_div_iff₀ (G.pos _),div_le_iff₀ (G.pos _)]
    exact ⟨by linarith [G.lower (door++i.val) b],G.upper _ _⟩
  norm_num

theorem growth (G : Growth p) (n) : Growth (price p n) := by
  have h : ∀ w, 0 < price p n w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact zero_lt_one
    | append_singleton w b ih =>
      rw [price_next]
      exact mul_pos ih (lt_of_lt_of_le (by norm_num) (rate_bounds G _ _).1)
  refine ⟨h,?_,?_⟩
  · intro w b
    rw [price_next]
    linarith [mul_le_mul_of_nonneg_left (rate_bounds G (addr p n w) b).1 (h w).le]
  intro w b
  rw [price_next,mul_comm (price p n w)]
  exact mul_le_mul_of_nonneg_right (rate_bounds G _ _).2 (h w).le

def Anchor (p : Word → ℝ) (n : ℕ) (a : Word) := (addr p n a).val = []

lemma new_root (p n) : Anchor p n [] := rfl

lemma anchor_link (A : Ready p n) (a : Anchor p n r) (e : r ≠ []) :
    bonus (price p n) r = price p n r * bonus p door := by
  cases r using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r b =>
    have z : ¬ (addr p n r).val.length < n := by
      intro z
      rw [Anchor,next,step,dite_eq_left z] at a
      simp at a
    rw [bonus_child,price_next,rate,ite_eq_right z,A.entry]
    ring

lemma follows (A : Ready p n) (x : Anchor p n r) (e : i.length ≤ n) :
    (addr p n (r++i)).val = i ∧
    price p n (r++i) = price p n r * p (door++i) := by
  induction i using List.reverseRecOn with
  | nil => simp [Anchor] at x; simp [x,A.one]
  | append_singleton i b ih =>
    have m : i.length < n := by simp at e; omega
    obtain ⟨y,z⟩ := ih m.le
    have t : (addr p n (r++i)).val.length < n := by rwa [y]
    rw [←List.append_assoc,next,step,dite_eq_left t,price_next,rate,ite_eq_left t,z]
    simp only [y]
    rw [mul_assoc,mul_div_cancel₀ _ (A.G.pos _).ne']
    exact ⟨trivial,rfl⟩

theorem locate (A : Ready p n) (w : Word) :
    ∃ r, Anchor p n r ∧ w ∈ hang r (nodes n) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],new_root p n,by simp [hang,nodes_mem]⟩
  | append_singleton w b ih =>
    by_cases h : (addr p n w).val.length < n
    · obtain ⟨r,m,y⟩ := ih
      obtain ⟨i,mi,rfl⟩ := mem_image.mp y
      rw [(follows A m (nodes_mem.mp mi)).1] at h
      exact ⟨r,m,by rw [List.append_assoc,hang_mem,nodes_mem]; simp; omega⟩
    refine ⟨w++[b],?_,?_⟩
    · rw [Anchor,next,step,dite_eq_right h]; rfl
    exact mem_image.mpr ⟨[],nodes_mem.mpr (Nat.zero_le _),List.append_nil _⟩

#print axioms LoopTree.growth
#print axioms LoopTree.follows
#print axioms LoopTree.locate
end LoopTree
end
end Ties
