import TripleRows

namespace TripleCount
open Function Finset
open scoped Classical
noncomputable section

abbrev Code := ℕ → ℤ
def pref (S : Tiles) (i : ℕ) := S.filter (· ≤ i)
def score (S : Tiles) (d : Code) (f : ℕ → ℝ) := ∑ i ∈ S, (d i : ℝ)*f i
def val (l : ℝ) (x : Sheet) (i : ℕ) := edge l (x i+1)
def slab (S : Tiles) (l w : ℝ) (d : Code) (x : Sheet) :=
  |score S d (val l x)| < w

lemma changeScore {S : Tiles} {i : ℕ} (hi : i ∈ S) (d : Code) (l : ℝ) (x : Sheet) (a b : ℕ) :
    score S d (val l (update x i a)) - score S d (val l (update x i b)) =
      (d i : ℝ)*(((a:ℝ)-b)*Real.exp (-3*l)) := by
  rw [score,score,← sum_sub_distrib,sum_eq_single_of_mem i hi]
  · simp only [val,update_self,edge,Nat.cast_add,Nat.cast_one];ring
  · intro j _ ne
    simp [val,update_of_ne ne]

lemma slabFiber {S : Tiles} {i : ℕ} (hi : i ∈ S) {d : Code} (hit : d i ≠ 0)
    {l w : ℝ} (hw : 0 < w) {x : Sheet} {F : Tiles}
    (inF : ∀ a ∈ F, slab S l w d (update x i a)) :
    (F.card:ℝ) ≤ 2*w/Real.exp (-3*l)+1 := by
  apply shortRange (by positivity)
  intro a ha b hb
  have one : (1:ℝ) ≤ |(d i:ℝ)| := by
    exact_mod_cast Int.one_le_abs hit
  have p := abs_lt.mp (inF a ha)
  have r := abs_lt.mp (inF b hb)
  rw [le_div_iff₀ (Real.exp_pos _)]
  refine (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) one).trans ?_)
  rw [← abs_mul,← changeScore hi d l x a b,abs_le]
  constructor <;> linarith

variable {S : Tiles} {M : ℕ → Tiles} {l w : ℝ} {q : ℕ → ℝ}
structure Panel (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) (q : ℕ → ℝ) : Prop where
  width : 0 < w
  pos : ∀ i ∈ S, 0 < (M i).card
  rate : ∀ i ∈ S, 2*w/Real.exp (-3*l)+1 ≤ q i * (M i).card

lemma Panel.nonneg (p : Panel S M l w q) (i : ℕ) (hi : i ∈ S) : 0 ≤ q i := by
  have h := p.rate i hi
  have h' := p.width
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h) (by exact_mod_cast p.pos i hi)

def cut (S : Tiles) (M : ℕ → Tiles) (l w : ℝ) (d : Code) :=
  (rows S M).filter (slab S l w d)

theorem cutCost (p : Panel S M l w q) {i : ℕ} (hi : i ∈ S) {s : Code} (si : s i ≠ 0) :
    ((cut S M l w s).card:ℝ) ≤ (rows S M).card * q i := by
  refine resample _ _ i _ _ (p.pos i hi) (fun x h =>
    (rowSpec.mp (mem_filter.mp h).1).1 i hi) (fun x h z hz =>
    rowUpdate (mem_filter.mp h).1 hi hz) ?_
  intro y _
  exact (slabFiber hi si p.width (x:=y) (fun _ h =>
    (mem_filter.mp (mem_filter.mp h).2).2)).trans (p.rate i hi)

theorem twoCuts (p : Panel S M l w q) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    {s d : Code} (si : s i ≠ 0) (sj : s j = 0) (dj : d j ≠ 0) :
    (((cut S M l w s).filter (slab S l w d)).card:ℝ) ≤ (rows S M).card * q i * q j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cutCost p hi si) (p.nonneg j hj))
  apply resample _ _ j _ _ (p.pos j hj)
  · intro x h
    exact (rowSpec.mp (mem_filter.mp (mem_filter.mp h).1).1).1 j hj
  · intro x h z hz
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp h).1
    refine mem_filter.mpr ⟨rowUpdate a hj hz,?_⟩
    have e := changeScore hj s l x z (x j)
    rw [sj,Int.cast_zero,zero_mul,sub_eq_zero,update_eq_self] at e
    unfold slab
    rw [e];exact b
  · intro y _
    exact (slabFiber hj dj p.width (x:=y) (fun _ h =>
      (mem_filter.mp (mem_filter.mp h).2).2)).trans (p.rate j hj)
end
end TripleCount
#print axioms TripleCount.cutCost
#print axioms TripleCount.twoCuts
