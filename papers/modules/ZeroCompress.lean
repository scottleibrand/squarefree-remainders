import ZeroSwap

/-! Move a passing set to the bottom or to the top without hurting the relevant size inequality. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

variable {q d H : ℕ}

def possible (B d x : ℕ) := ∃ s : Finset ℕ,
  s.card = d ∧ (∀ i ∈ s, 0 < i) ∧ test B x s

lemma possible_of (m : s ∈ page B H d x) : possible B d x := by
  obtain ⟨l,t⟩ := mem_filter.mp m
  obtain ⟨u,w⟩ := layer_mem.mp l
  exact ⟨s,w,fun _ i => (slots_mem.mp (u i)).1,t⟩

lemma compressed (cy : cycle B T) :
    possible B d x ↔ (page B (d*T) d x).Nonempty := by
  refine ⟨?_,fun ⟨_,m⟩ => possible_of m⟩
  rintro ⟨s,sz,pos,ok⟩
  let H := s.sup id + d*T
  have fit : 0+d*T ≤ H := by unfold H;omega
  have one : s ∈ page B H d x := by
    refine mem_filter.mpr ⟨layer_mem.mpr ⟨fun i h => slots_mem.mpr ⟨pos _ h,?_⟩,sz⟩,ok⟩
    exact (show i ≤ s.sup id from le_sup (f:=id) h).trans (Nat.le_add_right ..)
  obtain ⟨t,m,z⟩ := exists_min_image _ value ⟨s,one⟩
  obtain ⟨l,r⟩ := mem_filter.mp m
  obtain ⟨sub,len⟩ := layer_mem.mp l
  refine ⟨t,mem_filter.mpr ⟨layer_mem.mpr ⟨fun i hi =>
    slots_mem.mpr ⟨(slots_mem.mp (sub hi)).1,?_⟩,len⟩,r⟩⟩
  by_contra! big
  obtain ⟨j,_,b,p,e⟩ := swap cy m hi fit
  have v := z _ p
  have a := Nat.pow_lt_pow_right (show 1 < (2:ℕ) by decide) (show j < i by omega)
  omega

lemma maximize (cy : cycle B T) (m : s ∈ page B H d x) (fit : q+d*T = H) :
    ∃ t ∈ page B H d x, value s ≤ value t ∧ ∀ i ∈ t, q < i := by
  obtain ⟨t,ok,z⟩ := exists_max_image _ value ⟨s,m⟩
  refine ⟨_,ok,z s m,fun i hi => ?_⟩
  by_contra! small
  obtain ⟨j,a,_,p,e⟩ := swap cy ok hi fit.le
  have v := z _ p
  have b := Nat.pow_lt_pow_right (show 1 < (2:ℕ) by decide) (show i < j by omega)
  omega

lemma poss_eq (d : ℕ) (eq : x ≡ y [MOD modulus B]) :
    possible B d x ↔ possible B d y := by
  simp only [possible,test_eq eq]

def silent (B d x : ℕ) := flag (¬possible B d x)

lemma early_formula (cy : cycle B T) (fit : r*T ≤ h) (lt : i < 2^h) :
    blank B h r (input h i) = silent B r (input h i) := by
  have e : (screened B (h+1) r (input h i)).Nonempty ↔ possible B r (input h i) := by
    constructor
    · rintro ⟨s,m⟩
      obtain ⟨v,a⟩ := mem_filter.mp m
      exact possible_of (s:=s) (H:=h+1) (mem_filter.mpr ⟨(mem_filter.mp v).1,a⟩)
    intro z
    obtain ⟨s,m⟩ := (compressed cy).mp z
    obtain ⟨l,t⟩ := mem_filter.mp m
    obtain ⟨sub,w⟩ := layer_mem.mp l
    have below := small_value (sub.trans (slots_mono fit))
    have b := (DyadicEdge.bounds lt).1
    exact ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨layer_mem.mpr
      ⟨sub.trans (slots_mono (by omega)),w⟩,by omega⟩,t⟩⟩
  rw [blank,silent,e]

#print axioms compressed
#print axioms maximize
#print axioms early_formula

end
end NoHit
