import TwinDirections

/-! Uniform regular-bin estimates with the two algebraic degeneracies
kept separate. The only remaining input concerns pure levels. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure BudgetAt (R J Z Y M : ℕ) : Prop extends Limits R J Z where
  yp : 1 ≤ Y
  max_shift : M ≤ Z
  direct : M^2*(2*(24*Y^4)^2) ≤ Z
  quartic : M^3*(24*(720*Y^6)^4) ≤ Z

abbrev Budget (R J Z Y : ℕ) := BudgetAt R J Z Y R

structure Data (p : ι → Point) (S : Finset ι) (R J Z Y : ℕ) (h : ℤ) : Prop
    extends Positions p S J where
  hn : h ≠ 0
  hr : h.natAbs ≤ R
  eq : ∀ i ∈ S, eqn false (p i) = h
  sp : ∀ i ∈ S, 0 < (p i).s
  rp : ∀ i ∈ S, 0 < (p i).r
  sz : ∀ i ∈ S, (h*(p i).s).natAbs ≤ Z
  small4 : ∀ i ∈ S, ∀ j, (row4 (p i) j).natAbs ≤ Y
  small6 : ∀ i ∈ S, ∀ j, (row6 (p i) j).natAbs ≤ Y

lemma Data.sub (a : Data p S R J Z Y h) (t : T ⊆ S) : Data p T R J Z Y h :=
  ⟨a.toPositions.sub t,a.hn,a.hr,fun i hi => a.eq i (t hi),
    fun i hi => a.sp i (t hi),fun i hi => a.rp i (t hi),fun i hi => a.sz i (t hi),
    fun i hi => a.small4 i (t hi),fun i hi => a.small6 i (t hi)⟩

def regular3 (p : ι → Point) (S : Finset ι) :=
  ∀ f : Form, ∀ T ⊆ S, (∀ i ∈ T, maps (left f) (right f) (p i)) →
    sparse_pure p T 3 (derived (left f) (right f))

def regular4 (p : ι → Point) (S : Finset ι) :=
  ∀ f g : Quad, ∀ T ⊆ S, (∀ i ∈ T, qm f g (p i)) →
    sparse_pure p T 4 (graph f g)

lemma plus {U V : ℕ} (rp : 32 ≤ R) (x : U ≤ 2*R) (y : V ≤ R^n) (np : 1 ≤ n) :
    U+V ≤ R^(n+1) := by
  have le : R ≤ R^n := Nat.le_self_pow (by omega : n ≠ 0) _
  apply le_trans (b:=3*R^n) (by omega)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem linear_count (b : BudgetAt R J Z Y M) (a : Data p S M J Z Y h) (reg : regular3 p S)
    (s : ShortKernel.singular S (row4 ∘ p)) : S.card ≤ R^13 := by
  obtain ⟨f,ok,size,m⟩ := pick_linear b.yp a.small4 s
  by_cases zero : f.det = 0
  · let P := fun i => right f (xy (p i)) = 0
    let T := S.filter P
    let U := S.filter fun i => ¬P i
    have ts : T ⊆ S := filter_subset ..
    have us : U ⊆ S := filter_subset ..
    have d := a.sub ts
    have lo : T.card ≤ 1*R :=
      joint d.toPositions a.hn (b.tau _ (Int.natAbs_ne_zero.mpr a.hn)
        (a.hr.trans b.max_shift)) d.eq d.sp (hom_left f) (hom_right f) (any_proper ok)
        (fun i hi => m i (ts hi)) (fun _ h => (mem_filter.mp h).2)
    have up : U.card ≤ R^12 := by
      rcases U.eq_empty_or_nonempty with e|⟨j,hj⟩
      · simp [e]
      have u := a.sub us
      exact fixed_ratio b.toLimits u.toPositions (u.sp j hj) (u.rp j hj) a.hn (u.sz j hj)
        u.eq (fun i hi => flat_ratio zero (m i (us hi)) (m j (us hj))
          (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact plus b.large (lo.trans (by omega)) up (by decide)
  have cap : (h^2*f.det).natAbs ≤ Z := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left a.hr 2) size).trans b.direct
  have u := divisor_levels b.toLimits a.toPositions (hom_derived (hom_left f) (hom_right f))
    (by decide) (by decide) (reg f S (Subset.refl S) m)
    (mul_ne_zero (pow_ne_zero _ a.hn) zero) cap (fun i hi => reduce4 (m i hi) (a.eq i hi))
  exact u.trans (Nat.pow_le_pow_right (by have := b.large; omega) (by decide))

theorem quadratic_count (b : BudgetAt R J Z Y M) (a : Data p S M J Z Y h)
    (reg : regular3 p S) (reg' : regular4 p S)
    (s : ShortKernel.singular S (row6 ∘ p)) : S.card ≤ R^14 := by
  obtain ⟨f,g,ok,size,m⟩ := pick_quadratic b.yp a.small6 s
  by_cases zero : (syl f g).det = 0
  · let P := fun i => g.eval (xy (p i)) = 0
    let T := S.filter P
    let U := S.filter fun i => ¬P i
    have ts : T ⊆ S := filter_subset ..
    have us : U ⊆ S := filter_subset ..
    have d := a.sub ts
    have lo : T.card ≤ 2*R :=
      joint d.toPositions a.hn (b.tau _ (Int.natAbs_ne_zero.mpr a.hn)
        (a.hr.trans b.max_shift)) d.eq d.sp f.hom g.hom ok
        (fun i hi => m i (ts hi)) (fun _ h => (mem_filter.mp h).2)
    obtain ⟨w,wn,lin⟩ := reduce_graph zero
    have up : U.card ≤ R^13 := linear_count b (a.sub us)
      (fun f V hv => reg f V (hv.trans us))
      (linear_singular wn (fun i hi => lin _ (m i (us hi)) (mem_filter.mp hi).2))
    rw [← card_filter_add_card_filter_not (s:=S) P]
    exact plus b.large lo up (by decide)
  have cap : (h^3*(syl f g).det).natAbs ≤ Z := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left a.hr 3) size).trans b.quartic
  have u := divisor_levels b.toLimits a.toPositions (hom_derived f.hom g.hom)
    (by decide) (by decide) (reg' f g S (Subset.refl S) m)
    (mul_ne_zero (pow_ne_zero _ a.hn) zero) cap (fun i hi => fixed_divisor (m i hi) (a.eq i hi))
  exact u.trans (Nat.pow_le_pow_right (by have := b.large; omega) (by decide))

end PairBound.Twins
