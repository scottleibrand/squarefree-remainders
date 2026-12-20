import TwinSetup

/-! Positive solutions in the full box, including all common factors. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w : ℕ}

structure Volume (X : ℕ) (x : Point) : Prop where
  up : 0 < x.u
  vp : 0 < x.v
  sp : 0 < x.s
  rp : 0 < x.r
  left : x.u.natAbs^2*x.s.natAbs ≤ X
  right : x.v.natAbs^2*x.r.natAbs ≤ X

variable {x y : Point}

lemma parts {a b : ℤ} (ap : 0 < a) (bp : 0 < b) (ab : a.natAbs^2*b.natAbs ≤ X) :
    a.natAbs^2 ≤ X ∧ a.natAbs ≤ X ∧ b.natAbs ≤ X := by
  have u := Int.natAbs_pos.mpr ap.ne'
  have v := Int.natAbs_pos.mpr bp.ne'
  have e := (Nat.le_mul_of_pos_right _ v).trans ab
  exact ⟨e,(Nat.le_self_pow (by decide : 2 ≠ 0) a.natAbs).trans e,
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < a.natAbs^2)).trans ab⟩

lemma Volume.u (v : Volume X x) : x.u.natAbs^2 ≤ X ∧ x.u.natAbs ≤ X ∧
    x.s.natAbs ≤ X := parts v.up v.sp v.left
lemma Volume.v (v : Volume X x) : x.v.natAbs^2 ≤ X ∧ x.v.natAbs ≤ X ∧
    x.r.natAbs ≤ X := parts v.vp v.rp v.right

lemma Volume.diff (a : Volume X x) (b : Volume X y) :
    (wedge (xy x) (xy y)).natAbs ≤ 2*X^2 := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,sq]
  exact Nat.add_le_add (Nat.mul_le_mul a.v.2.1 b.u.2.1) (Nat.mul_le_mul a.u.2.1 b.v.2.1)

lemma Volume.rows (a : Volume X x) :
    (∀ i, (row4 x i).natAbs ≤ X^3) ∧ (∀ i, (row6 x i).natAbs ≤ X^3) := by
  have u := a.u.2.1
  have v := a.v.2.1
  have s := a.u.2.2
  have r := a.v.2.2
  have e : X^2 ≤ X^3 := Nat.pow_le_pow_right
    ((Int.natAbs_pos.mpr a.up.ne').trans_le u) (by decide)
  constructor
  · intro i
    apply le_trans _ e
    fin_cases i <;> simp [row4,Int.natAbs_mul,sq] <;> gcongr
  intro i
  rw [pow_succ X 2,sq]
  fin_cases i <;> simp [row6,Int.natAbs_mul,sq] <;> gcongr

lemma Volume.coords (a : Volume (R^(42*k)) x) :
    x.u.natAbs ≤ R^(21*k) ∧ x.v.natAbs ≤ R^(21*k) := by
  have c : R^(42*k) = (R^(21*k))^2 := by rw [← pow_mul];congr 1;omega
  exact ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (a.u.1.trans_eq c),
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (a.v.1.trans_eq c)⟩

lemma make_data (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R)
    (eq : ∀ i ∈ S, eqn false (p i) = h) (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (inj : Set.InjOn (xy ∘ p) ↑S) :
    Data p S R (bits k j) (R^(4200*k)) ((R^(42*k))^3) h := by
  refine ⟨⟨fun i hi => (vol i hi).vp,
    fun i hi a ha => ((vol i hi).diff (vol a ha)).trans_lt w.wedge,inj⟩,
    hn,hr,eq,fun i hi => (vol i hi).sp,fun i hi => (vol i hi).rp,?_,
    fun i hi => (vol i hi).rows.1,fun i hi => (vol i hi).rows.2⟩
  intro i hi
  have kp := w.kp
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul hr (vol i hi).u.2.2).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right w.pos (by omega)

end PairBound.Twins
