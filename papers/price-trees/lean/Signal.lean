import Deepest

/-! Combine the quantitative interaction, its propagation and the
identification of the total row derivative. -/
namespace Ties
open Finset
noncomputable section
variable {p f : Word → ℝ} {C : State} {v i j : Word} {D N : ℕ} {l s : List Word}

structure PairAt (p : Word → ℝ) (v : Word) (D : ℕ) (i j : Word) : Prop where
  xi : i ∈ ball v D
  xj : j ∈ ball v D
  diff : i ≠ j
  price : p i = p j

namespace PairAt
variable (H : Growth p) (P : PairAt p v D i j)
include H P

theorem separate : ¬ i <+: j ∧ ¬ j <+: i := by
  exact ⟨fun e => (H.strict (earlier_iff.mpr ⟨e,P.diff⟩)).ne P.price,
    fun e => (H.strict (earlier_iff.mpr ⟨e,P.diff.symm⟩)).ne P.price.symm⟩

theorem shared (M : Meeting i i.length j) : OnPath i M.d v := by
  have hi := (ball_mem.mp P.xi).1
  have hj := (ball_mem.mp P.xj).1
  have a := P.separate H
  have e := earlier_iff.mpr ⟨hi,show v ≠ i by rintro rfl; exact a.1 hj⟩
  have b := earlier_iff.mpr ⟨hj,show v ≠ j by rintro rfl; exact a.2 hi⟩
  exact ⟨hi,(M.left_iff e).mp b⟩

theorem bands (Q : Safe p C) (f) (M : Meeting i i.length j) (k : Fin M.d) :
    (pathInput p f C j M.d).1/p i ∈ band ∧
    (pathInput p f C i M.d).1/p i + (part C i k.val M.d).1/p i ∈ band ∧
    (pathInput p f C j M.d).1/p i + (part C i k.val M.d).1/p i ∈ band := by
  refine ⟨P.price.symm ▸ Q.inputs H f j M.d,?_,?_⟩
  · have a := Q.inputs H f i k.val
    rw [known_input _ _ _ _ k.isLt.le M.left,Prod.fst_add,add_div] at a
    exact a
  · have a := Q.inputs H f j k.val
    rw [known_input _ _ _ _ k.isLt.le M.right,←part_before _ M le_rfl,Prod.fst_add,add_div] at a
    rw [P.price]
    exact a

theorem strength (M : Meeting i i.length j)
    (nd : l.Nodup) (prev : ∀ a, OnPath i M.d a → v <+: a → a ∈ l)
    (clean : ∀ a ∈ l, ¬i <+: a) (later : ∀ a ∈ s, ¬OnPath i M.d a)
    (low : #(cut v l.toFinset) ≤ N) (high : (branch v s).length ≤ N) :
    let f := bump p i
    let C := sweep p f 0 l
    let X := sweep p f (duo p f C i j) s
    let Y := sweep p f (duo p f C j i) s
    ∀ k : Fin M.d, contrast D N ≤ signal i M.d (p i) X Y k := by
  let f := bump p i
  let C := sweep p f 0 l
  have b : Safe p C := Safe.at_end H i l
  have u : Safe p (duo p f C i j) := (b.add H (bump_bounded H i) i).add H (bump_bounded H i) j
  obtain ⟨e₁,e₂⟩ := P.separate H
  have center := P.shared H M
  have eq := duo_same p f C H M e₁ e₂ P.price
  have out := duo_out p f C M e₁ e₂
  obtain ⟨n,hn,trans⟩ := carry H (bump_bounded H i) M.left center eq out u later (p i)
  have z : ∀ a, (C a).2 = 0 := zero_vel_run _ clean (fun _ => rfl)
  unfold f at trans
  rw [duo_signal p H M e₁ e₂ P.price z] at trans
  have sharedB := common_bound H (bump_bounded H i) M center P.xi nd prev low
  have X := b.inputs H f i M.d
  have t := P.bands H b f M
  let k₀ : Fin M.d := ⟨v.length,center.2⟩
  have result := tied_rows (by positivity : (0:ℝ)<1/(10*5^N*5^D)) sharedB X (t k₀).1
    (fun k => (t k).2.1) (fun k => (t k).2.2) trans
  intro _ _ _ _ k
  apply le_trans _ (result k)
  unfold contrast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.trans high)) (by positivity)

end PairAt
#print axioms PairAt.strength
end
end Ties
