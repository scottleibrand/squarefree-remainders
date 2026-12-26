import TerminalBill

/-! For each sufficiently large fixed number of omissions, the prediction
is accurate outside the same kind of power-saving exceptional set. -/
namespace Terminal
open Finset Filter BinaryLayer Spread Representation TerminalStatement
open PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {B T j m h r k n : ℕ} {δ η : ℝ}

lemma ratio {S X Y V W : ℝ} (wp : 0 < W) (trim : 0 ≤ V-W ∧ V-W ≤ η*V)
    (cut : 0 ≤ S-X ∧ S-X ≤ η*V) (le : 0 ≤ Y ∧ Y ≤ W)
    (approx : |X-Y| ≤ η*V) : 0 < V ∧ |S/V-Y/W| ≤ 3*η := by
  have wv := sub_nonneg.mp trim.1
  have vp := wp.trans_le wv
  have a := PowerCounts.denominator vp wp wv le.1 le.2 trim.2
  have b : |S/V-Y/V| ≤ 2*η := by
    rw [← sub_div,abs_div,abs_of_pos vp,div_le_iff₀ vp,abs_le]
    rw [abs_le] at approx
    constructor <;> linarith only [approx,cut]
  exact ⟨vp,(abs_sub_le _ _ _).trans ((add_le_add b a).trans_eq (by ring))⟩

lemma group_estimate (cy : cycle B T) (dp : 0 < δ) (eq : h = k+(m+1)+2)
    (odd : Odd n) (ht : Nat.log 2 n = h) (ok : controlled B T h m δ)
    (few : ¬PlusRow.rare B δ δ m n)
    (cap : ((k+(m+1)).choose (m+1):ℝ) ≤ η*size (viable h k n))
    (budget : 31*δ*(((m+1)+2).choose (m+1):ℝ) ≤ η) :
    0 < D k n ∧ |fraction k n - reverse B T h (m+1) n| ≤ 3*η := by
  let j := m+1
  have low : 2^h ≤ n := by rw [← ht];exact Nat.pow_log_le_self 2 odd.pos.ne'
  have p := nonzero h j n low (by unfold j;omega)
  have c := charge cy dp eq odd ht ok few
  have b := weight_sum (n:=n) eq
  have d := cut (F:=good h k n) (filter_subset ..) (by omega : k+(m+1) ≤ h)
  rw [← show h-2=k+(m+1) by omega,← active,show h-2=k+(m+1) by omega] at d
  have g : 0 ≤ ∑ s ∈ ends h n, contribution B T h j n s :=
    sum_nonneg fun s _ => (bounded cy h j n s).1
  have l : (∑ s ∈ ends h n, contribution B T h j n s) ≤ mass h j n :=
    sum_le_sum fun s _ => (bounded cy h j n s).2
  have lim := ratio p ⟨b.1,b.2.trans cap⟩ ⟨d.1,d.2.trans cap⟩ ⟨g,l⟩
    (c.trans (mul_le_mul_of_nonneg_right budget (size_nonneg _)))
  rw [fraction,Buffer.possible odd,same,LayerStatement.wins_eq,H,ht]
  exact ⟨Nat.cast_pos (α:=ℝ) |>.mp lim.1,lim.2⟩

def fixed_error (B T m : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k : ℕ, H n = k+(m+1)+2 ∧
    (D k n = 0 ∨ η < |fraction k n - reverse B T (H n) (m+1) n|)

theorem fixed_law : ∃ R : ℕ, ∀ m ≥ R, ∀ η : ℝ, 0 < η → ∃ B₀ : ℕ,
    ∀ B ≥ B₀, ∀ T, cycle B T → negligible (fixed_error B T m η) := by
  obtain ⟨r,_,tail⟩ := tails
  refine ⟨r,?_⟩
  intro m large η ep
  let Z : ℝ := ((m+1)+2).choose (m+1)
  have zp : 0 < Z := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let δ := (η/3)/(31*Z)
  have dp : 0 < δ := by unfold δ;positivity
  have budget : 31*δ*Z ≤ η/3 := by unfold δ;apply le_of_eq;field_simp
  obtain ⟨B₀,t⟩ := tail δ dp
  refine ⟨B₀,?_⟩
  intro B ge T cy
  obtain ⟨N,all⟩ := eventually_atTop.mp ((uniform_rows cy dp (t B ge) large).and
    (tiny (show 0 < η/3 by positivity) (m+1)))
  have bad := PlusRow.sparse dp dp B m
  refine PowerCounts.combine (N:=2^N) bad bad ?_
  rintro n big ⟨odd,k,eq,err⟩
  by_cases e : PlusRow.rare B δ δ m n
  · exact Or.inl e
  have u := all (H n) (Nat.le_log_of_pow_le (by decide) big)
  obtain ⟨nonzero,le⟩ := group_estimate cy dp eq odd rfl u.1 e
    (u.2 k n eq (Nat.pow_log_le_self 2 odd.pos.ne')) budget
  exact False.elim (err.elim nonzero.ne' (not_lt.mpr (by linarith only [le])))

#print axioms fixed_law
end
end Terminal
