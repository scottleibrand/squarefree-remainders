import Rigidity.Positions
import Rigidity.ModelChecks

/-! A single exceptional event for the number of selected integers and
every coordinate of every positive-mass marking. No independence of the
different coordinate tests is needed. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

private lemma harmonic_Icc (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Icc 1 m, (1:ℝ)/n) ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · simp [h]
    have hm' : 1 ≤ m := by omega
    have hp : (0:ℝ) < m := by exact_mod_cast hm'
    have hq : (0:ℝ) < m + 1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at hl
    have he : (m:ℝ) / (m + 1) - 1 = - (1/(m+1:ℝ)) := by field_simp; ring
    rw [he] at hl
    rw [sum_Icc_succ_top hm,Nat.cast_add,Nat.cast_one]
    linarith [ih hm']

theorem position_harmonic {D : ℝ} {S : Finset ℕ} (hD : 1 ≤ D) (hs : S ⊆ ambient D) :
    (∑ n ∈ S, (1:ℝ)/n) ≤ 1 + Real.log D := by
  have hm : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using hD)
  have hp : (0:ℝ) < ⌊D⌋₊ := by exact_mod_cast hm
  calc
    _ ≤ ∑ n ∈ ambient D, (1:ℝ)/n := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 1 + Real.log ⌊D⌋₊ := harmonic_Icc _ hm
    _ ≤ 1 + Real.log D := add_le_add_right (Real.log_le_log hp
      (Nat.floor_le (zero_le_one.trans hD))) _

private lemma position_expect {D : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D) (f : ℕ → ℝ) :
    (∑ A ∈ (ambient D).powerset, atomWeight (ambient D) A * ∑ n ∈ A ∩ S, f n) =
      ∑ n ∈ S, ((1:ℝ)/n) * f n := by
  calc
    _ = ∑ A ∈ (ambient D).powerset, ∑ n ∈ S,
        (if n ∈ A then atomWeight (ambient D) A else 0) * f n := by
      refine sum_congr rfl fun A _ => ?_
      rw [inter_comm,← sum_ite_mem,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_mul]
      have h := logProb_contains (singleton_subset_iff.mpr (hs hn))
      simp only [logProb,singleton_subset_iff,prod_singleton] at h
      rw [h]

private lemma position_markov {D : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    logProb D (fun A => ¬ (∑ n ∈ A ∩ S, f n) ≤ 1) ≤
      ∑ n ∈ S, ((1:ℝ)/n) * f n := by
  rw [← position_expect hs f,logProb]
  refine sum_le_sum fun A _ => ?_
  have ha := atomWeight_nonneg D A
  split
  next h => exact le_mul_of_one_le_right ha (lt_of_not_ge h).le
  next => exact mul_nonneg ha (sum_nonneg fun n _ => hf n)

/-- The selected weight of labels up to Y. A higher label contributes
nothing to the signed difference on a row on which its mark agrees. -/
private def boxCost (Y : ℝ) (n : ℕ) := if (n:ℝ) ≤ Y then n else 0

private lemma box_expect {D Y : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D)
    (hy : 0 ≤ Y) (N : ℕ) :
    ∑ n ∈ S, (1:ℝ)/n * ((boxCost Y n : ℝ)/N) ≤ Y/N := by
  let T := S.filter fun n : ℕ => (n:ℝ) ≤ Y
  have hT : T ⊆ Icc 1 ⌊Y⌋₊ := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hs h1)).1,Nat.le_floor h2⟩
  have hc := card_le_card hT
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' : (T.card : ℝ) ≤ Y := (Nat.cast_le.mpr hc).trans (Nat.floor_le hy)
  calc
    _ = ∑ n ∈ T, (1:ℝ)/N := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have hp : 0 < n := (mem_Icc.mp (hs hn)).1
      by_cases h : (n:ℝ) ≤ Y
      · simp only [boxCost,h,ite_true,← mul_div_assoc]
        rw [one_div,inv_mul_cancel₀ (by exact_mod_cast hp.ne' : (n:ℝ) ≠ 0)]
      · simp [boxCost,h]
    _ = (T.card : ℝ) / N := by rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    _ ≤ Y/N := div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)


private lemma box_scale {k : ℕ} {δ : ℝ} (N : Fin (k-1) → ℕ) (Y : Fin (k-1) → ℝ)
    (hδ : 0 < δ) (hn : ∀ i, 0 < N i) (hc : ∀ i, 4 * (k:ℝ) * Y i ≤ δ * N i) :
    (∑ i, Y i / N i) ≤ δ/4 := by
  by_cases hk : k = 0
  · subst k
    simp
    positivity
  have hp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  calc
    _ ≤ ∑ _i : Fin (k-1), δ/(4*k) := by
      refine sum_le_sum fun i _ => ?_
      rw [div_le_div_iff₀ (by exact_mod_cast hn i) (by positivity),mul_comm]
      exact hc i
    _ = ((k-1:ℕ):ℝ)*(δ/(4*k)) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (k:ℝ) * (δ/(4*k)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    _ = δ/4 := by field_simp

private def boxFee {k : ℕ} (N : Fin (k-1) → ℕ) (Y : Fin (k-1) → ℝ) (W : ℝ) (n : ℕ) :=
  1/W + ∑ i, (boxCost (Y i) n : ℝ) / N i

private lemma box_mean {k : ℕ} {D δ W : ℝ} {S : Finset ℕ} (hs : S ⊆ ambient D)
    (N : Fin (k-1) → ℕ) (Y : Fin (k-1) → ℝ)
    (hδ : 0 < δ) (hw : 0 < W) (hn : ∀ i, 0 < N i) (hy : ∀ i, 0 ≤ Y i)
    (hc : ∀ i, 4 * (k:ℝ) * Y i ≤ δ * N i) (hcut : ∑ n ∈ S, (1:ℝ)/n ≤ (δ/4)*W) :
    logProb D (fun A => ¬ (∑ n ∈ A ∩ S, boxFee N Y W n) ≤ 1) ≤ δ/2 := by
  refine (position_markov hs _ (by intro n; unfold boxFee; positivity)).trans ?_
  simp only [boxFee,mul_add,mul_sum,sum_add_distrib]
  rw [← sum_mul,sum_comm (s := S) (t := univ)]
  have h1 : (∑ n ∈ S, (1:ℝ)/n) * (1/W) ≤ δ/4 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hw]
    exact hcut
  have h2 := (sum_le_sum (s := univ) fun i _ => box_expect hs (hy i) (N i)).trans
    (box_scale N Y hδ hn hc)
  exact (add_le_add h1 h2).trans (by linarith)


private lemma box_size {k : ℕ} {B : Finset ℕ} {W : ℝ} (N : Fin (k-1) → ℕ)
    (Y : Fin (k-1) → ℝ) (hw : 0 < W) (hn : ∀ i, 0 < N i)
    (hg : (∑ n ∈ B, boxFee N Y W n) ≤ 1) :
    (B.card : ℝ) ≤ W ∧ ∀ i, (∑ n ∈ B, boxCost (Y i) n) ≤ N i := by
  constructor
  · have h : ∑ _n ∈ B, (1:ℝ)/W ≤ 1 := by
      refine le_trans (sum_le_sum ?_) hg
      intro n _
      unfold boxFee
      exact le_add_of_nonneg_right (by positivity)
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_one hw] at h
    exact h
  intro i
  have h : ∑ n ∈ B, (boxCost (Y i) n : ℝ)/N i ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hg
    intro n _
    unfold boxFee
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact single_le_sum (f := fun j => (boxCost (Y j) n : ℝ)/N j)
      (fun _ _ => by positivity) (mem_univ i)
  simp only [div_eq_mul_inv] at h
  rw [← sum_mul,← div_eq_mul_inv,div_le_one (by exact_mod_cast hn i)] at h
  exact_mod_cast h

private lemma box_subset_le {k : ℕ} {B : Finset ℕ} (m : GridMarks k B) (a b : Fin k) (Y : ℝ)
    (h : ∀ i : ↥B, Y < (i.val:ℝ) → m i a = m i b) :
    (∑ n ∈ markedSubset B m a, n) ≤ (∑ n ∈ markedSubset B m b, n) +
      ∑ n ∈ B, boxCost Y n := by
  unfold markedSubset
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  simp only [hn,dite_true,boxCost]
  by_cases he : (n:ℝ) ≤ Y
  · simp only [he,ite_true]
    split_ifs <;> omega
  · rw [h ⟨n,hn⟩ (lt_of_not_ge he)]
    omega


theorem position_box {k : ℕ} (L : SplitRows k) {μ : GridMarkLaw k} {D δ W : ℝ}
    {S : Finset ℕ} (hs : S ⊆ ambient D) (N : Fin (k-1) → ℕ) (Y : Fin (k-1) → ℝ)
    (hδ : 0 < δ) (hw : 0 < W) (hn : ∀ i, 0 < N i) (hy : ∀ i, 0 ≤ Y i)
    (hc : ∀ i, 4*(k:ℝ)*Y i ≤ δ*N i) (hcut : ∑ n ∈ S, (1:ℝ)/n ≤ (δ/4)*W)
    (hsup : ∀ i, ∀ n ∈ S, ∀ x, μ.mass n x ≠ 0 → (Y i < n → x (L.left i) = x (L.right i))) :
    ∃ G : Finset ℕ → Prop, logProb D (fun X => ¬ G (X ∩ S)) ≤ δ/2 ∧
      (∀ B ⊆ S, G B → ∀ x ∈ markedSupport L μ B, boundedBox N x) ∧
      ∀ B, G B → (B.card:ℝ) ≤ W := by
  refine ⟨fun B => (∑ n ∈ B, boxFee N Y W n) ≤ 1, box_mean hs N Y hδ hw hn hy hc hcut,
    ?_,fun _ hg => (box_size N Y hw hn hg).1⟩
  intro B hb hg x hx i
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  have he (p : ↥B) (hp : Y i < p.val) : m p (L.left i) = m p (L.right i) :=
    hsup i p.val (hb p.property) (m p) (prod_ne_zero_iff.mp (mem_filter.mp hm).2 p (mem_univ p)) hp
  have h1 := box_subset_le m _ _ _ he
  have h2 := box_subset_le m (L.right i) (L.left i) (Y i) (fun p hp => (he p hp).symm)
  have h3 := (box_size N Y hw hn hg).2 i
  unfold markedVector
  omega

end
end Rigidity
