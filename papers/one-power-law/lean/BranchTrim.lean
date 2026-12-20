import BranchCompare

/-! Remove the large-prime tail and initial segment to compare the actual
counting functions. The two predicates need only agree on finite obstructions. -/
namespace ShiftGap.Branch
open Finset Real
noncomputable section
open scoped Classical

def Family (F : Test) (v : Prop) :=
  (∀ n, Odd n → F n → Fails n) ∧ (∀ n, Odd n → Obstruction n → (F n ↔ v))

theorem family_all : Family UniversalFailure True :=
  ⟨fun _ _ h e _ => h e,fun _ _ ob => iff_true_intro (obs_failure ob)⟩

theorem family_pos : Family Fails True :=
  ⟨fun _ _ h => h,fun _ _ ob => iff_true_intro (fun e _ => obs_failure ob e)⟩

theorem family_obstruction : Family Obstruction True :=
  ⟨fun _ _ ob e _ => obs_failure ob e,fun _ _ ob => iff_true_intro ob⟩

theorem family_residual : Family Residual False :=
  ⟨fun _ _ h => h.2.1,fun _ _ ob => iff_false_intro (fun h => h.2.2 ob)⟩

theorem family_empty : Family (fun _ => False) False :=
  ⟨fun _ _ h => False.elim h,fun _ _ _ => Iff.rfl⟩

variable {T B L X Y : ℕ} {v : Prop} {F G : Test}

theorem ok_limited {n : ℕ} (lim : limited B n) :
    Obstruction n ∧ SmallFailures 1 L B n := by
  obtain ⟨s,hs,co⟩ := lim
  refine ⟨⟨s,fun q hq => (hs q hq).1,co⟩,?_⟩
  intro i _
  obtain ⟨q,hq,hit⟩ := co (1+i)
  exact ⟨q,(hs q hq).2,(hs q hq).1,hit⟩

def trimmed (L : ℕ) (hF : Family F v) (size : (B*T)^2 ≤ X) : Sample T B L v where
  X := X
  F n := F n ∧ SmallFailures 1 L B n
  size := size
  force _ _ _ h := h.2
  agree n _ odd lim := by
    obtain ⟨ob,ok⟩ := ok_limited (L:=L) lim
    exact (and_iff_left ok).trans (hF.2 n odd ob)

def rate (F : Test) (X : ℕ) := freq X (oddsOnly F)
def tailCost (L B X : ℕ) : ℝ := (2:ℝ)^L/X + (L:ℝ)/B

theorem drop_card (L : ℕ) (hB : 0 < B) (hF : Family F v) {D : Finset ℕ}
    (h : ∀ n ∈ D, n ≤ X ∧ Odd n ∧ F n ∧ ¬SmallFailures 1 L B n) :
    (D.card:ℝ) ≤ 2^L + X*((L:ℝ)/B) := by
  let A := D.filter (fun n => 2^L < n)
  let I := D.filter (fun n => ¬2^L < n)
  have sub : A ⊆ D := filter_subset ..
  have sm : I ⊆ Ioc 0 (2^L) := by
    intro n hn
    obtain ⟨hd,le⟩ := mem_filter.mp hn
    obtain ⟨i,hi⟩ := (h n hd).2.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have card : I.card ≤ 2^L := by simpa using card_le_card sm
  have bad : ∀ n ∈ A, BadBlock 1 L n := by
    intro n hn i hi
    have lt : 2^(1+i) < n := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (by omega : 1+i ≤ L)) (mem_filter.mp hn).2
    obtain ⟨_,odd,hf,_⟩ := h n (sub hn)
    exact ⟨lt,hF.1 n odd hf _ (by omega) lt⟩
  have big := largePart (X:=X) (A:=A) (by decide) hB
    (fun n hn => (h n (sub hn)).1) (fun n hn => (h n (sub hn)).2.1)
    bad (fun n hn => (h n (sub hn)).2.2.2)
  have splitD : D.card = A.card + I.card := (card_filter_add_card_filter_not ..).symm
  rw [splitD,Nat.cast_add,add_comm]
  exact add_le_add (by exact_mod_cast card) big

theorem drop_bound (L : ℕ) (hB : 0 < B) (hT : 0 < T) (hF : Family F v)
    (size : (B*T)^2 ≤ X) :
    let z := rate F X - rate (trimmed L hF size).F X
    0 ≤ z ∧ z ≤ tailCost L B X := by
  dsimp only
  have hX : 0 < (X:ℝ) := by exact_mod_cast x_pos (trimmed L hF size) hB hT
  let S := (Ioc 0 X).filter (oddsOnly F)
  let D := S.filter (fun n => ¬SmallFailures 1 L B n)
  have sub (n : ℕ) (hn : n ∈ D) : n ≤ X ∧ Odd n ∧ F n ∧ ¬SmallFailures 1 L B n := by
    obtain ⟨mem,miss⟩ := mem_filter.mp hn
    obtain ⟨rng,o,f⟩ := mem_filter.mp mem
    exact ⟨(mem_Ioc.mp rng).2,o,f,miss⟩
  have eq : S.filter (SmallFailures 1 L B) =
      (Ioc 0 X).filter (oddsOnly (trimmed L hF size).F) := by
    ext n
    constructor
    · intro hn
      obtain ⟨mem,ok⟩ := mem_filter.mp hn
      obtain ⟨rng,o,f⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨rng,o,f,ok⟩
    intro hn
    obtain ⟨rng,o,f,ok⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨rng,o,f⟩,ok⟩
  have add : ((Ioc 0 X).filter (oddsOnly (trimmed L hF size).F)).card + D.card = S.card := by
    rw [← eq]; exact card_filter_add_card_filter_not ..
  have splitF : rate F X - rate (trimmed L hF size).F X = D.card / (X:ℝ) := by
    rw [rate,rate,freq,freq,← sub_div]
    congr 1
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,← Nat.cast_add]
    exact_mod_cast add.symm
  rw [splitF,tailCost]
  constructor
  · positivity
  · rw [div_le_iff₀ hX,add_mul,div_mul_cancel₀ _ hX.ne',mul_comm _ (X:ℝ)]
    exact drop_card L hB hF sub

theorem compare_rates (hB : 0 < B) (hT : 1 < T) (hr : GapRule T B L)
    (hF : Family F v) (hG : Family G v) (x : (B*T)^2 ≤ X) (y : (B*T)^2 ≤ Y) :
    |rate F X - rate G Y| ≤ 2/√(T:ℝ) + max (tailCost L B X) (tailCost L B Y) := by
  let A := trimmed L hF x
  let C := trimmed L hG y
  have h : |rate A.F X - rate C.F Y| ≤ 2/√(T:ℝ) := compare A C hB hT hr
  have hx : 0 ≤ rate F X - rate A.F X ∧ rate F X - rate A.F X ≤ tailCost L B X :=
    drop_bound L hB (by omega) hF x
  have hy : 0 ≤ rate G Y - rate C.F Y ∧ rate G Y - rate C.F Y ≤ tailCost L B Y :=
    drop_bound L hB (by omega) hG y
  rw [abs_le] at h ⊢
  constructor <;> linarith [le_max_left (tailCost L B X) (tailCost L B Y),
    le_max_right (tailCost L B X) (tailCost L B Y)]

/-- A fully explicit version with a freely chosen stopping threshold. -/
theorem residual_rate (hB : 0 < B) (hT : 1 < T) (hr : GapRule T B L)
    (x : (B*T)^2 ≤ X) :
    rate Residual X ≤ 2/√(T:ℝ) + tailCost L B X := by
  have le := compare_rates hB hT hr family_residual family_empty x x
  have empty : rate (fun _ => False) X = 0 := by simp [rate,oddsOnly,freq,count]
  rw [empty,sub_zero,max_self] at le
  exact (le_abs_self _).trans le

end
end ShiftGap.Branch
