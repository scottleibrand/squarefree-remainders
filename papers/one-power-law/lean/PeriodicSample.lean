import EnvelopeRate

/-! Finite square-divisibility events and their exact period averages. -/
namespace ShiftGap.Early
open Finset Real Branch Filter
open scoped Classical Topology
noncomputable section

def thru (L : ℕ) (s : Finset ℕ) (n : ℕ) := Odd n ∧ ∀ i < L, Blocks s n (1+i)
def D (s : Finset ℕ) := 2*modulus s
def exactRate (L : ℕ) (s : Finset ℕ) := freq (D s) (thru L s)

variable {s : Finset ℕ} {M : ℕ} {F : Test}

lemma D_pos (hs : Envelope.Good s) : 0 < D s := Nat.mul_pos (by decide) (mod_pos hs)

lemma congr {n m L : ℕ} (h : n ≡ m [MOD D s]) (hn : thru L s n) : thru L s m := by
  have eq := h.of_dvd (by exact dvd_mul_right 2 (modulus s) : 2 ∣ D s)
  refine ⟨Nat.odd_iff.mpr (Eq.trans eq.symm (Nat.odd_iff.mp hn.1)),?_⟩
  intro i hi
  obtain ⟨q,hq,hit⟩ := hn.2 i hi
  have div : q^2 ∣ D s :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p^2) hq) _
  exact ⟨q,hq,Nat.ModEq.trans hit (h.of_dvd div)⟩

def periodic (F : Test) (M : ℕ) := ∀ n, F (M+n) ↔ F n

lemma thru_period (L : ℕ) (s : Finset ℕ) : periodic (thru L s) (D s) := by
  intro n
  have h : D s+n ≡ n [MOD D s] := Nat.add_mod_left ..
  exact ⟨congr h,congr h.symm⟩

lemma add_count (hf : periodic F M) (X : ℕ) :
    count (M+X) F = count M F + count X F := by
  have eq (k : ℕ) : count k F = ∑ i ∈ range k, if F (1+i) then 1 else 0 := by
    rw [count_eq,sum_boole,Nat.cast_id]
  rw [eq,sum_range_add,eq,eq]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_left_comm 1 M,hf (1+i)]

lemma periodic_mul (hf : periodic F M) (k : ℕ) :
    count (k*M) F = k*count M F := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [Nat.succ_mul,Nat.add_comm,add_count hf,ih,Nat.succ_mul,Nat.add_comm]

lemma monotone (F : Test) {X Y : ℕ} (le : X ≤ Y) : count X F ≤ count Y F := by
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right le))

lemma unit {X : ℕ} (xp : 0 < X) (F : Test) : freq X F ≤ 1 := by
  have h : count X F ≤ X := by
    unfold count
    simpa using (card_filter_le (Ioc 0 X) F)
  exact (div_le_one (by positivity : 0 < (X:ℝ))).mpr (by exact_mod_cast h)

lemma discrepancy (hf : periodic F M) (mp : 0 < M) {X : ℕ} (xp : 0 < X) :
    |freq X F - freq M F| ≤ M/(X:ℝ) := by
  let k := X/M
  have small : k*M ≤ X := Nat.div_mul_le_self ..
  have big : X ≤ (k+1)*M := by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add mp).le
  have eq (a : ℕ) : (count (a*M) F:ℝ) = (a*M:ℕ)*freq M F := by
    rw [periodic_mul hf,freq,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have low : (count (k*M) F:ℝ) ≤ count X F := Nat.cast_le.mpr (monotone _ small)
  have hi : (count X F:ℝ) ≤ count ((k+1)*M) F := Nat.cast_le.mpr (monotone _ big)
  rw [eq] at low hi
  have lb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (freq_nn M F)
  have ub := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr big) (freq_nn M F)
  have spare := mul_le_mul_of_nonneg_left (unit mp F) (Nat.cast_nonneg (α:=ℝ) M)
  push_cast at low hi lb ub
  have x : 0 < (X:ℝ) := by positivity
  rw [le_div_iff₀ x,← abs_of_pos x,← abs_mul,sub_mul,
      show freq X F * X = (count X F:ℝ) from div_mul_cancel₀ _ x.ne',abs_le]
  constructor <;> linarith

lemma tendsto_period (hf : periodic F M) (mp : 0 < M) :
    Tendsto (fun X => freq X F) atTop (𝓝 (freq M F)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _
    (tendsto_natCast_atTop_atTop.const_div_atTop (M:ℝ))
  filter_upwards [eventually_gt_atTop 0] with X xp
  rw [Real.dist_eq]
  exact discrepancy hf mp xp

def rates (L : ℕ) := {x : ℝ | ∃ s, Envelope.Good s ∧ x = exactRate L s}
def α (L : ℕ) := sSup (rates L)
lemma some_rate (L : ℕ) : (rates L).Nonempty := ⟨_,∅,by simp [Envelope.Good],rfl⟩
lemma bound (L : ℕ) : (1:ℝ) ∈ upperBounds (rates L) := by
  rintro _ ⟨s,hs,rfl⟩
  exact unit (D_pos hs) _

lemma rate_le (L : ℕ) (hs : Envelope.Good s) : exactRate L s ≤ α L :=
  le_csSup ⟨_,bound L⟩ ⟨s,hs,rfl⟩

lemma at_most_one (L : ℕ) : α L ≤ 1 := csSup_le (some_rate L) (bound L)

end
end ShiftGap.Early
