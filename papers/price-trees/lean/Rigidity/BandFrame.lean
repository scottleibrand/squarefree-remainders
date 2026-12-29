import Rigidity.WholeData

/-! Geometric cells for fixed finite flags. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {b Q τ δ α C D : ℝ}

def bandTail (F : EntropyFlag k r) (b : ℝ) (i : Fin (r+1)) :=
  if h : i.val < r then F.time ⟨i.val+1,by omega⟩ else b

def floorBand (F : EntropyFlag k r) (b Q : ℝ) (i : Fin (r+1)) :=
  ⌊bandTail F b i * Q⌋₊ + 1

def roofBand (F : EntropyFlag k r) (Q : ℝ) (J G j : ℕ) (i : Fin (r+1)) :=
  ⌊F.time i * Q⌋₊ - (J-j)*G

def nextRoof (H : Fin (r+1) → ℕ) (i : Fin (r+1)) :=
  if h : i.val < r then H ⟨i.val+1,by omega⟩ else 0

structure BandFrame (F : EntropyFlag k r) (b Q τ : ℝ)
    (l H : Fin (r+1) → ℕ) : Prop where
  lower : ∀ i, b*Q < l i
  upper : ∀ i, (H i:ℝ) ≤ Q
  sep : ∀ i, nextRoof H i ≤ l i
  cost : ∀ i, (H i:ℝ) - nextRoof H i ≤ Q * stageCost F b i + 1
  wide : ∀ i, l i + (k-1) < H i
  slack : ∀ i, (1-τ/2)*Q*stageLength F b i ≤ (H i:ℝ) - l i - ((k-1:ℕ):ℝ)
  anti : Antitone H


theorem frame_exists (hb : 0 < b) (he : b < F.time (Fin.last r)) (hf : F.time 0 < 1)
    (hq : 0 < Q) (hu : τ < 1) (J G : ℕ)
    (hsize : ∀ i, ((J*G:ℕ):ℝ) + (k:ℝ) + 3 ≤ (τ/2)*Q*stageLength F b i)
    (j : ℕ) : BandFrame F b Q τ (floorBand F b Q) (roofBand F Q J G j) := by
  have tail (i) : b ≤ bandTail F b i := by
    unfold bandTail
    split
    · exact he.le.trans (F.descending.antitone (Fin.le_last _))
    · exact le_rfl
  have positive (i) : 0 < stageLength F b i := by
    unfold stageLength
    apply sub_pos.mpr
    split
    · exact F.descending (Fin.lt_def.mpr (Nat.lt_succ_self _))
    · exact he.trans_le (F.descending.antitone (Fin.le_last _))
  have top (i) := Nat.floor_le (mul_nonneg (F.timeRange i).1.le hq.le)
  have slack (i) : (1-τ/2)*Q*stageLength F b i ≤
      (roofBand F Q J G j i:ℝ) - floorBand F b Q i - ((k-1:ℕ):ℝ) := by
    have lower : F.time i * Q <
        (roofBand F Q J G j i:ℝ) + ((J*G:ℕ):ℝ) + 1 := by
      apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
      apply add_le_add_left
      exact_mod_cast (show ⌊F.time i * Q⌋₊ ≤ roofBand F Q J G j i + J*G by
        unfold roofBand
        have := Nat.mul_le_mul_right G (Nat.sub_le J j)
        omega)
    have high := Nat.floor_le (mul_nonneg (hb.le.trans (tail i)) hq.le)
    have hk : ((k-1:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
    rw [floorBand,Nat.cast_add,Nat.cast_one]
    have eq : stageLength F b i = F.time i - bandTail F b i := rfl
    have hs := hsize i
    rw [eq] at hs ⊢
    linarith only [hs,lower,high,hk]
  have wide (i) : floorBand F b Q i + (k-1) < roofBand F Q J G j i := by
    have hp : 0 < (1-τ/2)*Q*stageLength F b i :=
      mul_pos (mul_pos (by linarith) hq) (positive i)
    have e := hp.trans_le (slack i)
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith
  have cast (i) : (roofBand F Q J G j i:ℝ) =
      (⌊F.time i * Q⌋₊:ℝ) - (((J-j)*G:ℕ):ℝ) := by
    have h := wide i
    unfold roofBand at *
    rw [Nat.cast_sub (by omega)]
  refine ⟨?_,?_,?_,?_,wide,slack,?_⟩
  · intro i
    rw [floorBand,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (tail i) hq.le).trans_lt (Nat.lt_floor_add_one _)
  · intro i
    rw [cast]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans ((top i).trans
      (mul_le_of_le_one_left hq.le ((F.descending.antitone (Fin.zero_le i)).trans hf.le)))
  · intro i
    unfold nextRoof floorBand bandTail
    split
    · exact (Nat.sub_le _ _).trans (Nat.le_succ _)
    · exact Nat.zero_le _
  · intro i
    unfold nextRoof stageCost stageLength reserve
    rw [cast]
    split
    next hi =>
      have hne : i ≠ Fin.last r := Fin.lt_last_iff_ne_last.mp hi
      simp only [cast,hne,ite_false,add_zero]
      linarith only [top i,Nat.lt_floor_add_one (F.time ⟨i.val+1,by omega⟩ * Q)]
    next hi =>
      have hl : i = Fin.last r := Fin.ext (by simp;omega)
      rw [ite_eq_left hl,Nat.cast_zero]
      linarith only [top i,Nat.cast_nonneg (α:=ℝ) ((J-j)*G)]
  · intro i u hiu
    exact Nat.sub_le_sub_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (F.descending.antitone hiu) hq.le)) _

theorem roof_step {J G j : ℕ} (hj : j < J)
    (h : BandFrame F b Q τ (floorBand F b Q) (roofBand F Q J G j)) (i) :
    roofBand F Q J G (j+1) i = roofBand F Q J G j i + G := by
  have hw := h.wide i
  unfold roofBand at *
  rw [show J-j = (J-(j+1))+1 by omega,Nat.succ_mul] at hw ⊢
  omega

end
end Rigidity
