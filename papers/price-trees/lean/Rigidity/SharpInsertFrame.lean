import Rigidity.SharpInsertGain
namespace Rigidity
open Finset Real SharpBeta
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}
variable {c : Prices k} {T : SplitSet k} {u : Slot k} {x : BitColumn k}


def sharpBefore (τ : Equiv.Perm (Slot k)) (w : Slot k) := lowerPrefix τ (τ w).val

@[simp] theorem sharpBefore_mem : u ∈ sharpBefore τ w ↔ τ u < τ w := lowerPrefix_mem

structure SharpFrame (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A : SplitSet k) (w : Slot k) (c : Prices k) : Prop where
  size : 2 ≤ k
  rows : canonicalRows L
  pos : ∀ i, 0 < p i
  weak : ∀ i j, splitAncestor L i j → p i ≤ p j
  order : lowerOrder L τ
  sorted : ∀ i j, p i < p j → τ i < τ j
  ideal : lowerIdeal L A
  join : lowerIdeal L (insert w A)
  new : w ∉ A
  track : SharpTrack L p τ A (sharpBefore τ w) c

theorem sharp_frame (hk : 2 ≤ k) (hc : canonicalRows L) (hp : ∀ i, 0 < p i)
    (hf : ∀ i j, splitAncestor L i j → p i ≤ p j)
    (ha : lowerIdeal L A) (hb : lowerIdeal L (insert w A)) (hw : w ∉ A) :
    ∃ τ c, SharpFrame L p τ A w c := by
  obtain ⟨τ,ho,hs⟩ := sharp_sort hf
  obtain ⟨c,hc'⟩ := SharpTrack.exists L p τ A (τ w).isLt.le
  exact ⟨τ,c,hk,hc,hp,hf,ho,hs,ha,hb,hw,hc'⟩

theorem sharp_frame_cone (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L A) (hb : lowerIdeal L (insert w A)) (hw : w ∉ A) :
    ∃ τ c, SharpFrame L p τ A w c :=
  sharp_frame hk hc hp.1 (fun i j e => by linarith [hp.1 i,hp.2 i j e]) ha hb hw

namespace SharpFrame
variable (f : SharpFrame L p τ A w c)
include f

theorem old :
    SharpState L p τ A (sharpBefore τ w) c :=
  f.track.state f.size f.rows f.order f.pos f.ideal (fun _ _ => rfl) (fun _ _ => Iff.rfl)

theorem step (hq : ∀ i, 0 < q i) (he : ∀ i, i ≠ w → p i = q i) :
    SharpState L q τ (insert w A) (insert w (sharpBefore τ w)) (exchUpdate L q w c) := by
  have h (i) (hi : i ∈ sharpBefore τ w) : i ≠ w := τ.injective.ne_iff.mp (sharpBefore_mem.mp hi).ne
  have hh := f.track.state f.size f.rows f.order hq f.join (fun i hi => he _ (h i hi))
    (fun i hi => by simp [h i hi])
  exact hh.step f.size f.rows hq f.join f.order
    (fun i j e hj => sharpBefore_mem.mpr (lt_trans e (sharpBefore_mem.mp hj)))
    (by simp) (fun _ => sharpBefore_mem.mpr) (mem_insert_self _ _)

theorem sub {μ : BitColumn k → ℝ} (q : Prices k) (hμ : μ ∈ probVectors (BitColumn k)) :
    exchSubValue L q τ (insert w A) (insert w A \ insert w (sharpBefore τ w))
        (exchUpdate L q w c) μ - (∑ i ∈ insert w A, q i) =
      sharpNew L q τ A (A \ sharpBefore τ w) c w μ := by
  have he : insert w A \ insert w (sharpBefore τ w) = A \ sharpBefore τ w := by
    have := f.new
    ext i; simp only [mem_insert,mem_sdiff]; grind
  rw [he]
  exact sharp_sub f.ideal sdiff_subset f.new (f.old.supp _ (by simp)) hμ

theorem le (hq : ∀ i, 0 < q i) (he : ∀ i, i ≠ w → p i = q i)
    {μ : BitColumn k → ℝ} (hμ : μ ∈ probVectors (BitColumn k)) :
    sharpNew L q τ A (A \ sharpBefore τ w) c w μ ≤ lowerSurplus L (insert w A) q := by
  rw [←f.sub q hμ]
  exact sub_le_sub_right ((f.step hq he).upper _ hμ) _

theorem witness :
    ∃ μ ∈ probVectors (BitColumn k),
      lowerSurplus L (insert w A) p ≤ sharpNew L p τ A (A \ sharpBefore τ w) c w μ := by
  obtain ⟨μ,hμ,hle⟩ := (f.step f.pos (fun _ _ => rfl)).witness f.sorted
  exact ⟨μ,hμ,by rw [←f.sub p hμ]; exact sub_le_sub_right hle _⟩

theorem gain_nonneg (h : ∀ x, 0 ≤ sharpGain (p w) (sharpAdv L p (A \ sharpBefore τ w) c w x)) :
    lowerSurplus L A p ≤ lowerSurplus L (insert w A) p := by
  obtain ⟨μ,hμ,hl⟩ := f.old.witness f.sorted
  exact le_trans ((sub_le_sub_right hl _).trans (le_add_of_nonneg_right
    (sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (h x)))) (f.le f.pos (fun _ _ => rfl) hμ)

theorem gain_pos (h : ∀ x, 0 < sharpGain (p w) (sharpAdv L p (A \ sharpBefore τ w) c w x)) :
    lowerSurplus L A p < lowerSurplus L (insert w A) p := by
  obtain ⟨μ,hμ,hl⟩ := f.old.witness f.sorted
  have hw := f.le f.pos (fun _ _ => rfl) hμ
  obtain ⟨x,hx⟩ : ∃ x, 0 < μ x := by
    by_contra! h0
    exact not_le_of_gt zero_lt_one (hμ.2.symm.trans_le (sum_nonpos fun i _ => h0 i))
  have hh : 0 < ∑ y, μ y * sharpGain (p w) (sharpAdv L p (A \ sharpBefore τ w) c w y) :=
    sum_pos' (fun y _ => mul_nonneg (hμ.1 y) (h y).le) ⟨x,mem_univ _,mul_pos hx (h x)⟩
  exact lt_of_lt_of_le (lt_add_of_le_of_pos (sub_le_sub_right hl _) hh) hw

theorem gain_neg (h : ∀ x, sharpGain (p w) (sharpAdv L p (A \ sharpBefore τ w) c w x) < 0) :
    lowerSurplus L (insert w A) p < lowerSurplus L A p := by
  obtain ⟨μ,hμ,hl⟩ := f.witness
  obtain ⟨x,hx⟩ : ∃ x, 0 < μ x := by
    by_contra! h0
    exact not_le_of_gt zero_lt_one (hμ.2.symm.trans_le (sum_nonpos fun i _ => h0 i))
  have hh : (∑ y, μ y * sharpGain (p w) (sharpAdv L p (A \ sharpBefore τ w) c w y)) < 0 :=
    sum_neg' (fun y _ => mul_nonpos_of_nonneg_of_nonpos (hμ.1 y) (h y).le)
      ⟨x,mem_univ _,mul_neg_of_pos_of_neg hx (h x)⟩
  exact lt_of_le_of_lt hl ((add_lt_of_neg_right _ hh).trans_le (sub_le_sub_right (f.old.upper _ hμ) _))

end SharpFrame

end
end Rigidity
