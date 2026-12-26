import PowerScale

/-! Ordered sampling without replacement. We use ordinary lists throughout,
so both the old law and the new estimates count the same representations. -/
namespace PowerCounts
open Finset Spread Representation
open scoped Classical
noncomputable section
variable {H k r j n : ℕ} {u : List ℕ}

def draws (H k : ℕ) := (tuples H k).filter List.Nodup
def volume (H k : ℕ) : ℝ := (H.descFactorial k:ℝ)

lemma draw_mem : u ∈ draws H k ↔ u ∈ tuples H k ∧ u.Nodup := mem_filter

lemma append_sum (H r j : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ tuples H (r+j), f w =
    ∑ u ∈ tuples H r, ∑ v ∈ tuples H j, f (u++v) := by
  induction r generalizing f with
  | zero => simp [tuples]
  | succ r ih =>
    rw [Nat.succ_add,tuples_sum,tuples_sum H r]
    exact sum_congr rfl fun i _ => ih (fun t => f ((1+i)::t))

lemma new_choices (h : u ∈ tuples H k) (nd : u.Nodup) :
    ((range H).filter (fun i => 1+i ∉ u)).card = H-k := by
  let s := (range H).filter (fun i => 1+i ∈ u)
  have eq : s.image (fun i => 1+i) = u.toFinset := by
    ext e
    rw [List.mem_toFinset,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    intro he
    obtain ⟨pos,le⟩ := (mem_tuples.mp h).2 e he
    have same : 1+(e-1) = e := by omega
    exact ⟨e-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [same]⟩,same⟩
  have c := congrArg Finset.card eq
  rw [card_image_of_injOn (show Set.InjOn (fun i : ℕ => 1+i) s from
    fun _ _ _ _ eq => Nat.add_left_cancel eq),List.toFinset_card_of_nodup nd,
    (mem_tuples.mp h).1] at c
  have part := card_filter_add_card_filter_not (s:=range H) (fun i => 1+i ∈ u)
  rw [card_range] at part
  unfold s at c
  omega

lemma draw_size (H k : ℕ) : size (draws H k) = volume H k := by
  induction k with
  | zero => rw [draws,← flag_sum,tuples,sum_singleton,yes (by simp)];simp [volume]
  | succ k ih =>
    rw [draws,← flag_sum,tuples_sum,sum_comm]
    have row (w) (hw : w ∈ tuples H k) :
        ∑ i ∈ range H, flag (((1+i)::w).Nodup) = ((H-k:ℕ):ℝ) * flag w.Nodup := by
      by_cases nd : w.Nodup
      · simp only [List.nodup_cons,nd,and_true,yes,mul_one]
        rw [flag_sum,size,new_choices hw nd]
      simp [nd]
    rw [sum_congr rfl row,← mul_sum,flag_sum]
    change _ * size (draws H k) = _
    rw [ih,volume,volume,Nat.descFactorial_succ,Nat.cast_mul]

lemma split_total (H r j : ℕ) (P : List ℕ → Prop)
    (ok : ∀ w, P w → w.Nodup) :
    total H (r+j) P = ∑ u ∈ draws H r, ∑ v ∈ tuples H j, flag (P (u++v)) := by
  rw [total,append_sum]
  symm
  apply sum_subset (filter_subset ..)
  intro u hu bad
  apply sum_eq_zero
  intro v _
  apply no
  intro h
  exact bad (mem_filter.mpr ⟨hu,(List.nodup_append.mp (ok _ h)).1⟩)

lemma split_nodup (H r j : ℕ) :
    (∑ u ∈ draws H r, ∑ v ∈ tuples H j, flag ((u++v).Nodup)) = volume H (r+j) := by
  rw [← split_total H r j List.Nodup (fun _ => id),total,flag_sum]
  exact draw_size H _

lemma volume_pos (le : k ≤ H) : 0 < volume H k := by
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le)

lemma volume_nonneg (H k : ℕ) : 0 ≤ volume H k := Nat.cast_nonneg _

lemma volume_le (H k : ℕ) : volume H k ≤ (H:ℝ)^k := by
  unfold volume
  exact_mod_cast Nat.descFactorial_le_pow H k

#print axioms draw_size
end
end PowerCounts
