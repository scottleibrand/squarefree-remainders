import PowerVolume

/-! Separate the prefix, whose only special property is that it has no repeats,
from a short suffix to which the original fixed-count theorem is applied. -/
namespace PowerCounts
open Finset Spread Representation
open scoped Classical
noncomputable section
variable {H r j n m : ℕ} {u v : List ℕ} {δ c : ℝ}

lemma prefix_small (hp : 2 ≤ H) (mem : u ∈ draws (H-2) r) :
    shift u < 2^(H-1) := by
  obtain ⟨t,nd⟩ := draw_mem.mp mem
  have sub : u.toFinset ⊆ range (H-1) := by
    intro e he
    have := ((mem_tuples.mp t).2 e (List.mem_toFinset.mp he)).2
    exact mem_range.mpr (by omega)
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 2^i) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [List.sum_toFinset _ nd,Nat.geomSum_eq (by decide),show 2-1=1 by decide,Nat.div_one] at bound
  have pos : 0 < (2:ℕ)^(H-1) := by positivity
  unfold shift
  omega

lemma residual (odd : Odd n) (eq : Nat.log 2 n = H) (hp : 2 ≤ H)
    (mem : u ∈ draws (H-2) r) :
    shift u < n ∧ Odd (n-shift u) ∧
      H-1 ≤ Nat.log 2 (n-shift u) ∧ Nat.log 2 (n-shift u) ≤ H := by
  have le := Nat.pow_log_le_self 2 odd.pos.ne'
  rw [eq,show H = (H-1)+1 by omega,pow_succ] at le
  have s := prefix_small hp mem
  have small : shift u < n := by omega
  exact ⟨small,Nat.Odd.sub_even small.le odd (size_shift (draw_mem.mp mem).1).2,
    Nat.le_log_of_pow_le (by decide) (by omega),
    (Nat.log_mono_right (Nat.sub_le ..)).trans_eq eq⟩

lemma total_shrink (le : Nat.log 2 m ≤ H) (j : ℕ) :
    total H j (represents m) = total (Nat.log 2 m) j (represents m) := by
  symm
  apply sum_subset (tuples_mono le j)
  intro w hw bad
  apply no
  intro h
  apply bad
  obtain ⟨len,positive⟩ := mem_tuples.mp hw
  refine mem_tuples.mpr ⟨len,fun e he => ⟨(positive e he).1,?_⟩⟩
  have p : 2^e ≤ shift w := List.le_sum_of_mem (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact Nat.le_log_of_pow_le (by decide) (p.trans h.2.1.le)

lemma residual_estimate (hp : 2 ≤ H) (lo : H-1 ≤ Nat.log 2 m) (hi : Nat.log 2 m ≤ H)
    (cap : (j:ℝ) ≤ δ*H) (ok : |actual j m - c| ≤ δ) (cp : 0 ≤ c) (cu : c ≤ 1) :
    |total H j (represents m) - c*(H:ℝ)^j| ≤ 2*δ*(H:ℝ)^j := by
  have lp : 0 < Nat.log 2 m := by omega
  have ok' := abs_le.mp ok
  rw [actual_eq] at ok'
  have dp : 0 ≤ δ := (abs_nonneg _).trans ok
  have d := (le_div_iff₀ (by positivity : (0:ℝ) < (Nat.log 2 m:ℝ)^j)).mp
    (le_sub_iff_add_le.mp ok'.1)
  have e := (div_le_iff₀ (by positivity : (0:ℝ) < (Nat.log 2 m:ℝ)^j)).mp
    (sub_le_iff_le_add.mp ok'.2)
  have trim : (H:ℝ)^j-(Nat.log 2 m:ℝ)^j ≤ δ*(H:ℝ)^j := by
    apply cutoff_cost (by omega)
    refine (mul_le_mul_of_nonneg_left (show (H:ℝ)-(Nat.log 2 m:ℝ) ≤ 1 from ?_)
      (Nat.cast_nonneg j)).trans (by simpa using cap)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show H ≤ 1+Nat.log 2 m by omega)
  have le : (Nat.log 2 m:ℝ)^j ≤ (H:ℝ)^j := by gcongr
  have dz := mul_nonneg dp (show (0:ℝ) ≤ (H:ℝ)^j by positivity)
  have gap := sub_nonneg.mpr le
  rw [total_shrink hi,abs_le]
  constructor <;> linarith only [d,e,trim,dz,mul_nonneg cp gap,
    mul_nonneg dp gap,mul_le_mul_of_nonneg_right cu gap]

lemma append_good (n : ℕ) (u v : List ℕ) :
    represents n (u++v) ↔ (u++v).Nodup ∧ represents (n-shift u) v := by
  have eq : shift (u++v) = shift u + shift v := by simp [shift]
  rw [represents,represents,eq,Nat.sub_sub]
  constructor
  · exact fun h => ⟨h.1,(List.nodup_append.mp h.1).2.1,by omega,h.2.2⟩
  exact fun h => ⟨h.1,by omega,h.2.2.2⟩

def freeTotal (H r j n : ℕ) :=
  ∑ u ∈ draws H r, total H j (represents (n-shift u))

theorem sandwich (H r j n : ℕ) :
    total H (r+j) (represents n) ≤ freeTotal H r j n ∧
    freeTotal H r j n - total H (r+j) (represents n) ≤
      volume H r*(H:ℝ)^j - volume H (r+j) := by
  rw [split_total H r j (represents n) (fun _ h => h.1)]
  have eq : (∑ _ ∈ draws H r, ∑ _ ∈ tuples H j, (1:ℝ)) = volume H r*(H:ℝ)^j := by
    simp only [sum_size,sum_scale,tuples_size,draw_size]
  unfold freeTotal total
  constructor
  · apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    rw [append_good]
    by_cases h : (u++v).Nodup
    · simp [h]
    simpa [h] using nn (represents (n-shift u) v)
  rw [← eq,← split_nodup,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  rw [append_good]
  by_cases h : (u++v).Nodup
  · simp [h]
  simpa [h] using flag_le_one (represents (n-shift u) v)

#print axioms sandwich
end
end PowerCounts
