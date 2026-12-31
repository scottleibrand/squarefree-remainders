import TripleVolume
namespace TripleCount
open Finset Real Filter
open scoped Classical
noncomputable section

theorem volumeToCells {N : ℕ} (hL : 0 < L N) {A : ℝ} (ha : 1 < A) (U : Tiles) :
    ∃ G : Finset Tiles, (∀ I ∈ G, good (edge (L N)) (top (L N)) A N (L N) I) ∧
      (∑ n ∈ U, pathVolume N (log A+1) n) ≤
        4 * exp 1 * ∑ I ∈ G, volume (edge (L N)) (top (L N)) I := by
  let w := log A+1
  let m : ℕ := U.sup id
  let d := 1 / ((m:ℝ)+1)
  have hd : 0 < d := by unfold d;positivity
  have maxN {n} (hn : n ∈ U) : n ≤ m := le_sup (f:=id) hn
  have step {n} (hn : n ∈ U) : (n:ℝ)*d ≤ 1 := by
    have a : (n:ℝ) ≤ m := by exact_mod_cast maxN hn
    rw [show d = 1/((m:ℝ)+1) by rfl,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  let P := range (⌊log N/d⌋₊ + 2 + m)
  let F := P.powerset.filter fun S => ∃ n ∈ U, ∃ t : Times n, Track N w t ∧ slots d t = S
  have cover {n} (hn : n ∈ U) (t : Times n) (ht : Track N w t) : slots d t ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,n,hn,t,ht,rfl⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have a : exp (t i) ≤ log N / 12 := (single_le_sum
      (f:=fun j => exp (t j)) (fun _ _ => (exp_pos _).le) (mem_univ i)).trans ht.small
    have b := Nat.floor_mono (div_le_div_of_nonneg_right
      (show t i ≤ log N by linarith [add_one_le_exp (t i),exp_pos (t i)]) hd.le)
    have e := maxN hn
    have f := i.isLt
    unfold P ceilSlot
    rw [mem_range]
    omega
  have sub : ∀ S ∈ F, S ⊆ P := fun S h => mem_powerset.mp (mem_filter.mp h).1
  have data (S) (h : S ∈ F) : Fits (L N) w (levels d) S ∧
      (S.card:ℝ) ≤ exp (L N)^2 ∧ ∑ i ∈ S, levels d i ≤ log N / 4 ∧ S.card ∈ U := by
    obtain ⟨n,hn,t,ht,rfl⟩ := (mem_filter.mp h).2
    rw [slotsCard hd ht.mono]
    exact ⟨ht.fits (add_pos (log_pos ha) one_pos) hd (step hn),ht.size,
      ht.smallSlots hd (step hn),hn⟩
  obtain ⟨G,g,b⟩ := slotTransfer ha hL (levelPos d) (levelMono hd) P F sub
    (fun S hs => (data S hs).1) (fun S hs => (data S hs).2.1) (fun S hs => (data S hs).2.2.1)
  refine ⟨G,g,?_⟩
  have s := sum_le_sum (s:=U) fun n hn => volumeBound hd (step hn) F (cover hn)
  rw [← mul_sum,sum_fiberwise_of_maps_to (g:=Finset.card) (s:=F) (t:=U)
    (fun S hs => (data S hs).2.2.2)] at s
  refine s.trans ?_
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold weightSlots;linarith only [b]) (exp_pos _).le

/-- All clock mass uses Lebesgue volume on ordered arrival times. -/
def Arrival (cost s : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ U : Tiles, log N * exp (-cost N - ε*s N) ≤ ∑ n ∈ U, pathVolume N w n

theorem fromArrival {cost s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (h : Arrival cost s) : Lower cost s := by
  intro A ha ε he
  have hp := half_pos he
  filter_upwards [h (log A+1) (add_pos (log_pos ha) one_pos) _ hp,
    lLimit.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop (log (4*exp 1)/(ε/2))),
    logLimit.eventually (eventually_ge_atTop 0)] with N hn hl big pn
  obtain ⟨U,hu⟩ := hn
  obtain ⟨G,g,c⟩ := volumeToCells hl ha U
  refine ⟨_,_,_,G,grid (L N),g,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*exp 1 by positivity)
  refine le_trans ?_ (hu.trans c)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ pn
  rw [←exp_log (by positivity : 0 < 4*exp 1),←exp_add,exp_le_exp]
  linarith [(div_le_iff₀ hp).mp big]

theorem arrivalPower {β C p : ℝ} (h : Arrival (price β C p) L) (u : Upper (price β C p) L) :
    Band exceptions (fun N => log N - price β C p N) L :=
  power (fromArrival lLimit h) u

end
end TripleCount
#print axioms TripleCount.volumeToCells
#print axioms TripleCount.fromArrival
#print axioms TripleCount.arrivalPower
