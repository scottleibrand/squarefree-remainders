import Measured
import Locality
import Transmission

/-! The observation window, lower signal and buffer sizes depend only on
the depth of the tie and the clock constants. -/
namespace Ties
open Finset Real
noncomputable section

def cut (w : Word) (s : Finset Word) := s.filter (fun x => w <+: x)

@[simp] theorem mem_cut {x w : Word} {s : Finset Word} :
    x ∈ cut w s ↔ x ∈ s ∧ w <+: x := mem_filter

def contrast (D N : ℕ) : ℝ := (1/(10*5^N*5^D))^2 / 200 * (1/5)^N

lemma contrast_pos (D N : ℕ) : 0 < contrast D N := by unfold contrast; positivity

lemma contrast_hi (D N : ℕ) : contrast D N ≤ 1 := by
  have e : 1 ≤ (5:ℝ)^N := one_le_pow₀ (by norm_num)
  have f : 1 ≤ (5:ℝ)^D := one_le_pow₀ (by norm_num)
  have h : 1/(10*5^N*5^D:ℝ) ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    nlinarith
  have q : (1/(10*5^N*5^D:ℝ))^2/200 ≤ 1 := by
    have p := pow_le_pow_left₀ (by positivity) h 2
    rw [one_pow] at p
    linarith
  unfold contrast
  apply le_trans (mul_le_mul_of_nonneg_right q (by positivity))
  rw [one_mul]
  exact pow_le_one₀ (by norm_num) (by norm_num)

def outsideBound (B : ℕ) : ℝ := 2*(2/5)^B

variable {p : Word → ℝ} {T : Scale p} {c : ℝ} {D B L : ℕ}

def Limit (T : Scale p) (k : ℕ) (ε : ℝ) :=
  ∀ x y : Word, x <+: y → x.length+k < y.length → T.tick y ≤ ε*T.tick x

structure Window (T : Scale p) (c : ℝ) (D : ℕ) where
  G : Design
  B : ℕ
  L : ℕ
  reach : B+D ≤ L
  k : ℕ
  early : 2*G.a < c*T.low D
  limit : Limit T k G.a
  bound : G.η = contrast D (nodes k).card
  far : outsideBound B ≤ G.tol/2
  footprint : Limit T L (G.start*T.low B)

theorem choose_window (T : Scale p) (hc : 0 < c) (D : ℕ) : Nonempty (Window T c D) := by
  let a := min (1/2) (c*T.low D/4)
  have pc := mul_pos hc (T.low_pos D)
  have pa : 0 < a := lt_min (by norm_num) (by positivity)
  have hi : 2*a ≤ 1 := by linarith [show a ≤ 1/2 from min_le_left _ _]
  have early : 2*a < c*T.low D := by linarith [show a ≤ c*T.low D/4 from min_le_right _ _]
  obtain ⟨k,hk⟩ := T.tail _ pa
  let G : Design := ⟨a,contrast D (nodes k).card,pa,hi,contrast_pos _ _,contrast_hi _ _⟩
  have hG : 0 < G.tol/2 := by
    unfold Design.tol
    exact div_pos (div_pos (mul_pos G.η_pos G.a_pos) (by norm_num)) (by norm_num)
  have h5 : (0:ℝ) < 2 := by norm_num
  obtain ⟨B,hB⟩ := exists_pow_lt_of_lt_one (div_pos hG h5) (by norm_num : (2:ℝ)/5 < 1)
  obtain ⟨l,hl⟩ := T.tail _ (mul_pos G.start_pos (T.low_pos B))
  refine ⟨G,B,B+D+l,Nat.le_add_right _ _,k,early,hk,rfl,?_,?_⟩
  · rw [outsideBound,mul_comm]
    exact ((lt_div_iff₀ h5).mp hB).le
  · exact fun x y h e => hl x y h (by omega)

variable {m : ℕ} {V : Finset Word} {P : Trials V m} {k : ℕ} {ε : ℝ}

theorem Limit.contains (h : Limit T k ε) (U : Actual T P)
    (a : Choice m) (r : Word) {u : ℝ} (hu : 0 < u) (t : ε*T.tick r ≤ u) :
    cut r (P.S a u) ⊆ ball r k := by
  intro x hx
  obtain ⟨es,ep⟩ := mem_cut.mp hx
  have hp := (P.stops a x u hu).mp es
  refine ball_mem.mpr ⟨ep,?_⟩
  by_contra! len
  exact hp.not_ge ((U.upper _ _).trans ((h r x ep len).trans t))

theorem Limit.sees (h : Limit T L ε) (U : Actual T P)
    (a : Choice m) (r : Word) {u : ℝ} (hu : 0 < u) (t : ε*T.tick r ≤ u) :
    P.S a u ∩ ball r L = cut r (P.S a u) := by
  ext x
  exact ⟨fun hx => mem_cut.mpr ⟨(mem_inter.mp hx).1,(ball_mem.mp
    (mem_inter.mp hx).2).1⟩,fun hx =>
      mem_inter.mpr ⟨(mem_cut.mp hx).1,h.contains U a r hu t hx⟩⟩

#print axioms choose_window
#print axioms Limit.sees
end
end Ties
