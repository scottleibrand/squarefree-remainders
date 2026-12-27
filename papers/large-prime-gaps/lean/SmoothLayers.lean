import SmoothConvex

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section
variable {I X Y : Type}

def cylinder (F : Finset I) (v : I → ℕ) (n : ℕ) := F.filter (fun i => v i < n)
def slab (F : Finset I) (v : I → ℕ) (n : ℕ) := F.filter (fun i => v i = n)

lemma add_slab (F : Finset I) (v : I → ℕ) (n : ℕ) (w : I → ℝ) :
    (∑ i ∈ cylinder F v (n+1), w i) =
      ∑ i ∈ cylinder F v n, w i + ∑ i ∈ slab F v n, w i := by
  have eq : cylinder F v (n+1) = cylinder F v n ∪ slab F v n := by
    ext i
    simp only [cylinder,slab,mem_filter,mem_union,Nat.lt_succ_iff_lt_or_eq,and_or_left]
  rw [eq,sum_union]
  refine disjoint_left.mpr fun i h g => (mem_filter.mp h).2.ne (mem_filter.mp g).2

def cost (u : ℕ → ℝ) (k n : ℕ) :=
  ∑ a ∈ range n, u a * (((a:ℝ)+1)^k - (a:ℝ)^k)

lemma layers (L : Law X) (K : X → Law Y) (F : Finset I) (v : I → ℕ)
    (w : I → X → ℝ) (J : I → X → Y → Prop) (nn : ∀ i ∈ F, ∀ x, 0 ≤ w i x)
    (u : ℕ → ℝ) (anti : Antitone u)
    (rate : ∀ i ∈ F, ∀ x, (K x).prob (J i x) ≤ u (v i))
    {k : ℕ} (kp : 0 < k) {T : ℝ} (n : ℕ)
    (cap : ∀ a ≤ n, L.E (fun x => (∑ i ∈ cylinder F v a, w i x)^k) ≤ (a:ℝ)^k * T)
    (c : ℝ) (low : ∀ j < n, c ≤ u j) :
    L.E (fun x => (K x).E (fun y =>
      (∑ i ∈ cylinder F v n, w i x * flag (J i x y))^k)) +
    c * ((n:ℝ)^k * T - L.E (fun x => (∑ i ∈ cylinder F v n, w i x)^k)) ≤
      cost u k n * T := by
  induction n generalizing c with
  | zero => simp [cylinder,cost,zero_pow kp.ne']
  | succ n ih =>
    have old := ih (fun a ha => cap a (by omega)) (u n) (fun j hj => anti hj.le)
    have next := cap (n+1) le_rfl
    have step (x : X) := block (K x)
      (f := fun y => ∑ i ∈ cylinder F v n, w i x * flag (J i x y))
      (z := ∑ i ∈ cylinder F v n, w i x) (u := u n)
      (fun y => ⟨sum_nonneg fun i hi => mul_nonneg (nn i (mem_filter.mp hi).1 x) (flag_nonneg _),
        sum_le_sum fun i hi => mul_le_of_le_one_right (nn i (mem_filter.mp hi).1 x) (flag_le _)⟩)
      (sum_nonneg fun i hi => nn i (mem_filter.mp hi).1 x)
      k (slab F v n) (fun i => J i x) (fun i => w i x)
      (fun i hi => nn i (mem_filter.mp hi).1 x) (fun i hi => by
        simpa only [(mem_filter.mp hi).2] using rate i (mem_filter.mp hi).1 x)
    have h := L.mono step
    simp only [L.add,L.scale,L.sub,← add_slab] at h
    have t := mul_le_mul_of_nonneg_right (low n (by omega)) (sub_nonneg.mpr next)
    rw [cost,sum_range_succ, ←cost]
    push_cast at *
    linarith

#print axioms layers
end
end Protected.Moment
