import BendSpan

/-! Reserve a single diffusive suffix of the charged piece. This covers
tilts of order 1/H even with an extra uncharged stretch after the bend.
All deterministic losses are bounded, including the omitted Airy cost. -/
noncomputable section
open Real Finset
namespace AiryODE.Bend

variable {B : Box} {s q d : ℕ → ℝ} {m j n i l r k : ℕ} {σ H τ T b t W : ℝ}

def maxTilt (B : Box) (τ : ℝ) := τ * B.u / 4
def omitted (B : Box) (τ : ℝ) := τ/2 * energy (B.b^2) B.v
def remainder (B : Box) (τ W : ℝ) := τ/2 * maxTilt B τ ^ 2 + W

theorem cost_add (s d : ℕ → ℝ) (i l r : ℕ) :
    costSum s d i (l+r) = costSum s d i l + costSum s d (i+l) r := by
  simp only [costSum,sum_range_add,add_assoc]

theorem total_add (q : ℕ → ℝ) (i l r : ℕ) :
    total q i (l+r) = total q i l + total q (i+l) r := by
  simp only [total,sum_range_add,add_assoc]

theorem safe.add (a : safe b s q i l) (c : safe b s q (i+l) r) : safe b s q i (l+r) := by
  intro k u v
  rcases lt_or_ge k (i+l) with h|h
  · exact a k u h
  · exact c k h (by omega)

theorem safe.total (a : safe b s q i l) : 0 ≤ Bend.total q i l :=
  sum_nonneg fun j h => (a _ (by omega) (Nat.add_lt_add_left (mem_range.mp h) i)).2.2

theorem segment (ht : 0 < τ) (hH : 1 ≤ H) (h : 4/τ ≤ H) (e : τ*H^2 ≤ n) :
    ∃ l r : ℕ, n = l+r ∧ τ/2*H^2 ≤ l ∧ τ/4*H^2 ≤ r ∧ (r:ℝ) ≤ τ/2*H^2 := by
  let r := ⌈τ/4*H^2⌉₊
  have x : 1 ≤ τ/4*H^2 := by
    have v := mul_le_mul_of_nonneg_left (show H ≤ H^2 by nlinarith) ht.le
    linarith only [v,(div_le_iff₀ ht).mp h]
  have l : τ/4*H^2 ≤ r := Nat.le_ceil _
  have u : (r:ℝ) ≤ τ/2*H^2 := (Nat.ceil_lt_add_one (zero_le_one.trans x)).le.trans
    (by linarith)
  have hr : (r:ℝ) ≤ n := by linarith
  have p : n = n-r+r := (Nat.sub_add_cancel (Nat.cast_le.mp hr)).symm
  refine ⟨n-r,r,p,?_,l,u⟩
  have a := congrArg (Nat.cast : ℕ → ℝ) p
  rw [Nat.cast_add] at a
  linarith only [a,u,e]

theorem reserve_cost (fit : B.fits s d i (l+r)) (hH : 0 < H)
    (u : (r:ℝ) ≤ τ/2*H^2) :
    costSum s d i (l+r)/H^2 ≤ costSum s d i l/H^2 + omitted B τ := by
  have a : B.fits s d (i+l) r := fun k h v => fit k (by omega) (by omega)
  have b := Smoothing.bill_le (sq_pos_of_pos B.ha) B.hu (B.laws s d) (i+l) r
  rw [a.bill] at b
  have p := Smoothing.energy_pos (sq_pos_of_pos B.hb) B.hv
  rw [cost_add,add_div,omitted]
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity : 0 < H^2)).mpr
    (b.trans ((mul_le_mul_of_nonneg_right u p.le).trans_eq (by ring))))

theorem reserve_charge (p : ∀ a, i ≤ a → a < i+r → B.u*(H⁻¹)^3 ≤ q a)
    (hH : 0 < H) (lo : τ/4*H^2 ≤ r) (u : t*H ≤ maxTilt B τ) :
    t ≤ total q i r := by
  have hu := B.hu
  have a : t ≤ τ/4*H^2 * (B.u*(H⁻¹)^3) := by
    rw [show τ/4*H^2 * (B.u*(H⁻¹)^3)=maxTilt B τ/H by unfold maxTilt;field_simp]
    exact (le_div_iff₀ hH).mpr u
  refine (a.trans (mul_le_mul_of_nonneg_right lo (by positivity))).trans ?_
  simpa only [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    sum_le_sum (s := range r) (fun k z => p (i+k) (by omega)
      (Nat.add_lt_add_left (mem_range.mp z) i))

theorem reserve_time (hH : 0 < H) (ht : 0 < τ) (p : 0 ≤ t)
    (u : t*H ≤ maxTilt B τ) (a : (r:ℝ) ≤ τ/2*H^2) (w : k*t^2 ≤ W) :
    (↑(r+k) : ℝ)*t^2 ≤ remainder B τ W := by
  rw [Nat.cast_add,add_mul,remainder]
  refine add_le_add ((mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans ?_) w
  rw [mul_assoc,mul_comm (H^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2) (by positivity)

theorem Span.split (a : Span B τ T H σ s q d m j n) (ht : 0 < τ)
    (hH : 1 ≤ H) (h : 4/τ ≤ H) (e : safe B.b s q (m+j+n) k)
    (p : 0 ≤ t) (u : t*H ≤ maxTilt B τ) (w : k*t^2 ≤ W) :
    ∃ l r : ℕ, n = l+r ∧ Span B (τ/2) T H σ s q d m j l ∧
      safe B.b s q (m+j+l) (r+k) ∧ t ≤ total q (m+j+l) (r+k) ∧
      costSum s d (m+j) n/H^2 ≤ costSum s d (m+j) l/H^2 + omitted B τ ∧
      (↑(r+k) : ℝ)*t^2 ≤ remainder B τ W := by
  have ph := one_pos.trans_le hH
  obtain ⟨l,r,rfl,v,lo,hi⟩ := segment ht hH h a.time
  have c (i : ℕ) (j₁ : m+j+l ≤ i) (j₂ : i < m+j+l+r) :
      B.u*(H⁻¹)^3 ≤ q i :=
    (mul_le_mul_of_nonneg_right (a.fit i (by omega) (by omega)).2.1 (by positivity)).trans
      (a.compare i (by omega) (by omega))
  have g : safe B.b s q (m+j+l) r := by
    intro i j₁ j₂
    have b := (a.fit i (by omega) (by omega)).1
    have hu := B.hu
    exact ⟨B.ha.trans_le b.1,b.2,le_trans (by positivity) (c i j₁ j₂)⟩
  rw [← add_assoc (m+j)] at e
  refine ⟨l,r,rfl,⟨a.mean,a.first,a.flat,a.join,fun i h₁ h₂ => a.fit i h₁ (by omega),
    v,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans a.last,
    fun i h₁ h₂ => a.compare i h₁ (by omega)⟩,g.add e,?_,reserve_cost a.fit ph hi,
    reserve_time ph ht p u hi w⟩
  rw [total_add]
  exact (reserve_charge c ph lo u).trans (le_add_of_nonneg_right e.total)

#print axioms segment
#print axioms reserve_cost
#print axioms reserve_charge
#print axioms reserve_time
#print axioms Span.split
end AiryODE.Bend
