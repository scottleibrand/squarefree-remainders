import BendTilted
import BendClock

/-! Exact link with the upper walk in the unmarked comparison.
This optional file imports the separately pinned Novel proof. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Bend
variable {l : TripleBend.Rates} {x : ℝ}

def means (l : TripleBend.Rates) (k : ℕ) := 1/l k
def rates (l : TripleBend.Rates) (k : ℕ) := l (k+1)-l k

theorem novel_eq (hl : ∀ i, 0 < l i) (t : ℝ) (n i : ℕ) (hx : 0 ≤ x) :
    TripleBend.walk l t n i x = run (means l) (rates l) (tip t) i n x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    have p (j : ℕ) : 0 < means l j := one_div_pos.mpr (hl _)
    have mf := run_meas (n := n) (i := i+1)
      (show Measurable (tip t) by unfold tip;fun_prop) (fun k _ _ => p k) (rates l)
    rw [TripleBend.walk,run,step_eq (p i) mf hx,← integral_Ici_eq_integral_Ioi,
      max_comm,← Ici_inter_Ici,← setIntegral_indicator measurableSet_Ici]
    apply setIntegral_congr_fun measurableSet_Ici
    intro z _
    simp only [arrival]
    by_cases a : 1/l i-x ≤ z
    · have b : 0 ≤ x+(z-means l i) := by unfold means;linarith
      rw [indicator_of_mem (mem_Ici.mpr a),cut_right b,← ih (i+1) b]
      simp only [TripleBend.penalty,rates,means,AiryClock.gap,pdf,one_div,inv_inv,neg_mul]
    · have b : x+(z-means l i) < 0 := by unfold means;linarith
      rw [indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge a)),cut_left b,
        mul_zero,mul_zero]

variable {B : Box} {τ T δ H E t : ℝ}

theorem rate_safe (p : ∀ i, 0 < l i) (h : Monotone l) (b : 1/l 0 ≤ B.b)
    (i n : ℕ) : safe B.b (means l) (rates l) i n :=
  fun k _ _ => ⟨one_div_pos.mpr (p _),(one_div_le_one_div_of_le (p 0)
    (h (Nat.zero_le k))).trans b,sub_nonneg.mpr (h (Nat.le_succ k))⟩

theorem scaled_small (ht : 0 < τ) (p : 0 < H)
    (a : E/(maxTilt B τ)^2 ≤ H) (u : t^2*H^3 ≤ E) : t*H ≤ maxTilt B τ := by
  have hu := B.hu
  have h : 0 < maxTilt B τ := by unfold maxTilt;positivity
  have z := u.trans ((div_le_iff₀ (sq_pos_of_pos h)).mp a)
  have q : (t*H)^2 ≤ (maxTilt B τ)^2 := by
    rw [← mul_le_mul_iff_right₀ p]
    linarith only [z]
  exact le_of_sq_le_sq q h.le

/-- Direct interface for the walk in BendClock. H³ is the local count
scale and E bounds the squared tilt times that scale. The extra k steps
after the charged block may include a truncated last increment. -/
theorem novel_upper (B : Box) (ht : 0 < τ) (hd : 0 < δ) (T E : ℝ) (hT : 0 ≤ T) :
    ∃ C N : ℝ, 0 < C ∧ 1 ≤ N ∧
    ∀ {H : ℝ} (_ : N ≤ H) {l : TripleBend.Rates} {d : ℕ → ℝ} {m j n k : ℕ},
      (∀ i, 0 < l i) → Monotone l → 1/l 0 ∈ Icc B.a B.b →
      δ*H^3 ≤ m → (∀ i < m, l i = l 0) →
      B.fits (means l) d (m+j) n → τ*H^2 ≤ n → n ≤ T*H^3 →
      (∀ i, m+j ≤ i → i < m+j+n → scaled d H i ≤ rates l i) →
      k ≤ T*H^3 → ∀ {t x : ℝ}, 0 ≤ t → t^2*H^3 ≤ E → 0 ≤ x →
      TripleBend.walk l t (m+j+n+k) 0 x ≤ C*(1+x)^2 *
        exp (-(costSum (means l) d (m+j) n/H^2) - 5/6 * log (H^3)) := by
  obtain ⟨C,N,hc,hn,e⟩ := physical_upper B ht hd T (T*E)
  refine ⟨C,max N (E/(maxTilt B τ)^2),hc,hn.trans (le_max_left _ _),?_⟩
  intro H hH l d m j n k p h b hm flat fit lo hi comp tail t x tp te hx
  obtain ⟨z,u⟩ := max_le_iff.mp hH
  have hp := one_pos.trans_le (hn.trans z)
  have w := rate_safe (B := B) p h b.2
  have a : Span B τ T H (1/l 0) (means l) (rates l) d m j n := by
    refine ⟨b,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < δ*H^3) hm),
      ?_,w m j,fit,lo,hi,comp⟩
    intro i i'
    exact ⟨by rw [means,flat i i'],sub_nonneg.mpr (h (Nat.le_succ i))⟩
  have y : (k:ℝ)*t^2 ≤ T*E := by
    linarith only [mul_le_mul_of_nonneg_left te hT,mul_le_mul_of_nonneg_right tail (sq_nonneg t)]
  rw [novel_eq p _ _ _ hx]
  simpa only [one_mul] using
    e z a hm (w _ k) tp (scaled_small ht hp u te) y zero_lt_one
      (f := tip t) (fun _ => (exp_pos _).le) (fun _ _ => by rw [one_mul]) hx

#print axioms novel_eq
#print axioms novel_upper
end AiryODE.Bend
