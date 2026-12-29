import CompCell
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def L (n : ℝ) (i : ℕ) := (i:ℝ)/n
def U (n : ℝ) (i : ℕ) := ((i:ℝ)+1)/n
def den (i : ℕ) := (i:ℝ)+1

/-- Purely finite certificate. The variables are box endpoints, an order cap,
a product of upper indices, an intercept and a loss coefficient. -/
inductive Tree : List ℝ → List ℝ → ℝ → ℝ → ℝ → ℝ → Prop
| endpoint {lo hi : List ℝ} {t D a d : ℝ} (x : ℝ)
    (last : residual lo ≤ t) (fits : 0 ≤ residual hi)
    (peak : a*D ≤ corner lo hi cap x) (loss : residual hi ≤ d*D) :
    Tree lo hi t D a d
| branch {lo hi : List ℝ} {t D a d : ℝ} (n : ℝ) (I : Finset ℕ)
    (A B : ℕ → ℝ) (hn : 0 < n) (value : a ≤ ∑ i ∈ I, A i)
    (loss : ∑ i ∈ I, B i ≤ d)
    (fits : ∀ i ∈ I, 1/n ≤ L n i ∧ U n i ≤ t ∧ U n i ≤ residual hi)
    (child : ∀ i ∈ I, Tree (lo++[L n i]) (hi++[U n i]) (L n i) (D*den i) (A i) (B i)) :
    Tree lo hi t D a d

lemma pack_snoc (ps : List ℝ) (p : ℝ) (z : State) :
    pack (ps++[p]) z = pack ps (put p z) := by
  induction ps with
  | nil => rfl
  | cons q ps ih => simp only [List.cons_append,pack,ih]

lemma mass_le {ps qs : List ℝ} (h : List.Forall₂ (· ≤ ·) ps qs) :
    residual qs ≤ residual ps := by
  apply sub_le_sub_left
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => simp only [List.sum_cons]; exact add_le_add h ih

lemma mass_snoc (ps : List ℝ) (p : ℝ) : residual (ps++[p]) = residual ps - p := by
  simp [residual]; ring

lemma cash_sum {I : Finset ℕ} {a d : ℝ} {A B : ℕ → ℝ} (h : moment ≤ cap)
    (v : a ≤ ∑ i ∈ I, A i) (w : ∑ i ∈ I, B i ≤ d) :
    Cash a d ≤ ∑ i ∈ I, Cash (A i) (B i) := by
  apply (cash_mono h v w).trans
  simp only [Cash,Finset.sum_sub_distrib,Finset.sum_mul,le_refl]

lemma scaled_children {s n k : ℝ} {F : State → ℝ} (hs : 0 < s) (hn : 0 < n)
    (hk : 0 < k) (hf : Safe F) (h : positiveScore F)
    (I : Finset ℕ) (A : ℕ → ℝ) (fits : ∀ i ∈ I, cell n i ⊆ Ioo (1/n) s)
    (bound : ∀ i ∈ I, ∀ p ∈ cell n i,
      A i ≤ k*4/den i * charge (s-p) (before p F)) :
    ∑ i ∈ I, A i ≤ k*charge s F := by
  have e : ∀ i, A i * den i / ((i:ℝ)+1) = A i := fun i => by
    unfold den; field_simp
  have c := scaled_grid hs hn hk hf h I (fun i => A i * den i) fits
  simp_rw [e] at c
  apply c
  intro i hi p hp
  rw [← le_div_iff₀ (show 0 < den i by unfold den; positivity),mul_div_right_comm]
  exact bound i hi p hp

lemma snoc_le {ps qs : List ℝ} {p q : ℝ} (h : List.Forall₂ (· ≤ ·) ps qs) (u : p ≤ q) :
    List.Forall₂ (· ≤ ·) (ps++[p]) (qs++[q]) := by
  induction h with
  | nil => exact .cons u .nil
  | cons a _ ih => exact .cons a ih

set_option maxHeartbeats 800000 in
theorem Tree.sound {lo hi : List ℝ} {t D a d : ℝ} (cert : Tree lo hi t D a d)
    (hm : moment ≤ cap) (hd : 0 < D)
    {ps : List ℝ} (lower : List.Forall₂ (· ≤ ·) lo ps) (upper : List.Forall₂ (· ≤ ·) ps hi)
    (hs : 0 < residual ps) {F : State → ℝ} (hf : Safe F) (nn : positiveScore F)
    (agree : ∀ z : State, z.1 ≤ t → F z = gain (pack ps z)) :
    Cash a d ≤ 4^ps.length/D * charge (residual ps) F := by
  induction cert generalizing ps F with
  | @endpoint lo hi t D a d x last fits peak loss =>
    have e : charge (residual ps) F = charge (residual ps) (fun z => gain (pack ps z)) := by
      unfold charge
      congr 1
      apply integral_congr_ae
      filter_upwards with ω
      exact agree _ ((state_range hs ω).2.trans ((mass_le lower).trans last))
    rw [e,div_mul_eq_mul_div,le_div_iff₀ hd]
    have u := cash_mono hm peak loss
    have v := (corner_cash hm lower upper fits x).trans (peak_options hs ps x)
    apply le_trans _ (u.trans v)
    unfold Cash; exact le_of_eq (by ring)
  | @branch lo hi t D a d n I A B hn value loss fits _ ih =>
    have fit (i : ℕ) (h : i ∈ I) : cell n i ⊆ Ioo (1/n) (residual ps) :=
      Ioo_subset_Ioo (fits i h).1 ((fits i h).2.2.trans (mass_le upper))
    refine (cash_sum hm value loss).trans
      (scaled_children hs hn (by positivity) hf nn I _ fit ?_)
    intro i h p hp
    have dim : 4^(ps++[p]).length/(D*den i) = 4^ps.length/D*4/den i := by
      simp only [List.length_append,List.length_singleton,pow_succ]
      rw [div_mul_eq_mul_div,div_div]
    rw [← dim,← mass_snoc]
    refine ih i h (mul_pos hd (by unfold den; positivity))
      (snoc_le lower hp.1.le) (snoc_le upper hp.2.le)
      (by rw [mass_snoc]; exact sub_pos.mpr (fit i h hp).2)
      (hf.beforeS p) (nn.step p) ?_
    intro z hz
    have u : z.1 ≤ p := hz.trans hp.1.le
    rw [before,ite_eq_left u,pack_snoc]
    exact agree _ (max_le (hp.2.le.trans (fits i h).2.1) (u.trans (hp.2.le.trans (fits i h).2.1)))

#print axioms Tree.sound
end Peaks
