import SmoothLimit

namespace Protected.Moment
open Finset Real
open scoped Classical
noncomputable section
variable {d : ℕ → ℕ} {F : Finset ℕ} {p n : ℕ}

def band (d : ℕ → ℕ) (F : Finset ℕ) (p : ℕ) := F.filter fun i => Layer p (d i)
def unit (d : ℕ → ℕ) (p i : ℕ) := raw p ((d i).factorization p)

/-- At fixed p, deleting all powers of p must leave the same cofactor
within each group tested here. Each row of depth a then costs p⁻ᵃ. -/
def Allow (d : ℕ → ℕ) (F : Finset ℕ) (p : ℕ) (M : ℝ) :=
  0 ≤ M ∧ Cap d (past p) (band d F p) (unit d p) M

def Copies (d : ℕ → ℕ) (F : Finset ℕ) (p : ℕ) (m : ℕ) :=
  ∀ r, ((band d F p).filter (fun i => d i = r)).card ≤ m

theorem unique_order {i j : ℕ} {G : Finset ℕ} (sub : G ⊆ band d F p) (h : same d (past p) G)
    (hi : i ∈ G) (hj : j ∈ G) (eq : (d i).factorization p = (d j).factorization p) :
    d i = d j := by
  apply slot_eq (mem_filter.mp (sub hi)).2 (mem_filter.mp (sub hj)).2
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · simp [slot,eq]
  simp only [slot,h i hi j hj q hq]

lemma geometric {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ a ∈ range n, raw p (a+1) ≤ ((p:ℝ)-1)⁻¹ := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have eq : (∑ a ∈ range n, raw p (a+1))*((p:ℝ)-1) = 1 - raw p n := by
    induction n with
    | zero => simp [raw]
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih]
      unfold raw
      rw [pow_succ]
      field_simp
      ring
  rw [←one_div,le_div_iff₀ (by linarith : (0:ℝ) < p-1),eq]
  linarith [raw_nn p n]

theorem bill {m : ℕ} (hp : p.Prime) (mult : Copies d F p m) :
    Allow d F p (m / ((p:ℝ)-1)) := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p-1 := by linarith
  refine ⟨by positivity,fun G sub h => ?_⟩
  let v := fun i => (d i).factorization p - 1
  obtain ⟨n,hn⟩ := (G.image v).exists_nat_subset_range
  rw [←sum_fiberwise_of_maps_to (g := v) (fun i hi => hn (mem_image_of_mem _ hi)),div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric hp n) (Nat.cast_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  let H := G.filter (fun i => v i = a)
  have val (i) (hi : i ∈ H) : (d i).factorization p = a+1 := by
    obtain ⟨ui,vi⟩ := mem_filter.mp hi
    have ps := Layer.positive (mem_filter.mp (sub ui)).2
    unfold v at vi
    omega
  have lim : H.card ≤ m := by
    rcases H.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    refine le_trans (card_le_card ?_) (mult (d i))
    intro j hj
    have uj := (mem_filter.mp hj).1
    exact mem_filter.mpr ⟨sub uj,unique_order sub h uj (mem_filter.mp hi).1
      ((val j hj).trans (val i hi).symm)⟩
  have eq := sum_congr (rfl : H = H) (fun i hi =>
    (show unit d p i = raw p (a+1) by rw [unit,val i hi]))
  rw [eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lim) (raw_nn ..)

theorem no_repeats {F : Finset ℕ} (hp : p.Prime) :
    Allow id F p (1 / ((p:ℝ)-1)) := by
  have h : Copies id F p 1 := by
    intro r
    exact card_le_one.mpr (fun _ hi _ hj =>
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  simpa using bill hp h

#print axioms bill
#print axioms no_repeats
end
end Protected.Moment
