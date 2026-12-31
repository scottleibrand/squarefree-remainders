import StefCountOrder
import StefHarmonic
import StefWords
namespace StefPrime
open Real Finset DivisorMean StefCount
noncomputable section
def cutoff (t : ℝ) := exp (exp t)
def bin (t : ℝ) := ps (cutoff (t+1)) \ ps (cutoff t)
lemma memps {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ ps x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  simp only [ps,mem_filter,mem_Icc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
lemma psMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ps x ⊆ ps y := by
  intro p hp
  rw [memps hx] at hp
  exact (memps (hx.trans hxy)).mpr ⟨hp.1,hp.2.trans hxy⟩
lemma inBin {p : ℕ} {t : ℝ} (h : p ∈ bin t) :
    p.Prime ∧ exp t < log p ∧ log p ≤ exp (t+1) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  rw [memps (show 0 ≤ cutoff (t+1) from (exp_pos _).le)] at u
  rw [memps (show 0 ≤ cutoff t from (exp_pos _).le)] at v
  have hp : 0 < (p:ℝ) := by exact_mod_cast u.1.pos
  exact ⟨u.1,(lt_log_iff_exp_lt hp).mpr (lt_of_not_ge fun e => v ⟨u.1,e⟩),
    (log_le_iff_le_exp hp).mpr u.2⟩
lemma binsApart {t u : ℝ} (h : t+1 ≤ u) : Disjoint (bin t) (bin u) := by
  exact disjoint_left.mpr fun _ hp hq =>
    (not_lt_of_ge ((inBin hp).2.2.trans (exp_le_exp.mpr h))) (inBin hq).2.1

lemma binMass (t : ℝ) : 1 - 2*D/exp t ≤ reciprocal (bin t) := by
  have h : cutoff t ≤ cutoff (t+1) := exp_le_exp.mpr (exp_le_exp.mpr (by linarith))
  have j := (abs_le.mp (harmonic (one_lt_exp_iff.mpr (exp_pos t)) h)).1
  have e : reciprocal (bin t) = H (cutoff (t+1)) - H (cutoff t) :=
    eq_sub_of_add_eq (sum_sdiff (psMono (exp_pos _).le h))
  rw [e]
  simp only [cutoff,log_exp] at j ⊢
  linarith

def width (A : ℝ) := 2*log A + 1 + 2*errC
lemma widthPos {A : ℝ} (ha : 1 < A) : 0 < width A := by
  unfold width; linarith [log_pos ha,errC0]

/-- The centre may be anywhere, even far outside the bin. -/
lemma window {A t z : ℝ} (ha : 1 < A) (S : Finset ℕ) (sub : S ⊆ bin t)
    (near : ∀ p ∈ S, |log p-z| < log A) :
    reciprocal S ≤ width A / exp t := by
  have e := exp_pos t
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simpa [reciprocal] using (div_pos (widthPos ha) e).le
  obtain ⟨p,hp⟩ := hne
  have hi : 0 < z + log A := by linarith [(inBin (sub hp)).2.1,(abs_lt.mp (near p hp)).2]
  let a := exp (max 0 (z-log A))
  let b := exp (z+log A)
  have a1 : 1 ≤ a := one_le_exp_iff.mpr (le_max_left _ _)
  have ab : a ≤ b := exp_le_exp.mpr (max_le hi.le (by linarith [log_pos ha]))
  have win : S ⊆ ps b \ ps a := by
    intro q hq
    have h := (inBin (sub hq))
    have pos : (0:ℝ) < q := by exact_mod_cast h.1.pos
    obtain ⟨l,u⟩ := abs_lt.mp (near q hq)
    have aq : a < q := (lt_log_iff_exp_lt pos).mp (max_lt (by linarith [h.2.1]) (by linarith))
    exact mem_sdiff.mpr ⟨(memps (exp_pos _).le).mpr
      ⟨h.1,(log_le_iff_le_exp pos).mp (by linarith)⟩,
      fun i => (not_le_of_gt aq) ((memps (exp_pos _).le).mp i).2⟩
  have f : (∑ q ∈ ps b \ ps a, log q / q) = first b-first a :=
    eq_sub_of_add_eq (sum_sdiff (psMono (exp_pos _).le ab))
  rw [le_div_iff₀ e,reciprocal,sum_mul]
  apply le_trans (b := ∑ q ∈ S, log q / q)
  · apply sum_le_sum; intro q hq
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (inBin (sub hq)).2.1.le (by positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg win
    (fun q _ _ => div_nonneg (Real.log_natCast_nonneg q) (by positivity)))
  rw [f]
  have l := (abs_le.mp (first_bound a1)).1
  have u := (abs_le.mp (first_bound (a1.trans ab))).2
  have la : z-log A ≤ log a := by unfold a;rw [log_exp];exact le_max_right _ _
  have lb : log b = z+log A := log_exp _
  unfold width;linarith
end
end StefPrime
#print axioms StefPrime.binMass
#print axioms StefPrime.window
