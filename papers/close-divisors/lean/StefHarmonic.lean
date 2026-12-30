import StefFirst
/-! Prime harmonic intervals from the first Mertens estimate.
The two potentials move monotonically between integers. At a prime,
their jumps are exactly the reciprocal of that prime. -/
namespace StefPrime
open Real Finset DivisorMean
noncomputable section
def H (x : ℝ) := ∑ p ∈ ps x, (1:ℝ)/p
def D := errC+1
lemma Dpos : 0 < D := by unfold D; linarith [errC0]
def pot (c x : ℝ) := log (log x) + (first x+c)/log x

private lemma step (x y : ℝ) (hx : 1 < x) (xy : x ≤ y)
    (hy : y ≤ x+1) (jump : first y-first x = log y*(H y-H x)) :
    pot D y - pot D x ≤ H y-H x ∧ H y-H x ≤ pot (-D) y-pot (-D) x := by
  have a := log_pos hx
  have b := log_pos (hx.trans_le xy)
  have ab := log_le_log (by linarith) xy
  have d := log_le_sub_one_of_pos (show 0 < y/x from div_pos (by linarith) (by linarith))
  rw [log_div (by linarith) (by linarith)] at d
  have i : log y ≤ log x + 1 := by
    have : y/x ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < x)]; linarith
    linarith
  obtain ⟨f,g⟩ := abs_le.mp (first_bound hx.le)
  have m : log y ≤ first x + D := by unfold D; linarith
  have n : first x + -D ≤ log x := by unfold D; linarith
  have u := log_le_sub_one_of_pos (div_pos b a)
  have v := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div b.ne' a.ne'] at u
  rw [log_div a.ne' b.ne'] at v
  have aux (c : ℝ) : pot c y - pot c x = H y - H x +
      (log (log y)-log (log x)) - (first x+c)*(log y-log x)/(log x*log y) := by
    unfold pot
    rw [show first y = first x + log y*(H y-H x) by linarith]
    field_simp
    ring
  rw [aux, aux (-D)]
  constructor
  · have h : log y/log x - 1 ≤ (first x+D)*(log y-log x)/(log x*log y) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr ab)]
    linarith
  · have h : (first x + -D)*(log y-log x)/(log x*log y) ≤ 1-log x/log y := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right n (sub_nonneg.mpr ab)]
    linarith

lemma succJump {x : ℝ} (_hx : 1 < x) :
    first ((⌊x⌋₊:ℝ)+1)-first x =
      log ((⌊x⌋₊:ℝ)+1)*(H ((⌊x⌋₊:ℝ)+1)-H x) := by
  let k := ⌊x⌋₊
  have s : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by ext; simp; omega
  have e : k+1 ∉ Icc 1 k := by simp
  have q : ⌊(⌊x⌋₊:ℝ)+1⌋₊ = k+1 := by rw [Nat.floor_add_one (by positivity),Nat.floor_natCast]
  unfold first H ps
  rw [q,s]
  simp only [sum_filter, sum_insert e]
  split_ifs <;> push_cast <;> ring

lemma compare {x y : ℝ} (hx : 1 < x) (xy : x ≤ y) :
    pot D y-pot D x ≤ H y-H x ∧ H y-H x ≤ pot (-D) y-pot (-D) x := by
  suffices ∀ k : ℕ, ⌊y⌋₊ ≤ ⌊x⌋₊ + k →
      pot D y-pot D x ≤ H y-H x ∧ H y-H x ≤ pot (-D) y-pot (-D) x from
    this ⌊y⌋₊ (by omega)
  intro k
  induction k generalizing x with
  | zero =>
    intro h
    have eq : ⌊y⌋₊ = ⌊x⌋₊ := by have := Nat.floor_mono xy; omega
    apply step x y hx xy
    · have t := Nat.lt_floor_add_one y
      rw [eq] at t
      linarith [Nat.floor_le (show 0 ≤ x by linarith)]
    · simp [first,H,ps,eq]
  | succ k ih =>
    intro h
    by_cases he : ⌊y⌋₊ ≤ ⌊x⌋₊+k
    · exact ih hx xy he
    let z := (⌊x⌋₊:ℝ)+1
    have xz : x ≤ z := (Nat.lt_floor_add_one _).le
    have ze : ⌊z⌋₊ = ⌊x⌋₊+1 := by unfold z; rw [Nat.floor_add_one (by positivity),Nat.floor_natCast]
    have zy : z ≤ y := by
      have hl : ⌊x⌋₊+1 ≤ ⌊y⌋₊ := by omega
      exact (show z ≤ (⌊y⌋₊:ℝ) by unfold z; exact_mod_cast hl).trans (Nat.floor_le (by linarith))
    have a := step x z hx xz (add_le_add_left (Nat.floor_le (by linarith)) _) (succJump hx)
    have b := ih (hx.trans_le xz) zy (by omega)
    constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem harmonic {x y : ℝ} (hx : 1 < x) (xy : x ≤ y) :
    |H y-H x-(log (log y)-log (log x))| ≤ 2*D/log x := by
  have a := log_pos hx
  have b := log_pos (hx.trans_le xy)
  obtain ⟨l,u⟩ := compare hx xy
  unfold pot at l u
  obtain ⟨x1,x2⟩ := abs_le.mp (first_bound hx.le)
  obtain ⟨y1,y2⟩ := abs_le.mp (first_bound (hx.le.trans xy))
  have h1 : 1 ≤ (first y+D)/log y := (le_div_iff₀ b).mpr (by unfold D; linarith)
  have h2 : (first y+ -D)/log y ≤ 1 := (div_le_iff₀ b).mpr (by unfold D; linarith)
  have h3 : (first x+D)/log x ≤ 1 + 2*D/log x := by field_simp; unfold D; linarith
  have h4 : 1 - 2*D/log x ≤ (first x+ -D)/log x := by field_simp; unfold D; linarith
  rw [abs_le];constructor <;> linarith
end
end StefPrime
#print axioms StefPrime.harmonic
