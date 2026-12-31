import TangentFirst
namespace Tangent
open Real MeasureTheory Finset Set Filter
noncomputable section

abbrev Reward := ℕ → ℝ → ℝ

/-- Collect a cost assigned to a single slot, with the prices of all
later slots already integrated. -/
def scan (b : Wall) (A : Reward) : ℕ → ℕ → ℝ → ℝ
  | 0,_ => fun _ => 0
  | n+1,i => after (b i) (fun x => A i x + scan b A n (i+1) x)

variable {s : ℝ} {A : Reward} {b : Wall}

lemma zeroEnv (s : ℝ) : Envelope s (fun _ => 0) :=
  ⟨fun _ => le_rfl,measurable_const,fun _ =>
    ⟨0,le_rfl,fun _ _ => (zero_mul _).ge⟩⟩

lemma scanEnv (hs : s < 0) (ha : ∀ i, Envelope s (A i)) (b : Wall) (n i : ℕ) :
    Envelope s (scan b A n i) := by
  induction n generalizing i with
  | zero => exact zeroEnv _
  | succ n ih =>
    rw [scan]
    exact ((ha i).add (ih _)).right hs _

def slot (b : Wall) (t : ℝ) (A : Reward) (j : ℕ) :=
  ∫ y in Ioi (b j), past b t j y * A j y

lemma baseInt (b : Wall) (t : ℝ) (f : ℝ → ℝ) :
    after (b 0) f t = ∫ y in Ioi (b 0), past b t 0 y * f y := by
  have eq : (fun y => past b t 0 y * f y) = (Ici t).indicator f := by
    ext y
    by_cases z : t ≤ y <;> simp [past,z]
  rw [eq,setIntegral_indicator measurableSet_Ici,after,← Ioi_inter_Ioi]
  exact setIntegral_congr_set (Filter.EventuallyEqSet.inter (EventuallyEq.refl ..) Ioi_ae_eq_Ici)

theorem scanInside (hs : s < 0) (ha : ∀ i, Envelope s (A i))
    (b : Wall) (t : ℝ) (n i : ℕ) :
    (∫ y in Ioi (b i), past b t i y * (A i y + scan b A n (i+1) y)) =
      ∑ j ∈ range (n+1), slot b t A (i+j) := by
  have pos : 0 < -s/2 := by linarith
  have room : -s/2 + s < 0 := by linarith
  induction n generalizing i with
  | zero => simp [slot,scan]
  | succ n ih =>
    have p := pastEnv b t pos i
    simp_rw [mul_add]
    rw [integral_add (prodInt p (ha i) room _) (prodInt p (scanEnv hs ha ..) room _),
      scan,swap p ((ha (i+1)).add (scanEnv hs ha ..)) hs room]
    rw [sum_range_succ',Nat.add_zero,add_comm]
    refine congrArg (· + slot b t A i) ?_
    apply (ih (i+1)).trans
    exact sum_congr rfl fun j _ => by rw [show i+1+j=i+(j+1) by omega]

theorem scanSum (hs : s < 0) (ha : ∀ i, Envelope s (A i))
    (b : Wall) (t : ℝ) (n : ℕ) :
    scan b A n 0 t = ∑ j ∈ range n, slot b t A j := by
  cases n with
  | zero => simp [scan]
  | succ n =>
    rw [scan,baseInt]
    simpa using scanInside hs ha b t n 0

def slide {α : Type*} (f : ℕ → α) (k : ℕ) := fun i => f (k+i)

lemma scanDrop (A : Reward) (b : Wall) (k n j : ℕ) :
    scan (slide b k) (slide A k) n j = scan b A n (k+j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,ih]
    rfl

lemma scanEq {B : Reward} {n i : ℕ} (h : ∀ j, i ≤ j → j < i+n → A j = B j) :
    scan b A n i = scan b B n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,h i le_rfl (by omega),ih (i:=i+1) (fun j hj hu => h j (by omega) (by omega))]

end
end Tangent
#print axioms Tangent.scanSum
