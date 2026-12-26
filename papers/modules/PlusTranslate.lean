import PlusLimit
import LayerRelative
import PowerRare

/-! For each fixed set of original subtractions and list of added
powers, translation to the encoded final row is injective. Sum before
asking for all subtraction counts simultaneously. -/
namespace PlusRow
open Finset Representation Spread BinaryLayer
open PowerCounts (domain)
open scoped Classical
noncomputable section
variable {B m H r n X : ℕ} {δ η : ℝ} {A : Finset ℕ}

def marked (B : ℕ) (δ : ℝ) (H m n : ℕ) (s : Finset ℕ) :=
  value s < n ∧ unusual B δ H m (n-value s)
def bill (B : ℕ) (δ : ℝ) (H m n r : ℕ) :=
  size ((layer H r).filter (marked B δ H m n))
def heavy (B : ℕ) (δ η : ℝ) (H m r n : ℕ) :=
  Nat.log 2 n = H ∧ r < H ∧ η*size (viable H r n) < bill B δ H m n r
def rare (B : ℕ) (δ η : ℝ) (m n : ℕ) :=
  ∃ r, heavy B δ η (Nat.log 2 n) m r n
def rowCost (B : ℕ) (δ : ℝ) (m X : ℕ) := size (domain (2^(m+3)*X) (row B δ))

lemma per_set (sub : A ⊆ Ioc 0 X) (level : ∀ n ∈ A, Nat.log 2 n = H)
    (B : ℕ) (δ : ℝ) (m : ℕ) (s : Finset ℕ) :
    (∑ n ∈ A, flag (marked B δ H m n s)) ≤ (H:ℝ)^m * rowCost B δ m X := by
  let f := fun (w : List ℕ) (n : ℕ) => 2^(height H m)+(n-value s+shift w)
  let U := fun w => A.filter fun n => value s < n ∧ row B δ (f w n)
  have one (w) (hw : w ∈ tuples H m) : size (U w) ≤ rowCost B δ m X := by
    rw [rowCost,size,size,Nat.cast_le]
    apply card_le_card_of_injOn (f w)
    · intro n hn
      obtain ⟨a,b,hit⟩ := mem_filter.mp hn
      obtain ⟨p,u⟩ := mem_Ioc.mp (sub a)
      have h := level n a
      have lower := Nat.pow_log_le_self 2 p.ne'
      have upper := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
      rw [h] at lower upper
      have z := wide H m ((Nat.sub_le n (value s)).trans upper.le)
      have y : n-value s+shift w < 2^(height H m) :=
        (Nat.add_le_add_left (size_shift hw).1 _).trans_lt z
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold f;positivity,?_⟩,hit⟩
      have t : 2^(height H m)+2^(height H m) = 2^(m+3)*2^H := by
        rw [← mul_two,← pow_succ,← pow_add,show height H m+1=m+3+H by unfold height;omega]
      exact (Nat.add_le_add_left y.le _).trans (t.trans_le
        (Nat.mul_le_mul_left _ (lower.trans u)))
    intro n hn x hx eq
    have l := (mem_filter.mp hn).2.1
    have r := (mem_filter.mp hx).2.1
    unfold f at eq
    omega
  have covered : (A.filter fun n => marked B δ H m n s) ⊆ (tuples H m).biUnion U := by
    intro n hn
    obtain ⟨a,b,w,hw,hit⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨a,b,hit⟩⟩
  have u : size ((tuples H m).biUnion U) ≤ ∑ w ∈ tuples H m, size (U w) := by
    unfold size
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  rw [flag_sum]
  exact ((size_mono covered).trans u).trans ((sum_le_sum one).trans_eq
    (by rw [sum_scale,tuples_size]))

lemma all_sets (sub : A ⊆ Ioc 0 X) (level : ∀ n ∈ A, Nat.log 2 n = H)
    (B : ℕ) (δ : ℝ) (m r : ℕ) :
    (∑ n ∈ A, bill B δ H m n r) ≤ (H.choose r:ℝ)*((H:ℝ)^m * rowCost B δ m X) := by
  have sum : ∀ n, bill B δ H m n r = ∑ s ∈ layer H r, flag (marked B δ H m n s) := by
    intro n
    rw [bill,flag_sum]
  simp only [sum]
  rw [sum_comm]
  exact (sum_le_sum (fun s _ => per_set sub level B δ m s)).trans_eq
    (by rw [sum_scale,size,layer_card])

#print axioms all_sets
end
end PlusRow
