import PrefixStatement

/-! For every number of omissions the cluster set of cumulative failure
fractions is a closed interval. Both endpoints have finite approximations.
In the finite grid, m counts the pieces left unread at the end. -/
namespace FirstCurveStatement
open Finset Filter PrefixStatement ZeroStatement Representation
open scoped Topology Classical
noncomputable section

def count (T r : ℕ) := (2:ℕ)^((r+1)*T)
def rate (B T r j : ℕ) :=
  let d := r+1
  DyadicLaw.avg (PrimeLawStatement.period B) fun x =>
    yes (¬∃ s ∈ layer (d*T) d, j < sumAt s ∧ avoids B x s)

def point (B T r m : ℕ) : ℝ :=
  let M : ℝ := count T r
  (2*M * lateModel B T r - ∑ j ∈ range m, rate B T r j) / (2*M-m)

def peak (B T r : ℕ) :=
  (range (count T r + 1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (point B T r)

def cluster (g : ℕ → ℝ) (x : ℝ) :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (g ∘ n) atTop (𝓝 x)

def conclusion : Prop :=
  ∀ r, let g := firstN (noOmission r)
       ∃ a b v, Tendsto (firstN (noChoice r)) atTop (𝓝 a) ∧
         Tendsto (fun h : ℕ => g (2^h)) atTop (𝓝 b) ∧
         liminf g atTop = b ∧ limsup g atTop = v ∧
         (b < v ↔ obstructs r) ∧
         (2^(r+1)*b+a)/(2^(r+1)+1) ≤ v ∧ (a+b)*v ≤ 2*a*b ∧
         (∀ x, cluster g x ↔ b ≤ x ∧ x ≤ v) ∧
         (∀ B T, 2 ≤ B → cycle B T →
           lateModel B T r ≤ b ∧ b ≤ lateModel B T r + loss B ∧
           peak B T r ≤ v ∧ v ≤ peak B T r + loss B)

end
end FirstCurveStatement
