import ZeroStatement

/-! Stop after any number of odd inputs. An average over one binary
height can miss persistent variation within that height. -/
namespace PrefixStatement
open Filter Finset PowerStatement JointStatement Real
open scoped Topology Classical
noncomputable section

def firstN (g : ℕ → ℝ) (N : ℕ) :=
  (∑ j ∈ range N, g (2*j+1)) / (N:ℝ)
def mid (d h : ℕ) := 2^h + 2^(h-d)
def hasMean (g : ℕ → ℝ) := ∃ a : ℝ, Tendsto (firstN g) atTop (𝓝 a)
def twoStops (g : ℕ → ℝ) (d : ℕ) (a b : ℝ) :=
  Tendsto (fun h : ℕ => firstN g (2^h)) atTop (𝓝 b) ∧
  Tendsto (fun h : ℕ => firstN g (mid d h)) atTop (𝓝 ((2^d*b+a)/(2^d+1)))

def takePowers (r : ℕ) (f : ℝ → ℝ) (n : ℕ) := f (fraction r n)
def leave (r : ℕ) (f : ℝ → ℝ) (n : ℕ) := f (fraction (H n-(r+1)) n)

def noChoice (r n : ℕ) := ZeroStatement.yes (U r n = 0)
def noOmission (r n : ℕ) := ZeroStatement.yes (U (H n-(r+1)) n = 0)
def orderCover := ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) ∧
  ∃ a : ℕ → ℕ, ∀ j : ℕ, ∃ p ∈ s, j ≡ a p [MOD orderOf (2 : ZMod (p^2))]

def failures : Prop :=
  (∀ r : ℕ, ∃ a b : ℝ,
    Tendsto (firstN (noChoice r)) atTop (𝓝 a) ∧
    Tendsto (ZeroStatement.late r) atTop (𝓝 b) ∧
    twoStops (noOmission r) (r+1) a b ∧
    (0 < a ↔ ZeroStatement.obstructs r) ∧
    a/2^(r+1) ≤ b ∧ b ≤ a ∧ (0 < a → b < a) ∧
    (hasMean (noOmission r) ↔ ¬ZeroStatement.obstructs r)) ∧
  ¬hasMean (noOmission 0) ∧ (hasMean (noOmission 1) ↔ ¬orderCover)

def fractions : Prop :=
  ∀ r : ℕ, 0 < r →
    (∀ f L, DyadicLaw.good f L → ∃ a b, DyadicLaw.laws r f a b ∧
      Tendsto (firstN (takePowers r f)) atTop (𝓝 a) ∧ twoStops (leave r f) 1 a b) ∧
    Tendsto (firstN (takePowers r id)) atTop (𝓝 (8/π^2)) ∧
    Tendsto (firstN (leave r id)) atTop (𝓝 (8/π^2)) ∧
    (∃ a b : ℝ, twoStops (leave r (fun x => x^2)) 1 a b ∧
      (8/π^2)^2 / (512*4^r) ≤ (2*b+a)/3 - b) ∧
    ¬hasMean (leave r (fun x => x^2))

def conclusion := ZeroStatement.conclusion ∧ failures ∧ fractions

end
end PrefixStatement
