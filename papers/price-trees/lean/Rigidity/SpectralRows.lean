import Rigidity.SpectralAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite binary transfer rows. Every state has a nonempty finite
menu. The two children need not be distinct. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

structure SpectralRows (I : Type) (A : I → Type) where
  next : (i : I) → A i → Bool → I
  ratio : (i : I) → A i → Bool → ℝ
  bounds : ∀ i a b, ratio i a b ∈ Set.Icc (5/2 : ℝ) 5

variable {I : Type} {A : I → Type} (M : SpectralRows I A)
  [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {s t b : ℝ}

omit [Fintype I] [Nonempty I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem SpectralRows.pos (i : I) (a : A i) (b : Bool) : 0 < M.ratio i a b :=
  lt_of_lt_of_le (by norm_num) (M.bounds i a b).1

def SpectralRows.row (s : ℝ) (c : I → ℝ) (i : I) (a : A i) : ℝ :=
  ∑ b, (M.ratio i a b)^(-s) * c (M.next i a b)

local instance spectral_nonempty : Nonempty (Sigma A) :=
  ⟨⟨Classical.arbitrary I,Classical.arbitrary _⟩⟩

def SpectralRows.envelope (s : ℝ) (c : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun y : Sigma A => M.row s c y.1 y.2 / c y.1

def SpectralRows.value (s : ℝ) : ℝ :=
  sInf {z | ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ z = M.envelope s c}

def SpectralRows.strict (s : ℝ) :=
  ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ ∀ i a, M.row s c i a < c i

def SpectralRows.expands (s : ℝ) :=
  ∃ (σ : ∀ i, A i) (x : I → ℝ), (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
    ∀ i, x i ≤ M.row s x i (σ i)

theorem SpectralRows.envelope_mem (s : ℝ) (c : I → ℝ) :
    ∃ i a, M.envelope s c = M.row s c i a / c i := by
  obtain ⟨⟨i,a⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun y : Sigma A => M.row s c y.1 y.2 / c y.1)
  exact ⟨i,a,he⟩

theorem SpectralRows.le_envelope (s : ℝ) (c : I → ℝ) (i : I) (a : A i) :
    M.row s c i a / c i ≤ M.envelope s c :=
  le_sup' (fun y : Sigma A => M.row s c y.1 y.2 / c y.1) (mem_univ ⟨i,a⟩)

theorem SpectralRows.lower (h : ∀ c : I → ℝ, (∀ i, 0 < c i) → b ≤ M.envelope s c) :
    b ≤ M.value s :=
  le_csInf ⟨_,(fun _ => 1),fun _ => zero_lt_one,rfl⟩ (by
    rintro _ ⟨c,hc,rfl⟩; exact h c hc)

theorem SpectralRows.upper (s : ℝ) {c : I → ℝ} (hc : ∀ i, 0 < c i) :
    M.value s ≤ M.envelope s c := by
  refine csInf_le ⟨0,?_⟩ ⟨c,hc,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,a,e⟩ := M.envelope_mem s y
  rw [e]
  exact div_nonneg (sum_nonneg fun j _ =>
    mul_nonneg (rpow_nonneg (M.pos i a j).le _) (hy _).le) (hy _).le


theorem SpectralRows.strict_iff : M.strict s ↔ M.value s < 1 := by
  constructor
  · rintro ⟨c,hc,h⟩
    apply (M.upper s hc).trans_lt
    obtain ⟨i,a,e⟩ := M.envelope_mem s c
    rw [e,div_lt_one (hc i)]
    exact h _ _
  intro h
  by_contra hm
  apply h.not_ge
  refine M.lower fun c hc => le_of_not_gt fun he => hm ⟨c,hc,fun i a => ?_⟩
  exact (div_lt_one (hc i)).mp ((M.le_envelope s c i a).trans_lt he)

theorem SpectralRows.alternative : 1 ≤ M.value s ↔ M.expands s := by
  let w (i : I) (a : A i) (j : I) :=
    ∑ b, if M.next i a b = j then (M.ratio i a b)^(-s) else 0
  have hw (i : I) (a : A i) (j : I) : 0 ≤ w i a j := by
    refine sum_nonneg fun b _ => ?_
    split
    · exact rpow_nonneg (M.pos i a b).le _
    exact le_rfl
  have e (i : I) (a : A i) (c : I → ℝ) :
      (∑ j, w i a j * c j) = M.row s c i a := by
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [SpectralRows.row]
  have g := row_alternative w hw
  simp_rw [e] at g
  rw [←not_lt,← M.strict_iff]
  exact (not_congr g).trans not_not

end
end Rigidity
