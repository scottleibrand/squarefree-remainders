import TwinSupport
import TranslateBase

/-! A finite observability model. At p we record the residue when
it belongs to the selected mask. All other residues look alike.
The score may be any bounded function of the complete record. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

abbrev Masks := ℕ → Finset ℕ
abbrev Record := Finset (ℕ × ℕ)
abbrev Test := Record → ℝ

def Valid (k : ℕ) (f : Masks) (P : Finset ℕ) :=
  Primes P ∧ ∀ p ∈ P, f p ⊆ range (p^k)
def Bounded (F : Test) (B : ℝ) := ∀ s, |F s| ≤ B
def emit (k : ℕ) (f : Masks) (P : Finset ℕ) (n : ℕ) : Record :=
  (P.filter fun p => n%(p^k) ∈ f p).image (fun p => (p,n%(p^k)))
def put (p t : ℕ) (F : Test) : Test := fun s => F (insert (p,t) s)
def change (p t : ℕ) (F : Test) : Test := put p t F - F

def ideal (k : ℕ) (f : Masks) (P : Finset ℕ) (F : Test) : ℝ :=
  if hp : P.Nonempty then
    let p := P.max' hp
    let Q := P.erase p
    (1 - (f p).card/(p:ℝ)^k)*ideal k f Q F +
      (∑ t ∈ f p, ideal k f Q (put p t F))/(p:ℝ)^k
  else F ∅
termination_by P.card
decreasing_by all_goals exact card_erase_lt_of_mem (max'_mem P hp)

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

lemma Valid.sub (h : Valid k f P) (s : Q ⊆ P) : Valid k f Q :=
  ⟨h.1.sub s,fun q hq => h.2 q (s hq)⟩

lemma Bounded.diff (h : Bounded F B) (p t : ℕ) : Bounded (change p t F) (2*B) :=
  fun s => (abs_sub _ _).trans ((add_le_add (h (insert (p,t) s)) (h s)).trans_eq (two_mul B).symm)

lemma Bounded.nonneg (h : Bounded F B) : 0 ≤ B := (abs_nonneg _).trans (h ∅)

lemma ideal_zero (k : ℕ) (f : Masks) (F : Test) : ideal k f ∅ F = F ∅ := by
  rw [ideal, dite_eq_right (by simp)]

lemma ideal_step (k : ℕ) (f : Masks) (F : Test) (top : ∀ q ∈ P, q < p) :
    ideal k f (insert p P) F = (1 - (f p).card/(p:ℝ)^k)*ideal k f P F +
      (∑ t ∈ f p, ideal k f P (put p t F))/(p:ℝ)^k := by
  have h := insert_nonempty p P
  have e : (insert p P).max' h = p := by
    apply le_antisymm _ (le_max' _ _ (mem_insert_self ..))
    obtain eq|u := mem_insert.mp (max'_mem _ h)
    · exact eq.le
    exact (top _ u).le
  rw [ideal,dite_eq_left h]
  simp only [e,erase_insert (show p ∉ P from fun u => (top p u).false)]

lemma ideal_sub (k : ℕ) (f : Masks) (P : Finset ℕ) (F G : Test) :
    ideal k f P (F-G) = ideal k f P F - ideal k f P G := by
  induction P using induction_on_max generalizing F G with
  | empty => simp [ideal_zero]
  | insert p P top ih =>
    have e (t : ℕ) : put p t (F-G) = put p t F - put p t G := rfl
    simp only [ideal_step _ _ _ top,e,ih,sum_sub_distrib]
    ring

lemma ideal_diff (k : ℕ) (f : Masks) (F : Test) (top : ∀ q ∈ P, q < p) :
    ideal k f (insert p P) F = ideal k f P F +
      ∑ t ∈ f p, ideal k f P (change p t F)/(p:ℝ)^k := by
  rw [ideal_step k f F top]
  simp only [change,ideal_sub,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma ideal_le (v : Valid k f P) (h : Bounded F B) : |ideal k f P F| ≤ B := by
  induction P using induction_on_max generalizing F with
  | empty => rw [ideal_zero];exact h ∅
  | insert p P top ih =>
    have sub := v.sub (subset_insert p P)
    have pp := (v.1 p (mem_insert_self ..)).pos
    have w : ((f p).card:ℝ) ≤ (p:ℝ)^k := by
      exact_mod_cast (card_le_card (v.2 p (mem_insert_self ..))).trans_eq (card_range _)
    have a : 0 ≤ 1 - (f p).card/(p:ℝ)^k :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr w)
    rw [ideal_step _ _ _ top]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg a,abs_div,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^k)]
    have u : |∑ t ∈ f p, ideal k f P (put p t F)| ≤ (f p).card*B := by
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans (b:=∑ _ ∈ f p, B)
      · exact sum_le_sum (fun t _ => ih sub (fun s => h (insert (p,t) s)))
      rw [sum_const,nsmul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih sub h) a)
      (div_le_div_of_nonneg_right u (by positivity))).trans_eq (by ring)

end
end PairBound.Law
