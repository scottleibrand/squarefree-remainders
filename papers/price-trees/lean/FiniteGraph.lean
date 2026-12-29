import Critical

/-! The positive eigenvector criterion for a finite collection of unordered
types. The identification of the two children may vary at every vertex. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {d K δ : ℝ} {α : Type} [Fintype α]

structure Presentation (α : Type) (p : Word → ℝ) where
  state : Word → α
  child : α → Bool → α
  rate : α → Bool → ℝ
  orient : Word → Bool
  root : p [] = 1
  next : ∀ w b, state (w++[b]) = child (state w) (b ^^ orient w)
  price : ∀ w b, p (w++[b]) = p w * rate (state w) (b ^^ orient w)

namespace Presentation
variable (L : Presentation α p)

def Eigen (d : ℝ) (h : α → ℝ) :=
  ∀ a, (L.rate a false)^(-d)*h (L.child a false) +
       (L.rate a true)^(-d)*h (L.child a true) = h a

include L in
theorem finite : finiteRates p := by
  let e := Fintype.equivFin (α × Bool)
  refine ⟨_,fun i => L.rate (e.symm i).1 (e.symm i).2,
    fun w b => e (L.state w,b ^^ L.orient w),fun w b => ?_⟩
  simpa only [Equiv.symm_apply_apply] using L.price w b

theorem current (H : Growth p) (hd : 0 < d)
    (h : α → ℝ) (pos : ∀ a, 0 < h a) (E : L.Eigen d h) :
    ∃ μ lo hi, Current p μ d lo hi := by
  classical
  have ne : (univ : Finset α).Nonempty := ⟨L.state [],mem_univ _⟩
  obtain ⟨a,_,low⟩ := univ.exists_min_image h ne
  obtain ⟨b,_,high⟩ := univ.exists_max_image h ne
  let c := h (L.state [])
  have hp : 0 < c := pos _
  refine ⟨fun w => (p w)^(-d)*h (L.state w) / c, h a / c, h b / c, hd,
    div_pos (pos _) hp, div_pos (pos _) hp, ?_, ?_, ?_, ?_⟩
  · rw [L.root,one_rpow,one_mul,div_self hp.ne']
  · intro w
    have pr (i : Bool) : 0 ≤ L.rate (L.state w) (i ^^ L.orient w) := by
      have f := H.pos (w++[i])
      rw [L.price] at f
      exact (pos_of_mul_pos_right f (H.pos w).le).le
    simp only [L.price,L.next,mul_rpow (H.pos w).le (pr _),mul_assoc,←add_div,←mul_add]
    cases L.orient w
    · simp [E (L.state w)]
    · simp [add_comm,E (L.state w)]
  · intro w
    rw [div_mul_eq_mul_div,mul_comm (h a)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (low _ (mem_univ _)) (rpow_nonneg (H.pos _).le _)) hp.le
  · intro w
    rw [div_mul_eq_mul_div,mul_comm (h b)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (high _ (mem_univ _)) (rpow_nonneg (H.pos _).le _)) hp.le

theorem no_eigen (H : Growth p) (pass : Pass p) (hd : 0 < d)
    (Y : SlopeBounds p δ) (hK : 0 < K) (pr : Prices p d K)
    (h : α → ℝ) (pos : ∀ a, 0 < h a) : ¬L.Eigen d h := by
  intro E
  obtain ⟨_,_,_,G⟩ := L.current H hd h pos E
  exact G.infinite H pass Y hK pr L.finite

end Presentation
#print axioms Presentation.current
#print axioms Presentation.no_eigen
end
end Ties
