import TowellSignedStatement

/-! Add c both to the inputs and to every shift, then restore all
original labels by subtracting c from the shift component. -/
namespace TowellSigned
open TowellSignedStatement Finset Filter
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section

variable {P : Finset ℕ} {H : Finset ℤ} {h : ℤ} {b c N p t n X T : ℕ} {F : Score}

def enough (c : ℕ) (H : Finset ℤ) := ∀ h ∈ H, 0 ≤ h+(c:ℤ)
def shift (c : ℕ) (h : ℤ) := (h+(c:ℤ)).toNat
def moved (c : ℕ) (H : Finset ℤ) := H.image (shift c)
def restore (c : ℕ) (s : TowellStatement.Labels) : Labels :=
  s.image fun x => (x.1,(x.2:ℤ)-c)
def score (c : ℕ) (F : Score) : TowellStatement.Score := fun s => F (restore c s)

lemma choose_offset (H : Finset ℤ) : ∃ c, enough c H := by
  refine ⟨H.sup (fun h => (-h).toNat),fun h hh => ?_⟩
  have u := le_sup (f:=fun h : ℤ => (-h).toNat) hh
  omega

lemma shift_eq (big : enough c H) (m : h ∈ H) : (shift c h:ℤ) = h+(c:ℤ) :=
  Int.toNat_of_nonneg (big _ m)

lemma shift_mod (big : enough c H) (m : h ∈ H) (p n : ℕ) :
    shift c h ≡ n+c [MOD p^2] ↔ h ≡ (n:ℤ) [ZMOD ↑(p^2:ℕ)] := by
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Int.modEq_iff_dvd,
    Nat.cast_add,shift_eq big m,add_sub_add_right_eq_sub]

lemma input (big : enough c H) (P : Finset ℕ) (n : ℕ) :
    restore c (TowellStatement.observed P (moved c H) (n+c)) = observed P H n := by
  ext ⟨p,h⟩
  rw [restore,mem_image]
  constructor
  · rintro ⟨⟨q,a⟩,m,e⟩
    simp only [TowellStatement.observed,mem_filter,mem_product] at m
    obtain ⟨⟨hq,ha⟩,eq⟩ := m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    simp only [Prod.mk.injEq,shift_eq big hz,add_sub_cancel_right] at e
    obtain ⟨rfl,rfl⟩ := e
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hz⟩,(shift_mod big hz _ _).mp eq⟩
  intro m
  simp only [observed,mem_filter,mem_product] at m
  obtain ⟨⟨hp,hh⟩,eq⟩ := m
  refine ⟨(p,shift c h),mem_filter.mpr ⟨mem_product.mpr
      ⟨hp,mem_image_of_mem _ hh⟩,(shift_mod big hh p n).mpr eq⟩,?_⟩
  simp [shift_eq big hh]

lemma transfer (big : enough c H) (P : Finset ℕ) (b N : ℕ) (F : Score) :
    TowellStatement.sample P (moved c H) (b+c) N (score c F) = sample P H b N F := by
  apply sum_congr rfl
  intro i _
  rw [show b+c+2*i=b+2*i+c by omega,score,input big]

lemma rotate_row (big : enough c H) (p t : ℕ) :
    restore c (TowellStatement.row (moved c H) p ((t+c)%(p^2))) = row H p t := by
  have eq : TowellStatement.row (moved c H) p ((t+c)%(p^2)) =
      TowellStatement.row (moved c H) p (t+c) := by
    ext ⟨q,a⟩
    by_cases e : q = p
    · simp [TowellStatement.row,TowellStatement.observed,e,Nat.ModEq]
    simp [TowellStatement.row,TowellStatement.observed,Ne.symm e]
  rw [eq]
  exact input big {p} t

end
end TowellSigned
