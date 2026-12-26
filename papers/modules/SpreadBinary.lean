import SpreadOrder

/-! The uniform law on the orbit of 2 satisfies every finite hypothesis. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders
open scoped Classical Pointwise
noncomputable section

def powers (q : ℕ) := (range (ord q)).image (fun i => (2:Sq q)^i)
def law (q : ℕ) (x : Sq q) := flag (x ∈ powers q)/(ord q:ℝ)
variable {q : ℕ} {x y : Sq q}

lemma mem_powers (h : exceptional q) : x ∈ powers q ↔ ∃ i : ℕ, (2:Sq q)^i = x := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact ⟨i,hi⟩
  rintro ⟨i,rfl⟩
  exact mem_image.mpr ⟨i % ord q,mem_range.mpr (Nat.mod_lt i (pos h)),
    (eq_pow h _ _).mpr (Nat.mod_modEq ..)⟩

lemma card_powers (h : exceptional q) : (powers q).card = ord q := by
  have inj : Set.InjOn (fun i => (2:Sq q)^i) (range (ord q)) := by
    intro i hi j hj e
    exact ((eq_pow h i j).mp e).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  rw [powers,card_image_of_injOn inj,card_range]

lemma closed (h : exceptional q) (hx : x ∈ powers q) (hy : y ∈ powers q) : x*y ∈ powers q := by
  obtain ⟨i,rfl⟩ := (mem_powers h).mp hx
  obtain ⟨j,rfl⟩ := (mem_powers h).mp hy
  exact (mem_powers h).mpr ⟨i+j,pow_add ..⟩

lemma units (h : exceptional q) (x : Sq q) (hx : x ∈ powers q) : IsUnit x := by
  obtain ⟨i,rfl⟩ := (mem_powers h).mp hx
  exact (finOrder h.1).isUnit.pow i

lemma scaled {R : Type} [CommRing R] {a z : R} {S : Finset R} (m : z ∈ scale a S) :
    ∃ u ∈ S, a*u = z := mem_image.mp m

lemma cancel (h : exceptional q) (hx : x ∈ powers q) : x*y ∈ powers q ↔ y ∈ powers q := by
  refine ⟨fun hxy => ?_,closed h hx⟩
  have le : scale x (powers q) ⊆ powers q := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := scaled hz
    exact closed h hx hu
  have eq : scale x (powers q) = powers q := eq_of_subset_of_card_le le
    (Nat.cast_le (α:=ℝ) |>.mp (scale_size (units h x hx) (powers q)).symm.le)
  have mem : x*y ∈ scale x (powers q) := by rwa [eq]
  obtain ⟨u,hu,e⟩ := scaled mem
  exact (units h x hx).mul_left_cancel e ▸ hu

variable [Fact q.Prime]

lemma inject (h : exceptional q) : Set.InjOn (red q) (powers q) := by
  intro x hx y hy e
  obtain ⟨i,rfl⟩ := (mem_powers h).mp hx
  obtain ⟨j,rfl⟩ := (mem_powers h).mp hy
  rw [map_pow,map_pow,map_ofNat] at e
  exact (eq_pow h _ _).mpr ((base_order h).pow_eq_pow_iff_modEq.mp e)

omit [Fact q.Prime] in
lemma positive (h : exceptional q) (x : Sq q) (hx : x ∈ powers q) : 0 < law q x := by
  have := pos h
  rw [law,yes hx];positivity

lemma prob (h : exceptional q) : Prob (law q) := by
  refine ⟨fun x => div_nonneg (nn _) (by positivity),?_⟩
  have pp := pos h
  unfold law
  simp_rw [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,incidence (subset_univ _),size,card_powers h,div_self (by positivity)]

theorem regular (h : exceptional q) : Regular (powers q) (law q) := by
  have eq : size (powers q) = ord q := by rw [size,card_powers h]
  refine ⟨by rw [eq];exact_mod_cast pos h,by rw [eq];exact_mod_cast (short h).le,
    units h,inject h,prob h,?_,?_⟩
  · intro x hx y
    rw [law,law,cancel h hx]
  intro z
  let S := univ.filter (fun x => red q x = z)
  have few : (S.filter (fun x => x ∈ powers q)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact inject h b d ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)
  unfold fibre law
  simp_rw [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,flag_sum,eq,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by unfold size;exact_mod_cast few) (by positivity)

theorem law_small (h : exceptional q) :
    ∃ m : ℕ, ∀ z, walk (law q) m z ≤ 2/(q:ℝ)^2 := by
  have a := positive h 1 ((mem_powers h).mpr ⟨0,pow_zero _⟩)
  have b := positive h 2 ((mem_powers h).mpr ⟨1,pow_one _⟩)
  simpa only [Nat.cast_pow] using mix_point (prob h) a b

end
end Spread.Binary
