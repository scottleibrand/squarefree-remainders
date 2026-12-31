import TripleFill
import TripleCells

namespace TripleCount
open Finset Real Filter
open scoped Classical
noncomputable section

/-- The map from an occupied prime to its cell is injective on a filling. -/
lemma liftFree {S I : Tiles} {w : ℝ} {r : ℕ → ℕ} {f : ℕ → ℝ}
    (inj : Set.InjOn r S) (sub : S.image r ⊆ I) (h : Free w I f) :
    Free w S (f ∘ r) := by
  intro U hu V hv W hw uv uw vw
  have un {X Y : Tiles} (hx : X ⊆ S) (hy : Y ⊆ S) (ne : X ≠ Y) :
      X.image r ≠ Y.image r := by
    intro e
    have back {B C : Tiles} (hb : B ⊆ S) (hc : C ⊆ S) (eq : B.image r = C.image r) :
        B ⊆ C := by
      intro b hB
      have k := mem_image_of_mem r hB
      rw [eq] at k
      obtain ⟨c,hC,ec⟩ := mem_image.mp k
      exact inj (hc hC) (hb hB) ec ▸ hC
    exact ne (Subset.antisymm (back hx hy e) (back hy hx e.symm))
  have q := h _ ((image_mono r hu).trans sub) _ ((image_mono r hv).trans sub)
    _ ((image_mono r hw).trans sub) (un hu hv uv) (un hu hw uw) (un hv hw vw)
  rw [sum_image (inj.mono hu),sum_image (inj.mono hv),sum_image (inj.mono hw)] at q
  exact q

def Mesh (a b : ℕ → ℝ) (r : ℕ → ℕ) (L : ℝ) : Prop :=
  ∀ i, L^4 ≤ a i ∧ exp (-3*L)/2 ≤ b i-a i ∧ b i-a i ≤ 2*exp (-3*L) ∧
    ∀ p ∈ cell (a i) (b i), r p = i

def good (a b : ℕ → ℝ) (A : ℝ) (N : ℕ) (L : ℝ) (I : Tiles) :=
  (I.card:ℝ) ≤ (exp L)^2 ∧ (∑ i ∈ I, b i) ≤ log N / 4 ∧
  ∃ f : ℕ → ℝ, (∀ i ∈ I, a i ≤ f i ∧ f i ≤ b i) ∧ Free (log A + 1) I f

lemma fillSafe {a b r L} (m : Mesh a b r L) (hl : 4 ≤ exp L)
    {I S A N} (g : good a b A N L I)
    (hs : S ∈ fillings (fun i => cell (a i) (b i)) I) :
    Free (log A) S (fun p => log p) ∧ ∑ p ∈ S, log p ≤ log N / 4 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  have lab (i) (hi : i ∈ I) : r (x i hi) = i :=
    (m i).2.2.2 _ (mem_pi.mp hx i hi)
  have inj : Set.InjOn r ↑(picks I x) := by
    intro p hp q hq e
    obtain ⟨⟨i,hi⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨j,hj⟩,_,rfl⟩ := mem_image.mp hq
    change r (x i hi) = r (x j hj) at e
    rw [lab i hi,lab j hj] at e
    subst j
    rfl
  have eq : (picks I x).image r = I := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨⟨j,hj⟩,_,rfl⟩ := mem_image.mp hp
      exact (lab j hj).symm ▸ hj
    · intro hi
      exact mem_image.mpr ⟨x i hi,mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩,lab i hi⟩
  have bound (p) (hp : p ∈ picks I x) : a (r p) ≤ log p ∧ log p ≤ b (r p) := by
    obtain ⟨⟨i,hi⟩,_,rfl⟩ := mem_image.mp hp
    simp only [lab]
    obtain ⟨_,l,u⟩ := cellSpec (mem_pi.mp hx i hi)
    have pos := (exp_pos _).trans l
    exact ⟨(le_log_iff_exp_le pos).mpr l.le,(log_le_iff_le_exp pos).mpr u⟩
  obtain ⟨hc,sz,f,loc,hf⟩ := g
  constructor
  · have err : ∑ p ∈ picks I x, |(f ∘ r) p - log p| ≤ 1/2 := by
      calc
        _ ≤ ∑ _p ∈ picks I x, 2*exp (-3*L) := by
          refine sum_le_sum fun p hp => ?_
          have u := loc (r p) (eq ▸ mem_image_of_mem r hp)
          have v := bound p hp
          simp only [Function.comp_apply,abs_le]
          constructor <;> linarith [(m (r p)).2.2.1]
        _ = (I.card:ℝ) * (2*exp (-3*L)) := by
          rw [sum_const,nsmul_eq_mul,← card_image_iff.mpr inj,eq]
        _ ≤ exp L ^ 2 * (2*exp (-3*L)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 / exp L := by
          rw [neg_mul,exp_neg,show exp (3*L) = exp L ^ 3 by simpa using exp_nat_mul L 3];field_simp
        _ ≤ _ := by rw [div_le_iff₀ (exp_pos _)];linarith
    have res := perturb (liftFree inj eq.le hf) err
    rwa [show log A + 1 - 2 * (1/2) = log A by ring] at res
  · rw [← eq,sum_image inj] at sz
    exact (sum_le_sum (fun p hp => (bound p hp).2)).trans sz

def volume (a b : ℕ → ℝ) (I : Tiles) := ∏ i ∈ I, log (b i/a i)

theorem lowerMesh : ∀ᶠ L : ℝ in atTop, ∀ {a b r}, Mesh a b r L →
    ∀ {A : ℝ} {N : ℕ}, 1 < A → 2 ≤ N → 128*A ≤ log N →
    ∀ F : Finset Tiles, (∀ I ∈ F, good a b A N L I) →
    (N:ℝ)/(4*log N) * (∑ I ∈ F, volume a b I) ≤
      exp (12/exp L) * (exceptions A N).card := by
  filter_upwards [cells, eventually_ge_atTop 4] with L h hl
  intro a b r m A N ha hn big F ok
  have le : 4 ≤ exp L := by linarith [add_one_le_exp L]
  let P := fun i => cell (a i) (b i)
  have dis : ∀ i j p, p ∈ P i → p ∈ P j → i=j :=
    fun i j p hi hj => ((m i).2.2.2 p hi).symm.trans ((m j).2.2.2 p hj)
  have result := countFillings dis ha hn big F (fun _ _ hp => (cellSpec hp).1)
    (fun I hi _ hs => fillSafe m le (ok I hi) hs)
  have hN := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N)
  apply le_trans _ (mul_le_mul_of_nonneg_left result (exp_pos _).le)
  rw [mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro I hi
  have lb (i : ℕ) : 0 < a i := lt_of_lt_of_le (by positivity : 0 < L^4) (m i).1
  have wd (i : ℕ) : 0 < b i - a i := lt_of_lt_of_le (by positivity) (m i).2.1
  have nn (i : ℕ) : 0 ≤ log (b i / a i) :=
    log_nonneg (by rw [le_div_iff₀ (lb i)];linarith [wd i])
  refine joint I (fun i => log (b i/a i)) (fun i => recip (a i) (b i)) (exp L)
    (exp_pos _) (ok I hi).1 (fun i _ => nn i)
    (fun i _ => sum_nonneg fun p _ => by positivity) ?_
  intro i _
  have v := (h _ _ _ (m i).1 rfl (m i).2.1 (m i).2.2.1).1
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at v
  apply v.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun p _ => by positivity)
  rw [exp_le_exp,div_eq_mul_inv,← exp_nat_mul,← exp_neg]
  push_cast
  linarith [show b i-a i ≤ 2*exp (-(3*L)) by rw [←neg_mul];exact (m i).2.2.1]
end
end TripleCount
#print axioms TripleCount.fillSafe
#print axioms TripleCount.lowerMesh
