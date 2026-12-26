import PairFullGeometry

/-! Round both signed counting inputs at the same power of R. -/
namespace PairFull
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section
variable {P H S : Finset ℕ} {k R T Y b N X n a c B : ℕ} {F : Test}

def Ready (T Y R : ℕ) :=
  Grid T Y R ∧ ordinary (R^(Y+T)) (R^(Y+2)) ∧ reflected (R^(Y+T)) (R^(Y+2))

lemma ready (tp : 0 < T) (gap : 3*T ≤ 2*Y)
    (ratio : ((Y:ℝ)+T)*(5/8:ℝ) = Y) (o : PairInput.Positive (5/8)) (r : PairMirror.Positive) :
    ∀ᶠ R : ℕ in atTop, Ready T Y R := by
  have pos : 0 < (↑(Y+T:ℕ):ℝ) := by positivity
  let δ := 1 / (↑(Y+T:ℕ):ℝ)
  have exact' : (↑(Y+T:ℕ):ℝ)*(5/8+δ) = ↑(Y+1:ℕ) := by
    rw [mul_add,show (↑(Y+T:ℕ):ℝ)*δ = 1 by unfold δ;field_simp,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,ratio]
  obtain ⟨C,_,e⟩ := o δ (by unfold δ;positivity)
  obtain ⟨D,_,f⟩ := r δ (by unfold δ;positivity)
  obtain ⟨N,good⟩ := eventually_atTop.mp (e.and f)
  filter_upwards [Far.scales tp gap,eventually_ge_atTop N,eventually_ge_atTop ⌈C⌉₊,
    eventually_ge_atTop ⌈D⌉₊] with R grid large cp dp
  obtain ⟨u,v⟩ := good _ (large.trans (Nat.le_self_pow (show Y+T ≠ 0 by omega) R))
  have cut {A : ℝ} {d : ℕ} (cap : ⌈A⌉₊ ≤ R)
      (h : (d:ℝ) ≤ A*(↑(R^(Y+T):ℕ):ℝ)^(5/8+δ)) : d ≤ R^(Y+2) := by
    rw [PairInput.exact_power exact'] at h
    have high := (Nat.le_ceil A).trans (Nat.cast_le.mpr cap)
    rw [pow_succ' R (Y+1)]
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg _))
  exact ⟨grid,fun a b ab S obs => cut cp (u a b ab S obs),fun m mh S obs => cut dp (v m mh S obs)⟩

def observed (T Y R X n : ℕ) (H : Finset ℕ) :=
  found T Y R X (H.image (fold X n))

lemma gather (h : Ready T Y R) (ratio : ((Y:ℝ)+T)*(5/8:ℝ) = Y)
    (cap : H.card ≤ R) (small : ∀ a ∈ H, a ≤ R^(Y+T))
    (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    (obs : ∀ n ∈ S, observed T Y R (R^(Y+T)) n H) :
    S.card ≤ R^(Y+11) := by
  let X := R^(Y+T)
  let cond (n : ℕ) (p : ℕ × ℕ) := p.1 ≠ p.2 ∧ event X n p.1 p.2
  apply (select (H ×ˢ H) cond (R^(Y+2)*4) _ _).trans
  · rw [card_product,← sq]
    have big : 4 ≤ R := le_trans (by decide : 4 ≤ 100) h.1.rp
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left (R^(Y+2)) big) (Nat.pow_le_pow_left cap 2)).trans
    rw [← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right h.1.one (by omega)
  · intro n m
    obtain ⟨u,um,v,vm,q,r,le,j⟩ := obs n m
    obtain ⟨a,am,rfl⟩ := mem_image.mp um
    obtain ⟨b,bm,rfl⟩ := mem_image.mp vm
    exact ⟨(a,b),mem_product.mpr ⟨am,bm⟩,fun eq => j.distinct h.1 le_rfl
      (congrArg (fold X n) eq),PairInput.actual ratio le_rfl le j⟩
  intro p pm V vs t
  rcases V.eq_empty_or_nonempty with e|⟨n,m⟩
  · simp [e]
  obtain ⟨pa,pb⟩ := mem_product.mp pm
  exact four h.2.1 h.2.2 (small _ pa) (small _ pb) (t n m).1 (fun n m => sz n (vs m))
    (fun n m => (t n m).2)

#print axioms ready
#print axioms gather
end
end PairFull
