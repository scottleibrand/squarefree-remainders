import StefChoices
namespace StefPrime
open scoped Classical
open Real Finset StefCount
noncomputable section
abbrev Family := Finset (Finset ℕ)
def wt (S : Finset ℕ) : ℝ := 1 / ((∏ p ∈ S, p : ℕ) : ℝ)
def mass (X : Family) := ∑ S ∈ X, wt S
lemma wt_nn (S : Finset ℕ) : 0 ≤ wt S := by unfold wt; positivity
lemma mass_nn (X : Family) : 0 ≤ mass X := sum_nonneg fun _ _ => wt_nn _

def grow (A t : ℝ) (X : Family) : Family :=
  X.biUnion fun S => (choices A t S).image (fun p => insert p S)

lemma grows {A t : ℝ} {X : Family} {T : Finset ℕ} (h : T ∈ grow A t X) :
    ∃ S ∈ X, ∃ p ∈ bin t, p ∉ S ∧ spaced A T ∧ T = insert p S := by
  obtain ⟨S,hS,hT⟩ := mem_biUnion.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
  obtain ⟨a,b,c⟩ := mem_filter.mp hp
  exact ⟨S,hS,p,a,b,c,rfl⟩

lemma quota {p : ℕ} (S B : Finset ℕ) (hp : p ∉ S) (hb : p ∈ B) :
    ((insert p S) ∩ B).card = (S ∩ B).card + 1 := by
  rw [show insert p S ∩ B = insert p (S ∩ B) by ext; simp; grind]
  exact card_insert_of_notMem (fun e => hp (mem_inter.mp e).1)

/-- Count incoming extensions by remembering which prime was last inserted.
Only the current bin contributes to the multiplicity. -/
theorem incoming (A t : ℝ) (X : Family) (r : ℕ)
    (hist : ∀ S ∈ X, (S ∩ bin t).card = r) :
    ∑ S ∈ X, wt S * reciprocal (choices A t S) ≤ (r+1:ℝ)*mass (grow A t X) := by
  let Y := grow A t X
  let U := X.sigma (choices A t)
  let V := Y.sigma (fun T => T ∩ bin t)
  let f : (Σ _ : Finset ℕ, ℕ) → (Σ _ : Finset ℕ, ℕ) := fun a => ⟨insert a.2 a.1,a.2⟩
  have inj : Set.InjOn f U := by
    rintro ⟨S,p⟩ hs ⟨T,q⟩ ht eq
    have h : p=q := congrArg (fun a : Σ _ : Finset ℕ, ℕ => a.2) eq
    subst q
    have h1 : insert p S = insert p T := congrArg Sigma.fst eq
    have e1 := (mem_filter.mp (mem_sigma.mp hs).2).2.1
    have e2 := (mem_filter.mp (mem_sigma.mp ht).2).2.1
    have e := congrArg (fun B : Finset ℕ => B.erase p) h1
    change p ∉ S at e1
    change p ∉ T at e2
    simp only [erase_insert e1,erase_insert e2] at e
    rw [e]
  have sub : U.image f ⊆ V := by
    intro a ha
    obtain ⟨⟨S,p⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_biUnion.mpr ⟨S,hs,mem_image.mpr ⟨p,hp,rfl⟩⟩,
      mem_inter.mpr ⟨mem_insert_self _ _,(mem_filter.mp hp).1⟩⟩
  calc
    _ = ∑ a ∈ U, wt (f a).1 := by
      unfold U
      rw [sum_sigma]
      apply sum_congr rfl
      intro S _
      rw [reciprocal,mul_sum]
      apply sum_congr rfl
      intro p hp
      change _ = wt (insert p S)
      rw [wt,wt,prod_insert (mem_filter.mp hp).2.1,Nat.cast_mul]
      ring
    _ = ∑ a ∈ U.image f, wt a.1 := by rw [sum_image inj]
    _ ≤ ∑ a ∈ V, wt a.1 := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => wt_nn _
    _ = _ := by
      unfold V Y mass
      rw [sum_sigma,mul_sum]
      apply sum_congr rfl
      intro T hT
      obtain ⟨S,hS,p,hp,fresh,_,rfl⟩ := grows hT
      change (∑ _ ∈ insert p S ∩ bin t, wt (insert p S)) = _
      rw [sum_const,nsmul_eq_mul,quota _ _ fresh hp,hist _ hS,Nat.cast_succ]

def loss (A t : ℝ) (k : ℕ) := fee A * 3^k / exp t
lemma loss_nn {A : ℝ} (ha : 1 < A) (t : ℝ) (k : ℕ) : 0 ≤ loss A t k :=
  div_nonneg (mul_nonneg (feePos ha).le (by positivity)) (exp_pos _).le

theorem transition {A : ℝ} (ha : 1 < A) (t : ℝ) (X : Family) (k r : ℕ)
    (old : ∀ S ∈ X, spaced A S ∧ S.card=k ∧ (S ∩ bin t).card=r) :
    mass X * (1-loss A t k) ≤ (r+1:ℝ)*mass (grow A t X) := by
  apply le_trans _ (incoming A t X r fun S h => (old S h).2.2)
  rw [mass,sum_mul]
  apply sum_le_sum
  intro S h
  obtain ⟨sep,eq,_⟩ := old S h
  rw [← eq]
  exact mul_le_mul_of_nonneg_left (available ha _ _ sep) (wt_nn _)

lemma accumulate {M M' F C E : ℝ} {r : ℕ}
    (f : 0 ≤ F) (c : 0 ≤ C) (e : 0 ≤ E) (pos : 0 ≤ M')
    (prior : 1-C ≤ F*M) (step : M*(1-E) ≤ (r+1:ℝ)*M') :
    1-(C+E) ≤ (F*(r+1:ℝ))*M' := by
  by_cases h : 1 ≤ E
  · exact le_trans (by linarith : 1-(C+E) ≤ 0) (by positivity)
  have a := mul_le_mul_of_nonneg_right prior (show 0 ≤ 1-E by linarith)
  have b := mul_le_mul_of_nonneg_left step f
  linarith only [a,b,mul_nonneg c e]
end
end StefPrime
#print axioms StefPrime.incoming
#print axioms StefPrime.transition
