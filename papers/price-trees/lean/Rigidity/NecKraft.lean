import Rigidity.NecLaw
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


theorem nec_kraft {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (f : I → J) (p : J → ℝ) (q : X → ℝ) (E : I → X → Prop)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    (hi : ∀ i j x, E i x → E j x → f i = f j → i = j) :
    ∑ i, p (f i) * (∑ x, if E i x then q x else 0) ≤ ∑ j, p j := by
  simp_rw [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine le_trans ?_ (le_of_eq (show (∑ x, (∑ j, p j)*q x) = ∑ j,p j by rw [←mul_sum,h1,mul_one]))
  refine sum_le_sum fun x _ => ?_
  rw [←sum_filter,←sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hq x)
  have he : Set.InjOn f (↑(univ.filter fun i => E i x)) :=
    fun i ei j ej => hi i j x (mem_filter.mp ei).2 (mem_filter.mp ej).2
  rw [←sum_image he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hp _)

theorem nec_erase_many {D : ℝ} {U : Finset ℕ} (hA : A ⊆ ambient D) (hu : U ⊆ A) :
    atomWeight (ambient D) (A \ U) =
    (∏ m ∈ U, ((m:ℝ)-1)) * atomWeight (ambient D) A := by
  induction U using Finset.induction_on generalizing A with
  | empty => simp
  | @insert m U hm ih =>
    obtain ⟨h1,h2⟩ := insert_subset_iff.mp hu
    have hh : U ⊆ A.erase m := fun x hx =>
      mem_erase.mpr ⟨fun h => hm (h ▸ hx),h2 hx⟩
    have e : A \ insert m U = A.erase m \ U := by ext; simp; tauto
    rw [e,ih ((erase_subset _ _).trans hA) hh,atomWeight_erase hA h1,prod_insert hm]; ring

theorem nec_erase_sample {D : ℝ} (w : NecSample v t b T A) (hA : A ⊆ ambient D) :
    atomWeight (ambient D) A * exp (∑ p, (T*t p-2)) ≤
    atomWeight (ambient D) (necRest w) := by
  have hsub : univ.image w.a ⊆ A := image_subset_iff.mpr fun _ _ => w.active _
  rw [necRest,nec_erase_many hA hsub,exp_sum,prod_image w.inj.injOn,mul_comm]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (by intros; positivity)
    (fun p _ => w.lower p)) (atomWeight_nonneg _ _)

def necCost (z : Fin (r+1) → BitColumn k → ℕ) (W : Fin (r+1) → RowSpace k) :=
  ∑ i, ((∑ y, z i y : ℕ):ℝ)*partitionEntropy (necLaw (z i)) (necEq (W i))

theorem nec_record_bound {D : ℝ}
    (hc : necDualBound k C) (hr : r ≤ k)
    (ht : Antitone t) (ht0 : 0 ≤ t (Fin.last r)) (hT : 0 < T)
    (hw : Monotone W) (hd : ∀ i, diagonalLine k ≤ W i)
    (Ω : Finset (Finset ℕ)) (hΩ : ∀ a : ↥Ω, a.val ⊆ ambient D)
    (hs : ∀ a : ↥Ω, (a.val.card:ℝ) ≤ 2*T)
    (w : ∀ a : ↥Ω, NecSample v t b T a.val)
    (z : Fin (r+1) → BitColumn k → ℕ)
    (hz : ∀ a : ↥Ω, necHist (ambient D) (w a) = z) :
    ∑ a ∈ Ω, atomWeight (ambient D) a ≤
      exp (necFee k T C + necCost z W - T * ∑ p, necCharge v W t p) := by
  let S := ambient D
  let J := ↥S.powerset × (∀ p, Fin (necMod v t W T C p))
  let X := Fin (r+1) → ↥S → BitColumn k
  let P := fun j : J => atomWeight S j.1.val
  let Q := fun x : X => ∏ i, ∏ m, necLaw (z i) (x i m)
  let E := fun (a : ↥Ω) (x : X) => ∀ i m, necFactor (w a) W i m.val (x i m)
  have sub (a : ↥Ω) : necRest (w a) ⊆ S := sdiff_subset.trans (hΩ a)
  let f := fun a : ↥Ω =>
    ((⟨necRest (w a),mem_powerset.mpr (sub a)⟩ : ↥S.powerset),necKey (w a) W C)
  have hq : ∀ x, 0 ≤ Q x := fun _ =>
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => nec_nonneg _ _
  have hQ : ∑ x, Q x = 1 := by
    have he : ∏ i, ∏ _m : ↥S, ∑ y, necLaw (z i) y = 1 := by simp [nec_total]
    simp_rw [Fintype.prod_sum] at he
    exact he
  have hqc (a : ↥Ω) : (∑ x, @ite ℝ (E a x) (Classical.propDecidable _) (Q x) 0) = exp (-necCost z W) := by
    rw [necCost,←sum_neg_distrib,exp_sum]
    have hh (i : Fin (r+1)) :=
      nec_factor_total S (w a) i (z i) (congrFun (hz a) i) W
    simp_rw [←neg_mul,←hh]
    simp_rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [Q,E,prod_ite_zero]
  have inject (a a' : ↥Ω) (x : X) (ha : E a x) (ha' : E a' x) (he : f a = f a') :
      a = a' := by
    have eq : necRest (w a) = necRest (w a') := congrArg (fun j : J => j.1.val) he
    refine Subtype.ext (nec_recover hc ht ht0 hT hw hd (w a) (w a') (hs a) eq (congrArg Prod.snd he) ?_)
    intro m hm i hi
    let m' : ↥S := ⟨m,sub a hm⟩
    have h := (W i).sub_mem (ha i m' ⟨hm,hi⟩) (ha' i m' ⟨eq ▸ hm,hi⟩)
    rwa [sub_sub_sub_cancel_right] at h
  have hp : ∀ j : J, 0 ≤ P j := fun _ => atomWeight_nonneg _ _
  have h := nec_kraft f P Q E hp hq hQ inject
  have hs' : (∑ j, P j) =
      (Fintype.card (∀ p, Fin (necMod v t W T C p)):ℝ) := by
    unfold P J
    rw [Fintype.sum_prod_type_right]
    have e : ∑ B : ↥S.powerset, atomWeight S B.val = 1 := by
      rw [sum_coe_sort,atomWeight_total]
    simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have h0 := (h.trans hs'.le).trans (nec_key_card hc hr ht ht0 hT v W)
  let Y := (∑ p, (T*t p-2)) - necCost z W
  have hm : (∑ a ∈ Ω, atomWeight S a)*exp Y ≤
      exp (necFee k T C + ∑ p, ((T*t p-2) - T*necCharge v W t p)) := by
    apply le_trans _ h0
    rw [←sum_coe_sort,sum_mul]
    apply sum_le_sum
    intro a _
    unfold Y; rw [sub_eq_add_neg,exp_add,←mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (nec_erase_sample (w a) (hΩ a)) (exp_pos _).le)
      (le_of_eq (congrArg (fun y => P (f a) * y) (hqc a).symm))
  apply le_of_mul_le_mul_right _ (exp_pos Y)
  apply hm.trans
  rw [←exp_add,exp_le_exp,sum_sub_distrib,←mul_sum]
  unfold Y
  linarith

end
end Rigidity
