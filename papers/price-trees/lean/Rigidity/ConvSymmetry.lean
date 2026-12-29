import Rigidity.ConvMove

/-! A sorted optimizer is invariant on events visible in the complete
difference vector under every invertible symmetry of the suffixes.
This does not assert uniqueness of the raw law on columns. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {Q : X → X → Prop} {q : X → ℝ} {F : X → X}

private def obs (Q : X → X → Prop) (x : X) : Set X := {y | Q x y}

omit [Fintype X] in
private theorem obs_eq (hQ : Equivalence Q) {x y : X} : obs Q x = obs Q y ↔ Q x y := by
  constructor
  · intro e
    have h : y ∈ obs Q x := e.symm ▸ (show y ∈ obs Q y from hQ.refl _)
    exact h
  intro h
  ext z
  exact ⟨fun hz => hQ.trans (hQ.symm h) hz,fun hz => hQ.trans h hz⟩

private theorem obs_entropy (hQ : Equivalence Q) (q : X → ℝ) :
    partitionEntropy q Q = ∑ a, negMulLog (finitePush (obs Q) q a) := by
  have e := partitionEntropy_push (obs Q) q Eq
  rw [show (fun x y => obs Q x = obs Q y) = Q from funext fun _ =>
    funext fun _ => propext (obs_eq hQ)] at e
  rw [← e,partitionEntropy,← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [negMulLog_eq_neg]
  congr 3
  unfold blockMass
  rw [sum_eq_single_of_mem a ha]
  · simp
  · intro y _ h; simp [Ne.symm h]

theorem event_push {Y : Type} [Fintype Y] (q : X → ℝ) (f : X → Y) (S : Y → Prop) :
    eventMass (finitePush f q) S = eventMass q (fun x => S (f x)) := by
  unfold eventMass
  rw [← sum_fiberwise univ f (fun x => if S (f x) then q x else 0)]
  refine sum_congr rfl fun y _ => ?_
  unfold finitePush
  rw [ite_sum_zero]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

private theorem obs_half (q : X → ℝ) (F : X → X) (Q : X → X → Prop) (a : Set X) :
    finitePush (obs Q) (transportLaw q F (1/2)) a =
      (1/2:ℝ) • finitePush (obs Q) q a + (1/2:ℝ) • finitePush (obs Q) (finitePush F q) a := by
  simp only [finitePush,transportLaw,smul_eq_mul,sum_add_distrib,← mul_sum]
  ring

private theorem obs_push (_hQ : Equivalence Q) (q : X → ℝ)
    (hF : ∀ x y, Q (F x) (F y) ↔ Q x y) :
    partitionEntropy (finitePush F q) Q = partitionEntropy q Q := by
  rw [partitionEntropy_push]
  congr 1
  exact funext fun _ => funext fun _ => propext (hF ..)

private theorem obs_half_gain (hQ : Equivalence Q) (hq : q ∈ probVectors X)
    (hF : ∀ x y, Q (F x) (F y) ↔ Q x y) :
    partitionEntropy q Q ≤ partitionEntropy (transportLaw q F (1/2)) Q ∧
    (partitionEntropy q Q = partitionEntropy (transportLaw q F (1/2)) Q →
     finitePush (obs Q) q = finitePush (obs Q) (finitePush F q)) := by
  let u := finitePush (obs Q) q
  let v := finitePush (obs Q) (finitePush F q)
  have hu (a) : 0 ≤ u a := sum_nonneg (fun x _ => hq.1 x)
  have hv (a) : 0 ≤ v a := sum_nonneg (fun x _ => sum_nonneg (fun y _ => hq.1 y))
  have e : (∑ a, ((1/2:ℝ) • negMulLog (u a) + (1/2:ℝ) • negMulLog (v a))) = partitionEntropy q Q := by
    simp only [smul_eq_mul,sum_add_distrib,← mul_sum,u,v,← obs_entropy hQ,obs_push hQ q hF]
    ring
  have h (a) (_ : a ∈ univ) :
      (1/2:ℝ) • negMulLog (u a) + (1/2:ℝ) • negMulLog (v a) ≤
        negMulLog (finitePush (obs Q) (transportLaw q F (1/2)) a) := by
    rw [obs_half]
    exact concaveOn_negMulLog.2 (hu a) (hv a) (by norm_num) (by norm_num) (by norm_num)
  rw [← e,obs_entropy hQ]
  refine ⟨sum_le_sum h,fun he => ?_⟩
  funext a
  have heq := (sum_eq_sum_iff_of_le h).mp he a (mem_univ a)
  rw [obs_half] at heq
  by_contra hne
  exact (strictConcaveOn_negMulLog.2 (hu a) (hv a) hne
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num) (by norm_num)).ne heq


private theorem event_eq_obs (hQ : Equivalence Q) (q : X → ℝ) (A : X → Prop)
    (hA : ∀ x y, Q x y → A x → A y) :
    eventMass q A = eventMass (finitePush (obs Q) q) (fun s => ∃ x, A x ∧ obs Q x = s) := by
  rw [event_push]
  congr 1
  funext x
  exact propext ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ => hA y x ((obs_eq hQ).mp e) h⟩

variable {k : ℕ} {L : SplitRows k} {i : Fin k} {p : Prices k}
  {τ : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ}

theorem optimal_invariant (v : Slot k) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (S : BitColumn k → BitColumn k) (E : BitColumn k → Prop)
    (hsupp : ∀ x, supportedBits L (initialSplits i) x → supportedBits L (initialSplits i) (S x))
    (hS : ∀ n x y, tailObservation L τ n (S x) (S y) ↔ tailObservation L τ n x y)
    (hE : ∀ x y, tailObservation L τ 0 x y → E x → E y) :
    eventMass q E = eventMass q (fun x => E (S x)) := by
  have hr : transportLaw q S (1/2) ∈ splitLaws L i.val := by
    refine ⟨transportLaw_prob hq.1 (by norm_num) (by norm_num) S, fun x hx => ?_⟩
    have hzero : finitePush S q x = 0 := by
      rw [finitePush,sum_filter]
      refine sum_eq_zero fun y _ => ?_
      split
      case isFalse => rfl
      rename_i e
      by_contra hy
      exact hx (e ▸ supported_iff.mp (hsupp _ (support_nz hq hy)))
    simp [transportLaw,hzero,hq.2 x hx]
  have ht (n) : Equivalence (tailObservation L τ n) :=
    ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
      fun h e j hj => (h j hj).trans (e j hj)⟩
  have hh (n) := obs_half_gain (ht n) hq.1 (hS n)
  have he := full_entropy_optimal v hp hs hq hm hr (fun n => (hh n).1)
  rw [← event_push q S E,event_eq_obs (ht 0) q E hE,event_eq_obs (ht 0) (finitePush S q) E hE]
  rw [(hh 0).2 he]


/-- A symmetry may first permute the later histories. -/
theorem optimal_injection (v : Slot k) (hp : ∀ j, 0 < p j)
    (hs : ∀ a b, p a < p b → τ a < τ b) (hq : q ∈ splitLaws L i.val)
    (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p)
    (S F : BitColumn k → BitColumn k) (E D : BitColumn k → Prop)
    (hsupp : ∀ x, supportedBits L (initialSplits i) x → supportedBits L (initialSplits i) (S x))
    (hS : ∀ n x y, tailObservation L τ n (S x) (S y) ↔ tailObservation L τ n x y)
    (hSS : Function.Involutive S)
    (hE : ∀ x y, tailObservation L τ 0 x y → E x → E y)
    (hf : ∀ x, supportedBits L (initialSplits i) x → supportedBits L (initialSplits i) (F x))
    (hlater : ∀ x, tailObservation L τ ((τ v).val + 1) (S x) (F x))
    (hmap : ∀ x, E x → ∀ y, tailObservation L τ (τ v).val (F x) y → D y)
    (hinj : ∀ n ≤ (τ v).val, ∀ x, E x → ∀ y, E y →
      tailObservation L τ n (F x) (F y) → tailObservation L τ n x y) :
    eventMass q E ≤ eventMass q D := by
  let A := fun x => E (S x) ∧ supportedBits L (initialSplits i) (S x)
  have he : eventMass q E = eventMass q A := by
    rw [optimal_invariant v hp hs hq hm S E hsupp hS hE]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : q x = 0
    · simp [hx]
    simp [A,hsupp x (support_nz hq hx)]
  rw [he]
  refine optimal_transport v hp hs hq hm (fun x => F (S x)) A D
    (fun x hx => hf _ hx.2) ?_ (fun x hx => hmap _ hx.1) ?_
  · intro x _
    simpa only [hSS x] using hlater (S x)
  intro n hn x hx y hy hxy
  exact (hS n x y).mp (hinj n hn _ hx.1 _ hy.1 hxy)

end
end Rigidity
