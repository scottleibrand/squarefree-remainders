import Rigidity.SpectralTrace

/-! Prefix trees give canonical split rows, with one leaf for the
all-left path and one for each possible last right turn. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {W : Slot k → List Bool} {i j : Slot k}

theorem spectral_mismatch {u v : List Bool} (hu : ¬ u <+: v) (hv : ¬ v <+: u) :
    ∃ p : List Bool, ∃ a b : Bool, p ++ [a] <+: u ∧ p ++ [b] <+: v ∧ a ≠ b := by
  induction u generalizing v with
  | nil => simp at hu
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      by_cases e : a = b
      · subst b
        obtain ⟨p,c,d,hc,hd,hne⟩ := ih (v:=v) (by simpa using hu) (by simpa using hv)
        exact ⟨a :: p,c,d,by simpa using hc,by simpa using hd,hne⟩
      exact ⟨[],a,b,by simp,by simp,e⟩

theorem spectral_prefix_child {u v : List Bool} {a b : Bool} (ha : u ++ [a] <+: v)
    (hb : u ++ [b] <+: v) : a = b := by
  have g := spectral_common_prefix ha hb (by simp)
  simpa using g.eq_of_length (by simp)

theorem spectral_prefix_ne {u v : List Bool} {a : Bool} (ha : u ++ [a] <+: v) :
    u ≠ v := by
  rintro rfl
  have g := ha.length_le
  simp at g

theorem spectral_prefix_cases {u v w : List Bool} {b : Bool}
    (h : u ++ [b] <+: w) (hv : v <+: w) (hn : ¬ v <+: u) :
    u ++ [b] <+: v := by
  apply spectral_common_prefix h hv
  have ht : u.length < v.length :=
    lt_of_not_ge fun he => hn (spectral_common_prefix hv ((List.prefix_append _ _).trans h) he)
  simpa using ht

def spectralEnd (W : Slot k → List Bool) : Option (Slot k) → List Bool
  | none => []
  | some i => W i ++ [true]

def spectralBit (W : Slot k → List Bool) (x : Option (Slot k)) (j : Slot k) :=
  decide (W j ++ [true] <+: spectralEnd W x)

theorem spectralBit_mem {x : Option (Slot k)} :
    spectralBit W x i = true ↔ W i ++ [true] <+: spectralEnd W x := by
  simp [spectralBit]

theorem spectralBit_self (W : Slot k → List Bool) (i : Slot k) :
    spectralBit W (some i) i = true := spectralBit_mem.mpr (List.prefix_refl _)

theorem spectralBit_left (W : Slot k → List Bool) (i : Slot k) :
    spectralBit W none i = false := by simp [spectralBit,spectralEnd]

theorem spectralBit_inj (hin : Function.Injective W) :
    Function.Injective (spectralBit W) := by
  rintro (_|i) (_|j) he
  · rfl
  · have h := congrFun he j
    rw [spectralBit_left,spectralBit_self] at h;contradiction
  · have h := congrFun he i
    rw [spectralBit_left,spectralBit_self] at h;contradiction
  have h : W i ++ [true] <+: W j ++ [true] :=
    spectralBit_mem.mp (show spectralBit W (some j) i = true by rw [←he,spectralBit_self])
  have g : W j ++ [true] <+: W i ++ [true] :=
    spectralBit_mem.mp (show spectralBit W (some i) j = true by rw [he,spectralBit_self])
  exact congrArg some (hin (by simpa using h.eq_of_length_le g.length_le))

theorem spectral_repr (hcl : ∀ i u, u <+: W i → ∃ j, W j = u)
    (i : Slot k) : ∃ x, ∀ j, spectralBit W x j = true ↔ W j ++ [true] <+: W i := by
  suffices ∀ w : List Bool, w <+: W i → ∃ x, ∀ j,
      spectralBit W x j = true ↔ W j ++ [true] <+: w from this _ (List.prefix_refl _)
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨none,fun j => spectralBit_mem⟩
  | append_singleton u b ih =>
    intro h
    have hu := (List.prefix_append _ _).trans h
    cases b
    · obtain ⟨x,hx⟩ := ih hu
      refine ⟨x,fun j => (hx j).trans ⟨fun e => e.trans (List.prefix_append _ _),?_⟩⟩
      intro e
      rcases spectral_prefix_snoc e with he|he
      · have h := congrArg List.reverse he
        simp at h
      exact he
    obtain ⟨j,rfl⟩ := hcl i u hu
    exact ⟨some j,fun t => spectralBit_mem⟩


theorem spectral_less (ho : ∀ i j, W i <+: W j → i ≠ j → i < j)
    (h : W i ++ [true] <+: W j) : i < j :=
  ho i j ((List.prefix_append _ _).trans h) (fun e => spectral_prefix_ne h (congrArg W e))

theorem spectral_connect (ho : ∀ i j, W i <+: W j → i ≠ j → i < j)
    (l : Slot k → Option (Slot k))
    (hl : ∀ i j, spectralBit W (l i) j = true ↔ W j ++ [true] <+: W i)
    (f : Option (Slot k) → ℕ) (hf : ∀ i, f (l i) = f (some i)) (x : Option (Slot k)) :
    f x = f none := by
  suffices ∀ i, f (some i) = f none by cases x; rfl; apply this
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [←hf]
    cases he : l i with
    | none => rfl
    | some j =>
      exact ih j (spectral_less ho ((hl i j).mp (by rw [he,spectralBit_self])))

theorem spectral_early {x : Option (Slot k)} (ho : ∀ i j, W i <+: W j → i ≠ j → i < j)
    (h : W i ++ [true] <+: spectralEnd W x) (hj : j < i) :
    spectralBit W x j = true ↔ W j ++ [true] <+: W i := by
  rw [spectralBit_mem]
  have hi := (List.prefix_append _ _).trans h
  refine ⟨fun g => spectral_prefix_cases g hi ?_, fun g => g.trans hi⟩
  intro h'
  exact hj.not_ge (ho _ _ h' hj.ne').le

theorem spectral_labels_of_bits {L : SplitRows k} (hin : Function.Injective W)
    (hcl : ∀ i u, u <+: W i → ∃ j, W j = u)
    (ho : ∀ i j, W i <+: W j → i ≠ j → i < j)
    (hc : canonicalRows L)
    (h : ∀ i j, L.bit (L.left j) i = true ↔ W i ++ [true] <+: W j) :
    SpectralLabels L W := by
  refine ⟨hc,hin,hcl,?_,h⟩
  intro i j
  constructor
  · intro g
    refine ⟨?_,g.1.ne⟩
    by_contra hx
    have hn : ¬ W j <+: W i := fun e => g.1.not_ge (ho _ _ e g.1.ne').le
    obtain ⟨p,a,b,ha,hb,hne⟩ := spectral_mismatch hx hn
    have hp := (List.prefix_append _ _).trans ha
    obtain ⟨t,rfl⟩ := hcl i p hp
    have hti := ho _ _ hp (fun e => spectral_prefix_ne ha (congrArg W e))
    have he (x : Slot k) (c : Bool) (hc : W t ++ [c] <+: W x) :
        L.bit (L.left x) t = c := by
      cases c
      · apply Bool.eq_false_iff.mpr
        exact fun e => Bool.false_ne_true (spectral_prefix_child hc ((h _ _).mp e))
      exact (h _ _).mpr hc
    exact hne ((he i _ ha).symm.trans ((g.2 _ hti).trans (he j _ hb)))
  rintro ⟨hij,hne⟩
  refine ⟨ho _ _ hij hne,fun u hu => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [h,h]
  refine ⟨fun e => e.trans hij,fun e => spectral_prefix_cases e hij ?_⟩
  exact fun g => hu.not_ge (ho _ _ g hu.ne').le


private theorem spectralRows_nonzero (hk : 1 ≤ k) (hin : Function.Injective W)
    (hcl : ∀ i u, u <+: W i → ∃ j, W j = u)
    (ho : ∀ i j, W i <+: W j → i ≠ j → i < j) :
    ∃ L : SplitRows k, SpectralLabels L W := by
  let e : Option (Slot k) ≃ Fin k := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_option,Fintype.card_fin]; omega)
  choose l hl using spectral_repr hcl
  let L : SplitRows k := {
    left := fun i => e (l i)
    right := fun i => e (some i)
    bit := fun x => spectralBit W (e.symm x)
    distinct := (spectralBit_inj hin).comp e.symm.injective
    first := by
      intro i
      rw [e.symm_apply_apply]
      apply Bool.eq_false_iff.mpr
      intro h
      exact (spectral_less ho ((hl _ _).mp h)).false
    second := by intro i; rw [e.symm_apply_apply,spectralBit_self]
    off := by
      intro i j h
      rw [e.symm_apply_apply,e.symm_apply_apply]
      apply Bool.eq_iff_iff.mpr
      rw [hl,spectralBit_mem]
      constructor
      · exact fun g => g.trans (List.prefix_append _ _)
      intro g
      rcases spectral_prefix_snoc g with he|he
      · exact (h (hin (by simpa using he))).elim
      exact he
    connected := by
      intro f hf x y
      have hc := spectral_connect ho l hl (f ∘ e) hf
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      exact (hc u).trans (hc v).symm }
  refine ⟨L,spectral_labels_of_bits hin hcl ho ?_ ?_⟩
  · intro i u hu j hj
    change spectralBit W (e.symm u) j = spectralBit W (e.symm (e (l i))) j
    rw [e.symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    rw [hl]
    exact spectral_early ho (spectralBit_mem.mp hu) hj
  intro i j
  change spectralBit W (e.symm (e (l j))) i = true ↔ _
  rw [e.symm_apply_apply,hl]

theorem spectralLabels_exists (W : Slot k → List Bool) (hin : Function.Injective W)
    (hcl : ∀ i u, u <+: W i → ∃ j, W j = u)
    (ho : ∀ i j, W i <+: W j → i ≠ j → i < j) :
    ∃ L : SplitRows k, SpectralLabels L W := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · let L : SplitRows 0 := {
      left := fun i => Fin.elim0 i
      right := fun i => Fin.elim0 i
      bit := fun x => Fin.elim0 x
      distinct := fun {x} => Fin.elim0 x
      first := fun i => Fin.elim0 i
      second := fun i => Fin.elim0 i
      off := fun i => Fin.elim0 i
      connected := fun _ _ i => Fin.elim0 i }
    exact ⟨L,fun i => Fin.elim0 i,hin,hcl,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact spectralRows_nonzero h hin hcl ho

end
end Rigidity
