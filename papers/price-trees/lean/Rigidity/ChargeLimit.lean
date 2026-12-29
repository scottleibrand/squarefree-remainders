import Rigidity.EntropyTopology
import Rigidity.HullCompact

/-! Fix the spaces before taking limits. Each subflag inequality is closed. -/
namespace Rigidity
open Filter Finset Module
open scoped Classical Topology
noncomputable section

private theorem pin_finite {X : Type} {s : Set X} (hs : s.Finite) {P : X → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s, P x ε)
    (hm : ∀ x a b, a ≤ b → P x a → P x b) :
    ∃ x ∈ s, ∀ ε : ℝ, 0 < ε → P x ε := by
  obtain ⟨v,hv,_⟩ := h 1 zero_lt_one
  by_contra! hn
  choose! d hd hl using hn
  obtain ⟨i,hi,hmin⟩ := hs.toFinset.exists_min_image d
    ⟨v,hs.mem_toFinset.mpr hv⟩
  obtain ⟨x,hx,hp⟩ := h _ (hd i (hs.mem_toFinset.mp hi))
  exact hl x hx (hm x _ _ (hmin x (hs.mem_toFinset.mpr hx)) hp)

variable {k r : ℕ} {b a c : ℝ}

theorem approximateCharge_mono {F : LooseFlag k r} (hac : a ≤ c) (ha : approximateCharge F b a) :
    approximateCharge F b c :=
  ⟨ha.1,ha.2.1,fun W h t => (ha.2.2 W h t).trans (add_le_add_right hac _)⟩

private theorem spaces_finite (k r : ℕ) :
    (Set.range (fun F : LooseFlag k r => F.V)).Finite := by
  let S := Submodule.span ℚ '' {u | u ⊆ Set.range (@liftBits k)}
  have hS : S.Finite := (Set.finite_range _).finite_subsets.image _
  apply (Set.Finite.pi' (ι := Fin (r+1)) (fun _ => hS)).subset
  rintro _ ⟨F,rfl⟩ i
  exact ⟨_,Set.inter_subset_left,F.generated i⟩

theorem approximate_fixed {V : Fin (r+1) → RowSpace k} (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : LooseFlag k r, F.V = V ∧ approximateCharge F b ε) :
    ∃ F : LooseFlag k r, approximateCharge F b 0 := by
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  choose F hv hf using fun n => h (e n) (by unfold e; positivity)
  have ht (n) : (F n).time ∈ Set.univ.pi (fun _ => Set.Icc b 1) := fun i _ =>
    ⟨(hf n).1.trans ((F n).descending (Fin.le_last i)),((F n).timeRange i).2⟩
  have hq (n) : (F n).law ∈ Set.univ.pi (fun _ => probVectors (BitColumn k)) :=
    fun i _ => ⟨(F n).nonneg i,(F n).total i⟩
  obtain ⟨t,ht',f,hm,hf'⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq ht
  obtain ⟨q,hq',g,hn,hg⟩ :=
    (isCompact_univ_pi fun _ => probVectors_compact _).tendsto_subseq (fun n => hq (f n))
  let p := f ∘ g
  have tt : ∀ i, Tendsto (fun n => (F (p n)).time i) atTop (𝓝 (t i)) :=
    tendsto_pi_nhds.mp (hf'.comp hn.tendsto_atTop)
  have tq : ∀ i, Tendsto (fun n => (F (p n)).law i) atTop (𝓝 (q i)) :=
    tendsto_pi_nhds.mp hg
  let G : LooseFlag k r := {
    V := V
    aboveDiagonal := hv 0 ▸ (F 0).aboveDiagonal
    growing := hv 0 ▸ (F 0).growing
    generated := hv 0 ▸ (F 0).generated
    time := t
    timeRange := fun i => ⟨hb.trans_le (ht' i trivial).1,(ht' i trivial).2⟩
    descending := fun i j hij => le_of_tendsto_of_tendsto (tt j) (tt i)
      (Eventually.of_forall fun n => (F (p n)).descending hij)
    law := q
    nonneg := fun i => (hq' i trivial).1
    total := fun i => (hq' i trivial).2
    supported := fun i x hx => tendsto_nhds_unique (tendsto_pi_nhds.mp (tq i) x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        ((F (p n)).supported i x (by rwa [hv])).symm)) }
  refine ⟨G,(ht' (Fin.last r) trivial).1,?_,?_⟩
  · change separatesRows (V _)
    rw [← hv 0]
    exact (hf 0).2.1
  intro W hW hs
  have hs' (n : ℕ) (i) : diagonalLine k ≤ W i ∧ W i ≤ (F n).V i := by
    rw [hv]
    exact hs i
  let val (t : Fin (r+1) → ℝ) (q : Fin (r+1) → BitColumn k → ℝ) :=
    ∑ i, (t i - if h : i.val < r then t ⟨i.val+1,by omega⟩ else b) *
      (partitionEntropy (q i) (fun x y => liftBits x - liftBits y ∈ W i) -
        ((finrank ℚ (V i) - finrank ℚ (W i) : ℕ):ℝ))
  have hv' : Tendsto (fun n => val (F (p n)).time (F (p n)).law)
      atTop (𝓝 (val t q)) := by
    unfold val
    refine tendsto_finsetSum _ fun i _ => Tendsto.mul ((tt i).sub ?_)
      ((((partitionEntropy_continuous (coset_equiv (W i))).tendsto _).comp
        (tq i)).sub tendsto_const_nhds)
    by_cases hi : i.val < r
    · simp only [hi,↓reduceDIte]; exact tt _
    simp only [hi,↓reduceDIte]; exact tendsto_const_nhds
  have he : Tendsto (fun n => e (p n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hm.comp hn).tendsto_atTop
  apply ge_of_tendsto (hv'.add he)
  refine Eventually.of_forall fun n => ?_
  have hn' := (hf (p n)).2.2 W hW (hs' _)
  rw [hv] at hn'
  exact hn'

theorem charge_limit (h : looseNecessity k) (hb : 0 < b) (hbc : b < c)
    (hc : fgkGood k c) : ∃ r : ℕ, ∃ F : LooseFlag k r, approximateCharge F b 0 := by
  obtain ⟨r,_,hr⟩ := pin_finite (Set.finite_Iic k)
    (P := fun r e => ∃ F : LooseFlag k r, approximateCharge F b e)
    (h b c hb hbc hc) (by
      rintro r a b hab ⟨F,hF⟩
      exact ⟨F,approximateCharge_mono hab hF⟩)
  obtain ⟨V,_,hV⟩ := pin_finite (spaces_finite k r)
    (P := fun V e => ∃ F : LooseFlag k r, F.V = V ∧ approximateCharge F b e)
    (by
      intro ε he
      obtain ⟨F,hF⟩ := hr ε he
      exact ⟨F.V,⟨F,rfl⟩,F,rfl,hF⟩)
    (by
      rintro V a b hab ⟨F,hv,hF⟩
      exact ⟨F,hv,approximateCharge_mono hab hF⟩)
  exact ⟨r,approximate_fixed hb hV⟩

end
end Rigidity
