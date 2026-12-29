import Rigidity.PressLoss

/-! All partition flags, also with simultaneous births, satisfy the pressure
inequality unconditionally. The construction can change representatives. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1))

theorem pressRow_eval (L : SplitRows k) (u v : Fin k) (x : Fin k → ℚ)
    (h : ∀ j, L.bit u j ≠ L.bit v j → x (L.left j) = x (L.right j)) : x u = x v := by
  have hs (j : Slot k) : (rowMap L x j.val • rowIndicator L j) u =
      (rowMap L x j.val • rowIndicator L j) v := by
    by_cases e : L.bit u j = L.bit v j
    · simp [rowIndicator,liftBits,e]
    simp [rowMap_apply,h j e]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (rowMap_remainder L x)
  have hu := congrFun hc u
  have hv := congrFun hc v
  simp only [Pi.smul_apply,smul_eq_mul,mul_one,Pi.sub_apply,Finset.sum_apply] at hu hv
  simp_rw [show ∀ i : Fin (k-1), rowMap L x i.val * rowIndicator L i u =
      rowMap L x i.val * rowIndicator L i v from hs] at hu
  linarith

theorem pressWitness_same {i : Slot k} {x : Fin k → ℚ}
    (h : ∀ j, splitAncestor P.L i j → x (P.L.left j) = x (P.L.right j))
    {u v : Fin k}
    (hu : ∀ j, j < i → P.L.bit (P.L.left i) j = P.L.bit u j)
    (hv : ∀ j, j < i → P.L.bit (P.L.left i) j = P.L.bit v j)
    (he : P.L.bit u i = P.L.bit v i) : x u = x v := by
  refine pressRow_eval P.L u v x fun j hj => ?_
  rcases lt_trichotomy i j with lt|rfl|gt
  · refine h j ⟨lt,fun z hz => ?_⟩
    cases eu : P.L.bit u j
    · have ev : P.L.bit v j = true := by simpa [eu] using Ne.symm hj
      exact (hv z hz).trans (P.inside j v ev z (lt_trans hz lt))
    exact (hu z hz).trans (P.inside j u eu z (lt_trans hz lt))
  · exact (hj he).elim
  exact (hj ((hu _ gt).symm.trans (hv _ gt))).elim

theorem pressLayout_pair {u v : Fin k} (huv : ∀ x ∈ F.V q, x u = x v)
    (i : Slot k) (hi : P.start i ≤ q) : P.L.bit u i = P.L.bit v i := by
  by_contra ne
  let S := univ.filter fun i : Slot k => P.start i ≤ q ∧ P.L.bit u i ≠ P.L.bit v i
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi,ne⟩⟩
  let j := S.min' hn
  have h := (mem_filter.mp (min'_mem _ hn)).2
  change P.start j ≤ q ∧ P.L.bit u j ≠ P.L.bit v j at h
  have he (t) (ht : t < j) : P.L.bit u t = P.L.bit v t := by
    by_contra e
    exact ht.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,
      (P.ordered ht.le).trans h.1,e⟩))
  obtain ⟨x,hx,hne,hw⟩ := P.witness j
  have eq := huv x (F.growing.monotone h.1 hx)
  have lt (t) (ht : t < j) : P.L.bit (P.L.left j) t = P.L.bit (P.L.right j) t :=
    P.L.off j t ht.ne
  cases eu : P.L.bit u j
  · have ev : P.L.bit v j = true := by simpa [eu] using Ne.symm h.2
    have hv := P.inside j v ev
    have hu (t) (ht : t < j) := (he t ht).trans (hv t ht)
    exact hne ((pressWitness_same P hw (fun _ _ => rfl) (fun t ht => (hu t ht).symm)
      ((P.L.first j).trans eu.symm)).trans (eq.trans (pressWitness_same P hw
        (fun t ht => (hv t ht).symm) lt (ev.trans (P.L.second j).symm))))
  have ev : P.L.bit v j = false := by simpa [eu] using Ne.symm h.2
  have hu := P.inside j u eu
  have hv (t) (ht : t < j) := (he t ht).symm.trans (hu t ht)
  exact hne ((pressWitness_same P hw (fun _ _ => rfl) (fun t ht => (hv t ht).symm)
    ((P.L.first j).trans ev.symm)).trans (eq.symm.trans (pressWitness_same P hw
      (fun t ht => (hu t ht).symm) lt (eu.trans (P.L.second j).symm))))

def pressPartition (V : RowSpace k) : Prop :=
  ∀ y : Fin k → ℚ, (∀ u v, (∀ x ∈ V, x u = x v) → y u = y v) → y ∈ V

theorem pressPartition_eq (hf : pressPartition (F.V q)) :
    F.V q = rowSpace P.L (pressAt P hk q).val := by
  refine le_antisymm (pressLayout_le P hk q) fun x hx => hf x fun u v huv => ?_
  exact pressRow_eval P.L u v x fun j h => hx j (not_lt.mp fun t =>
    h (pressLayout_pair P q huv j ((pressAt_iff P hk q j).mp t)))

theorem pressPartition_prefix {L : SplitRows k} (h : prefixRows L F.V) :
    pressPartition (F.V q) := by
  obtain ⟨n,h⟩ := h
  exact fun y hy => (h q y).mpr fun j hj => hy _ _ (fun x hx => (h q x).mp hx j hj)

include hk in
theorem pressureUpper_partition {a : ℝ}
    (hc : chargedEntropy F b) (ha : separatesBy F a)
    (hf : ∀ i, pressPartition (F.V i)) :
    ∃ (L : SplitRows k) (w : Fin k → ℝ),
      canonicalRows L ∧ splitProgram L w b ∧ ∀ v, a ≤ splitTime w b v := by
  obtain ⟨R⟩ := pressLayout_exists hk hc.2.2.1
  exact ⟨R.L,pressDur R hk b,R.inside,pressUpper_layout R hk hc ha (fun i p _ C =>
    pressPoint_full C R hk i (pressPartition_eq R hk i (hf i)))⟩


theorem pressPoint_independent {p : Prices k} (C : PressCuts p)
    (he : ∀ i, pressCommon P.L (F.V q) univ i = F.V q) :
    C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p := by
  have hm (s : Finset (Slot k)) (i : Slot k) : pressCommon P.L (F.V q) s i = F.V q := by
    refine le_antisymm (((pressCommon_subflag P.L s F i).2 q).2) ?_
    apply le_trans (he i).ge
    exact sup_le_sup (fun x hx => ⟨hx.1,fun j hj => hx.2 j
      (mem_inter.mpr ⟨mem_univ _,(mem_inter.mp hj).2⟩)⟩)
      (fun x hx => ⟨hx.1,fun j hj => hx.2 j
        (mem_inter.mpr ⟨mem_univ _,(mem_inter.mp hj).2⟩)⟩)
  have hs : ∀ x, F.law q x ≠ 0 → liftBits x ∈ F.V q :=
    fun x hx => by_contra fun hn => hx (F.supported q x hn)
  rw [pressBill_eq P.L C hs (F.total q) (fun _ _ => hm _ _)]
  exact pressBase_le P.L C (pressLaw_mem P hk q)

theorem pressDependent_fork (i : Slot k)
    (hne : pressCommon P.L (F.V q) univ i ≠ F.V q) :
    ∃ j t, i < j ∧ i < t ∧ j ≠ t ∧ P.start j ≤ q ∧ P.start t ≤ q := by
  have aux (d : Bool) : ∃ j ∈ pressChild P.L i d, P.start j ≤ q := by
    by_contra! no
    have hh : F.V q ≤ pressMask P.L (F.V q) (univ ∩ pressChild P.L i d) :=
      fun x hx => ⟨hx,fun j hj => P.frozen j q (no _ (mem_inter.mp hj).2) x hx⟩
    apply hne
    refine le_antisymm (((pressCommon_subflag P.L univ F i).2 q).2) ?_
    cases d
    · exact hh.trans le_sup_left
    exact hh.trans le_sup_right
  obtain ⟨j,hj,sj⟩ := aux false
  obtain ⟨t,ht,st⟩ := aux true
  refine ⟨j,t,((pressChild_mem _ _ _ _).mp hj).1.1,
    ((pressChild_mem _ _ _ _).mp ht).1.1,?_,sj,st⟩
  rintro rfl
  exact disjoint_left.mp (pressDisjoint P.L i) hj ht

theorem pressPoint_two {p : Prices k} (C : PressCuts p) (h : (pressAt P hk q).val ≤ 2) :
    C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p := by
  apply pressPoint_independent
  intro i
  by_contra hi
  obtain ⟨j,t,ij,it,ne,sj,st⟩ := pressDependent_fork P q i hi
  have jh := (pressAt_iff P hk q j).mpr sj
  have th := (pressAt_iff P hk q t).mpr st
  have : i.val < j.val := ij
  have : i.val < t.val := it
  exact ne (Fin.ext (by omega))

theorem pressureUpper_small (hk : 2 ≤ k) (hu : k ≤ 3) : pressureUpper k := by
  apply pressureUpper_of_point hk
  intro r F P q p _ C
  exact pressPoint_two P hk q C (by omega)

end
end Rigidity
