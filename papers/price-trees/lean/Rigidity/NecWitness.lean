import Rigidity.NecDual
import Rigidity.ProblemOne
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


structure NecRanked (v : Fin (r+1) → BitColumn k) : Prop where
  above : ∀ i, diagonalLine k < necSpan v i
  grows : StrictMono (necSpan v)
  generated : ∀ i, span ℚ (Set.range (@liftBits k) ∩ (necSpan v i : Set (Fin k → ℚ))) =
    necSpan v i
  sep : separatesRows (necSpan v (Fin.last r))

theorem nec_rank_length (hv : NecRanked v) : r ≤ k := by
  let f (j : Fin (r+1)) := finrank ℚ (necSpan v j)
  have h : StrictMono f := fun _ _ h => finrank_lt_finrank_of_lt (hv.grows h)
  have h1 : ∀ j, j.val ≤ f j := by
    intro j
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (h (Fin.castSucc_lt_succ)))
  have h2 := finrank_le (necSpan v (Fin.last r))
  rw [finrank_pi,Fintype.card_fin] at h2
  exact (h1 (Fin.last r)).trans h2

def necHull (x : ℕ → BitColumn k) (A : Finset ℕ) (u : ℕ) :=
  diagonalLine k ⊔ span ℚ (liftBits ∘ x '' {n | n ∈ A ∧ u ≤ n})

def necPivots (x : ℕ → BitColumn k) (A : Finset ℕ) :=
  A.filter fun m => liftBits (x m) ∉ necHull x A (m+1)

variable {x : ℕ → BitColumn k}

theorem nec_generate {V : RowSpace k} {u : ℕ}
    (hd : diagonalLine k ≤ V)
    (hv : ∀ m ∈ necPivots x A, u ≤ m → liftBits (x m) ∈ V) :
    ∀ m ∈ A, u ≤ m → liftBits (x m) ∈ V := by
  intro m hm hu
  by_contra h
  let Z := A.filter (fun n => u ≤ n ∧ liftBits (x n) ∉ V)
  have hz : Z.Nonempty := ⟨m,mem_filter.mpr ⟨hm,hu,h⟩⟩
  let j := Z.max' hz
  obtain ⟨hj,hju,hjn⟩ := mem_filter.mp (show j ∈ Z from max'_mem Z hz)
  have he : necHull x A (j+1) ≤ V := by
    apply sup_le hd
    apply span_le.mpr
    rintro _ ⟨n,⟨hn,hle⟩,rfl⟩
    change liftBits (x n) ∈ V
    by_contra hn'
    have hne : n ∈ Z := mem_filter.mpr ⟨hn,by omega,hn'⟩
    exact Nat.not_lt_of_ge (show n ≤ j from le_max' Z n hne) hle
  exact hjn (hv j (mem_filter.mpr ⟨hj,fun e => hjn (he e)⟩) hju)

theorem nec_pivot_list (hk : 2 ≤ k)
    (hsep : ∀ i j, i ≠ j → ∃ m ∈ A, liftBits (x m) i ≠ liftBits (x m) j) :
    ∃ (r : ℕ) (a : Fin (r+1) → ℕ), StrictAnti a ∧
       (∀ i, a i ∈ necPivots x A) ∧ ∀ m ∈ necPivots x A, ∃ i, a i = m := by
  let P := necPivots x A
  have hne : P.Nonempty := by
    obtain ⟨m,hm,hij⟩ := hsep ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    by_contra he
    have h := nec_generate (x:=x) (V:=diagonalLine k) (u:=0) le_rfl
      (fun j hj _ => (he ⟨j,hj⟩).elim) m hm (Nat.zero_le _)
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h
    apply hij; rw [←hc]; rfl
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hne).ne'
  let f := P.orderIsoOfFin hr
  refine ⟨r,fun i => (f i.rev).val,?_,fun i => (f i.rev).property,?_⟩
  · intro i j h
    exact f.strictMono (Fin.rev_lt_rev.mpr h)
  · intro m hm
    obtain ⟨i,hi⟩ := f.surjective ⟨m,hm⟩
    exact ⟨i.rev,by simp [hi]⟩

theorem nec_ranked {a : Fin (r+1) → ℕ}
    (hsep : ∀ i j, i ≠ j → ∃ m ∈ A, liftBits (x m) i ≠ liftBits (x m) j)
    (ha : StrictAnti a) (hin : ∀ i, a i ∈ necPivots x A)
    (hall : ∀ m ∈ necPivots x A, ∃ i, a i = m) : NecRanked (x ∘ a) := by
  let u := x ∘ a
  have elem (i j : Fin (r+1)) (hj : j ≤ i) : liftBits (u j) ∈ necSpan u i :=
    mem_sup_right (subset_span ⟨j,hj,rfl⟩)
  have hg (i) : diagonalLine k ≤ necSpan u i := le_sup_left
  constructor
  · intro i
    exact lt_of_le_not_ge (hg i) (fun h => (mem_filter.mp (hin i)).2
      (mem_sup_left (h (elem i i le_rfl))))
  · intro i j hij
    have hs : necSpan u i ≤ necSpan u j := by
      refine sup_le (hg j) (span_le.mpr ?_)
      rintro _ ⟨l,hl,rfl⟩
      exact elem _ _ ((Set.mem_Iic.mp hl).trans hij.le)
    have he : necSpan u i ≤ necHull x A (a j + 1) := by
      refine sup_le le_sup_left (span_le.mpr ?_)
      rintro _ ⟨l,hl,rfl⟩
      exact mem_sup_right (subset_span ⟨a l,⟨(mem_filter.mp (hin l)).1,
        ha ((Set.mem_Iic.mp hl).trans_lt hij)⟩,rfl⟩)
    exact lt_of_le_not_ge hs (fun h => (mem_filter.mp (hin j)).2 (he (h (elem j j le_rfl))))
  · intro i
    refine le_antisymm (span_le.mpr Set.inter_subset_right) (sup_le (span_le.mpr ?_) (span_le.mpr ?_))
    · rintro _ (rfl : _ = _)
      exact subset_span ⟨⟨fun _ => true,by ext; simp [liftBits]⟩,hg i (subset_span (Set.mem_singleton _))⟩
    · rintro _ ⟨j,hj,rfl⟩
      exact subset_span ⟨⟨u j,rfl⟩,elem i j hj⟩
  intro i j hij
  obtain ⟨m,hm,he⟩ := hsep i j hij
  refine ⟨_,nec_generate (x:=x) (hg _) ?_ m hm (Nat.zero_le _),he⟩
  intro l hl _
  obtain ⟨p,rfl⟩ := hall l hl
  exact elem _ _ (Fin.le_last p)

theorem nec_witness {c D : ℝ} (he : indexedEvent k c D A) :
    ∃ x : ℕ → BitColumn k,
      (∀ i j, i ≠ j → ∃ m ∈ A, liftBits (x m) i ≠ liftBits (x m) j) ∧
      (∀ m : ℕ, (m:ℝ) < D^c → liftBits (x m) = 0) ∧
      (∑ m ∈ A, (m:ℚ) • liftBits (x m)) ∈ diagonalLine k := by
  obtain ⟨U,s,hi,hU⟩ := he
  let x (m : ℕ) (j : Fin k) := decide (m ∈ U j)
  refine ⟨x,?_,?_,mem_span_singleton.mpr ⟨s,?_⟩⟩
  · intro i j hij
    by_contra! h
    apply hij; apply hi; ext m
    constructor
    · intro hm; by_contra hn
      simpa [liftBits,x,hm,hn] using h m ((hU i).1 m hm).1
    · intro hm; by_contra hn
      simpa [liftBits,x,hm,hn] using h m ((hU j).1 m hm).1
  · intro m hm
    ext j
    have hh : m ∉ U j := fun h => hm.not_ge ((hU j).1 m h).2.1
    simp [x,liftBits,hh]
  · ext j
    have h : A.filter (fun m => m ∈ U j) = U j := by
      ext m; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => ((hU j).1 m h).1)
    have e := (hU j).2
    have he' : (s:ℚ) = ∑ m ∈ A.filter (fun m => m ∈ U j), (m:ℚ) := by
      rw [h,← Nat.cast_sum,e]
    simpa [Finset.sum_apply,Pi.smul_apply,liftBits,x,smul_eq_mul,sum_filter] using he'


def necTimes {N : ℕ} (h : Fin (r+1) → Fin (N+1)) (i : Fin (r+1)) : ℝ :=
  ((h i).val:ℝ) / N

theorem nec_sample_exists (hk : 2 ≤ k) {N : ℕ} (hN : 0 < (N:ℝ))
    {b c : ℝ} (hbc : b < c) (hc : 2 ≤ N*c)
    (hA : A ⊆ ambient (exp N)) (he : indexedEvent k c (exp N) A) :
    ∃ (r : ℕ) (_ : r ≤ k) (v : Fin (r+1) → BitColumn k)
      (h : Fin (r+1) → Fin (N+1)), NecRanked v ∧ Antitone (necTimes h) ∧
      b ≤ necTimes h (Fin.last r) ∧ Nonempty (NecSample v (necTimes h) b N A) := by
  obtain ⟨x,hsp,hx,hs⟩ := nec_witness he
  obtain ⟨r,a,ha,hin,hall⟩ := nec_pivot_list hk hsp
  have hr := nec_ranked hsp ha hin hall
  have ho (i) : a i ∈ A := (mem_filter.mp (hin i)).1
  have hlo (i) : exp (N*c) ≤ a i := by
    by_contra! h
    rw [exp_mul] at h
    apply (mem_filter.mp (hin i)).2
    rw [hx _ h]; exact zero_mem _
  have hp (i) : (0:ℝ) < a i := (exp_pos _).trans_le (hlo i)
  have hlog (i) : 2 ≤ log (a i) := le_trans hc ((le_log_iff_exp_le (hp i)).mpr (hlo i))
  have hu (i) : log (a i) ≤ N := (log_le_iff_le_exp (hp i)).mpr
    ((Nat.cast_le.mpr (mem_Icc.mp (hA (ho i))).2).trans (Nat.floor_le (exp_pos _).le))
  let h : Fin (r+1) → Fin (N+1) := fun i => ⟨⌈log (a i)⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr (hu i))⟩
  have eq (i) : (N:ℝ)*necTimes h i = (⌈log (a i)⌉₊:ℝ) := mul_div_cancel₀ _ hN.ne'
  have upper (i) : (a i:ℝ) ≤ exp (N*necTimes h i) :=
    (log_le_iff_le_exp (hp i)).mp (by rw [eq]; exact Nat.le_ceil _)
  have ht : Antitone (necTimes h) := by
    intro i j hij
    apply le_of_mul_le_mul_left _ hN
    rw [eq,eq]
    exact Nat.cast_le.mpr (Nat.ceil_mono (log_le_log (hp _) (Nat.cast_le.mpr (ha.antitone hij))))
  have hl : b ≤ necTimes h (Fin.last r) :=
    hbc.le.trans (le_of_mul_le_mul_left (exp_le_exp.mp ((hlo _).trans (upper _))) hN)
  refine ⟨r,nec_rank_length hr,x ∘ a,h,hr,ht,hl,⟨a,x,ha.injective,ho,
    fun _ => rfl,upper,?_,?_,?_,?_,hs⟩⟩
  · intro i
    have h1 : 2 ≤ (a i:ℝ) :=
      (by linarith [exp_one_gt_d9] : 2 ≤ exp 1).trans ((exp_le_exp.mpr (by linarith)).trans (hlo i))
    have he' := Nat.ceil_lt_add_one (show 0 ≤ log (a i) by linarith [hlog i])
    rw [eq]
    refine le_trans (exp_le_exp.mpr (show (⌈log (a i)⌉₊:ℝ)-2 ≤ log (a i)-1 by linarith)) ?_
    rw [exp_sub,exp_log (hp i),div_le_iff₀ (exp_pos _)]
    nlinarith [exp_one_gt_d9]
  · intro m hm hgt
    refine nec_generate (x:=x) le_rfl ?_ m hm le_rfl
    intro u hu hh
    obtain ⟨p,rfl⟩ := hall u hu
    exact False.elim (hgt.not_ge ((Nat.cast_le.mpr (hh.trans (ha.antitone (Fin.zero_le p)))).trans (upper 0)))
  · intro m _ hle
    have hlt := hle.trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hbc hN))
    rw [exp_mul] at hlt
    rw [hx _ hlt]; exact zero_mem _
  intro m hm i hcell
  refine nec_generate (x:=x) le_sup_left ?_ m hm le_rfl
  intro u hu hh
  obtain ⟨p,rfl⟩ := hall u hu
  have hpi : p ≤ i := by
    by_contra! hip
    exact hcell.1.not_ge ((Nat.cast_le.mpr hh).trans ((upper p).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (nec_next_upper ht hip) hN.le))))
  exact mem_sup_right (subset_span ⟨p,hpi,rfl⟩)
end
end Rigidity
