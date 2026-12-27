import SmoothOptimal

/-! Permit controlled repetitions only in the last stage of the example. -/
namespace Protected.Plant
open Finset Real Moment
open scoped Classical
noncomputable section

def pool (q : ℕ) (S : Finset ℕ) := range q ∪ S.image (q+·)
def period (q m : ℕ) (t : ℕ → ℕ) (i : ℕ) := if i < q then q*t (i/m) else i-q
def phase (q B : ℕ) (a : ℕ → ℕ) (i : ℕ) := if i < q then B*i else a (i-q)
def limCopies (β : ℝ) (p : ℕ) := ⌊exp (β*log p)⌋₊

variable {q B m p y : ℕ} {t a : ℕ → ℕ} {S T : Finset ℕ} {β : ℝ}

lemma members {i : ℕ} (hi : i ∈ pool q S) (u : ¬ i < q) : i-q ∈ S := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp hi).resolve_left (mt mem_range.mp u))
  simpa using hj

lemma old_mem {j : ℕ} (q : ℕ) (h : j ∈ S) : q+j ∈ pool q S :=
  mem_union_right _ (mem_image_of_mem _ h)

lemma radix (cap : q ≤ T.card * m) (pos : 0 < m) {i : ℕ} (hi : i < q) :
    i/m ∈ range T.card :=
  mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_le cap))

lemma count_last (cap : q ≤ T.card*m) (pos : 0 < m) (pr : q.Prime) (cop : q.Coprime B)
    (h : Block B T S a) (inj : Set.InjOn t ↑(range T.card))
    {r} (dvd : q ∣ r) :
    ((pool q S).filter (fun i => period q m t i = r)).card ≤ m := by
  let G := (pool q S).filter (fun i => period q m t i = r)
  have lt (i) (hi : i ∈ G) : i < q := by
    obtain ⟨u,w⟩ := mem_filter.mp hi
    by_contra ng
    rw [period,ite_eq_right ng] at w
    have z := (h.rows _ (members u ng)).2
    exact pr.coprime_iff_not_dvd.mp cop (dvd.trans (w ▸ z))
  refine le_trans ?_ (card_range m).le
  apply card_le_card_of_injOn (fun i => i%m)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
  intro i hi j hj e
  have ili := lt i hi
  have jli := lt j hj
  have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  rw [period,period,ite_eq_left ili,ite_eq_left jli] at eq
  have de := inj (radix cap pos ili) (radix cap pos jli) (Nat.eq_of_mul_eq_mul_left pr.pos eq)
  change i%m = j%m at e
  have z := Nat.mod_add_div i m
  rw [e,de,Nat.mod_add_div] at z
  exact z.symm

lemma one_le_limit (b0 : 0 ≤ β) (p : ℕ) : 1 ≤ limCopies β p := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_exp_iff.mpr (mul_nonneg b0 (log_natCast_nonneg p))

theorem legal (cap : q ≤ T.card*limCopies β q) (b0 : 0 ≤ β) (pr : q.Prime) (cop : q.Coprime B)
    (h : Block B T S a) (inj : Set.InjOn t ↑(range T.card)) (p : ℕ) :
    Copies (period q (limCopies β q) t) (pool q S) p (limCopies β p) := by
  intro r
  let F := (band (period q (limCopies β q) t) (pool q S) p).filter
    (fun i => period q (limCopies β q) t i = r)
  by_cases dv : q ∣ r
  · rcases F.eq_empty_or_nonempty with e|⟨i,hi⟩
    · change F.card ≤ _
      simp [e]
    obtain ⟨u,z⟩ := mem_filter.mp hi
    have f := (mem_filter.mp u).2
    rw [z] at f
    have qp : q ≤ p := by
      rcases mem_insert.mp (f.2 (Nat.mem_primeFactors.mpr ⟨pr,dv,f.nz⟩)) with eq|earlier
      · exact eq.le
      exact (in_past.mp earlier).1.le
    have e := Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr qp)) b0))
    refine le_trans ?_ ((count_last cap (one_le_limit b0 q) pr cop h inj dv).trans e)
    exact card_le_card (filter_subset_filter _ (filter_subset ..))
  have old (i) (hi : i ∈ F) : q ≤ i ∧ i-q = r := by
    have w := (mem_filter.mp hi).2
    rw [period] at w
    split at w
    next _ => exact (dv (w ▸ dvd_mul_right ..)).elim
    omega
  refine le_trans (card_le_one.mpr ?_) (one_le_limit b0 p)
  intro i hi j hj
  have := old i hi
  have := old j hj
  omega

#print axioms legal
end
end Protected.Plant
