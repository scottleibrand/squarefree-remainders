import SurviveWeight

/-! A lower bound for a nonempty complement of residue classes.
The exceptional classes need no assumptions on their moduli.
Ordinary classes carry distinct prime labels q, with q | m(q) | q(q−1). -/
namespace ResidueFloor
open Finset
open scoped Classical
noncomputable section

def designated (O : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ q ∈ O, q.Prime ∧ q ∣ m q ∧ m q ∣ q*(q-1)

variable {S O F T : Finset ℕ} {m a : ℕ → ℕ} {N p M t : ℕ}

lemma largest (pr : p.Prime) (eq : N*p = M) (ord : designated O m)
    (maxi : ∀ q ∈ M.primeFactors, q ≤ p)
    (flex : ∀ i ∈ F, Flex p N (m i)) (mp : 0 < M) :
    ∀ q ∈ O ∩ F, q = p := by
  intro q hq
  obtain ⟨o,f⟩ := mem_inter.mp hq
  obtain ⟨prime,d,e⟩ := ord _ o
  have h := flex q f
  have dq : q ∣ M := eq ▸ d.trans h.div
  have qp := maxi _ (Nat.mem_primeFactors.mpr ⟨prime,dq,mp.ne'⟩)
  have pm : p ∣ m q := by rw [h.shape pr];exact dvd_mul_left ..
  rcases pr.dvd_mul.mp (pm.trans e) with u|u
  · exact le_antisymm qp (Nat.le_of_dvd prime.pos u)
  have := Nat.le_of_dvd (by have := prime.two_le;omega : 0 < q-1) u
  omega

lemma stays (ord : designated O m) (sub : O ⊆ S) :
    designated (O \ changing N m S) (lower N m) := by
  intro q hq
  obtain ⟨o,f⟩ := mem_sdiff.mp hq
  have d : m q ∣ N := by
    by_contra h
    exact f (mem_filter.mpr ⟨sub o,h⟩)
  rw [lower,Nat.gcd_eq_right d]
  exact ord q o

theorem survive (mp : 0 < M) (div : ∀ i ∈ S, m i ∣ M)
    (sub : O ⊆ S) (ord : designated O m) (avoid : safe m a S t) :
    (M:ℝ) * mass S O ≤ ((free M m a S).card:ℝ) := by
  induction M using Nat.strong_induction_on generalizing S O m with
  | h M ih =>
  by_cases big : 1 < M
  case neg =>
    have eq : M = 1 := by omega
    subst M
    have emp : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      apply avoid i hi
      rw [Nat.dvd_one.mp (div _ hi)]
      exact Nat.modEq_one)
    have other : O = ∅ := Subset.antisymm (emp ▸ sub) (empty_subset _)
    subst S O
    simp [free,mass]
    exact ⟨0,mem_filter.mpr ⟨mem_singleton_self _,by simp [safe]⟩⟩
  let p := M.primeFactors.max' (Nat.nonempty_primeFactors.mpr big)
  have mem : p ∈ M.primeFactors := max'_mem ..
  obtain ⟨pr,pdiv,_⟩ := Nat.mem_primeFactors.mp mem
  let N := M/p
  have eq : N*p = M := Nat.div_mul_cancel pdiv
  have np : 0 < N := Nat.div_pos (Nat.le_of_dvd mp pdiv) pr.pos
  let F := changing N m S
  have fs : F ⊆ S := filter_subset ..
  have flex : ∀ i ∈ F, Flex p N (m i) := fun i hi =>
    ⟨by rw [eq]; exact div i (fs hi),(mem_filter.mp hi).2⟩
  have only := largest pr eq ord (fun q hq => le_max' _ q hq) flex mp
  obtain ⟨T,tf,live,price,all⟩ :=
    pick pr flex (show safe m a F t from fun i hi => avoid i (fs hi))
  have sub' : O \ F ⊆ S \ T := fun i hi =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (tf h)⟩
  have recu := ih N (Nat.div_lt_self mp pr.one_lt) np
    (fun i _ => Nat.gcd_dvd_left N (m i)) sub' (stays ord sub) (project avoid live)
  have pay := step pr (tf.trans fs) price only
  have count := lift_card np all
  rw [eq] at count
  calc
    _ = (N:ℝ)*((p:ℝ)*mass S O) := by rw [← mul_assoc,← Nat.cast_mul,eq]
    _ ≤ N * (((p-debit p F:ℕ):ℝ)*mass (S\T) (O\F)) := by gcongr
    _ = (N * mass (S\T) (O\F))*((p-debit p F:ℕ):ℝ) := by ring
    _ ≤ ((free N (lower N m) a (S\T)).card:ℝ)*((p-debit p F:ℕ):ℝ) := mul_le_mul_of_nonneg_right recu (by positivity)
    _ ≤ _ := by exact_mod_cast count

theorem product_bound (mp : 0 < M) (div : ∀ i ∈ S, m i ∣ M)
    (sub : O ⊆ S) (ord : designated O m) (avoid : safe m a S t) :
    (M:ℝ) * ((∏ q ∈ O, ((q-1:ℕ):ℝ)/q) / 2^(S\O).card) ≤
      ((free M m a S).card:ℝ) := by
  rw [← mass_eq sub]
  exact survive mp div sub ord avoid

end
end ResidueFloor
