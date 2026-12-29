import Rigidity.LowerOrderRoot
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

def lowerPrefix (τ : Equiv.Perm (Slot k)) (n : ℕ) :=
  univ.filter fun j => (τ j).val < n

@[simp] theorem lowerPrefix_mem : v ∈ lowerPrefix τ n ↔ (τ v).val < n := by
  simp [lowerPrefix]

@[simp] theorem lowerPrefix_zero : lowerPrefix τ 0 = ∅ := by
  ext; simp

@[simp] theorem lowerPrefix_last : lowerPrefix τ (k-1) = univ := by
  ext j; simp [(τ j).isLt]

theorem lowerPrefix_card (hn : n ≤ k-1) : (lowerPrefix τ n).card = n := by
  by_cases he : n = k-1
  · simp [he]
  let j : Slot k := ⟨n,hn.lt_of_ne he⟩
  have he : (lowerPrefix τ n).image τ = Iio j := by
    ext v
    obtain ⟨u,rfl⟩ := τ.surjective v
    simp [Fin.lt_def,j]
  rw [←card_image_of_injective _ τ.injective,he,Fin.card_Iio]

theorem lowerPrefix_mono (τ : Equiv.Perm (Slot k)) :
    Monotone (lowerPrefix τ) := fun _ _ h _ hj =>
  lowerPrefix_mem.mpr ((lowerPrefix_mem.mp hj).trans_le h)

theorem lowerPrefix_succ (τ : Equiv.Perm (Slot k)) (i : Slot k) :
    lowerPrefix τ (i.val+1) = insert (τ.symm i) (lowerPrefix τ i.val) := by
  ext j
  rw [lowerPrefix_mem,mem_insert,lowerPrefix_mem,←τ.apply_eq_iff_eq,Equiv.apply_symm_apply,Fin.ext_iff]
  omega

theorem lowerPrefix_ideal (ho : lowerOrder L τ) (n : ℕ) :
    lowerIdeal L (lowerPrefix τ n) := fun i j he hj =>
  lowerPrefix_mem.mpr (lt_trans (show (τ i).val < (τ j).val from ho _ _ he)
    (lowerPrefix_mem.mp hj))

structure LowerPartial (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k) (n : ℕ) : Prop where
  cone : lowerCone L p
  base : ∀ i ∈ lowerPrefix τ n, 1 ≤ p i
  edge : ∀ i j, directSplit L i j → j ∈ lowerPrefix τ n → p j ≤ 50*p i
  stage : ∀ m ≤ n, lowerSurplus L (lowerPrefix τ m) p = lowerGoal k m

structure LowerSeries (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k) : Prop
    extends LowerPartial L τ p (k-1) where
  chronology : lowerOrder L τ

theorem lowerPartial_exists (hk : 2 ≤ k) (hc : canonicalRows L)
    (ho : lowerOrder L τ) (hn : n ≤ k-1) :
    ∃ p, LowerPartial L τ p n := by
  induction n with
  | zero =>
    obtain ⟨p,hp,hp'⟩ := cone_positive L hk
    refine ⟨p,⟨hp',hp.2⟩,by simp,by simp,?_⟩
    intro m hm
    simp [show m = 0 by omega,lowerSurplus_empty,lowerGoal]
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let i : Slot k := ⟨n,hn⟩
    let v := τ.symm i
    have he : lowerPrefix τ (n+1) = insert v (lowerPrefix τ n) := lowerPrefix_succ τ i
    have hv : v ∉ lowerPrefix τ n := by simp [v,i]
    have hb := lowerPrefix_ideal ho (n+1)
    rw [he] at hb
    have hs := hp.stage n le_rfl
    have ha := lowerPrefix_ideal ho n
    obtain ⟨r,hr,hf,hrv,hu,hnew⟩ := lowerOrderRoot hk hc hp.cone ha hv hb
      (by rw [lowerPrefix_card (by omega : n ≤ k-1)];exact hs) hp.base
    refine ⟨r,hr,?_,?_,?_⟩
    · intro j hj
      rw [he] at hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hrv
      rw [hf _ hj];exact hp.base _ hj
    · intro j u hd hu'
      rw [he] at hu'
      rcases mem_insert.mp hu' with rfl|hu'
      · exact hu _ hd
      rw [hf _ hu',hf j (ha _ _ hd.1 hu')]
      exact hp.edge _ _ hd hu'
    intro m hm
    rcases hm.eq_or_lt with rfl|hm
    · rw [he,hnew,lowerPrefix_card (by omega : n ≤ k-1)]
    have hm' : m ≤ n := by omega
    exact (lowerSurplus_congr (fun j hj => hf _ (lowerPrefix_mono τ hm' hj))).trans
      (hp.stage m hm')

theorem lowerSeries_exists (hk : 2 ≤ k) (hc : canonicalRows L) (ho : lowerOrder L τ) :
    ∃ p, LowerSeries L τ p := by
  obtain ⟨p,hp⟩ := lowerPartial_exists hk hc ho le_rfl
  exact ⟨p,hp,ho⟩


end
end Rigidity
