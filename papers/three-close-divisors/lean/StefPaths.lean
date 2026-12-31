import StefGrow
namespace StefPrime
open Real Finset StefCount
noncomputable section
def batch (A t : ℝ) (X : Family) : ℕ → Family
  | 0 => X
  | r+1 => grow A t (batch A t X r)

theorem block {A : ℝ} (ha : 1 < A) (t : ℝ) (X : Family)
    (P : ℕ → Finset ℕ → Prop) (k : ℕ)
    (start : ∀ S ∈ X, P 0 S)
    (inv : ∀ r S, P r S → spaced A S ∧ S.card=k+r ∧ (S ∩ bin t).card=r)
    (add : ∀ r S, P r S → ∀ p ∈ bin t, p ∉ S →
      spaced A (insert p S) → P (r+1) (insert p S))
    (F C : ℝ) (hf : 0 ≤ F) (hc : 0 ≤ C) (old : 1-C ≤ F*mass X) (r : ℕ) :
    (∀ S ∈ batch A t X r, P r S) ∧
      1-(C+loss A t (k+r)) ≤ (F*r.factorial)*mass (batch A t X r) := by
  induction r with
  | zero =>
    simp only [batch,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    exact ⟨start,by linarith [loss_nn ha t k]⟩
  | succ r ih =>
    constructor
    · intro T h
      obtain ⟨S,hs,p,hp,fresh,sep,rfl⟩ := grows (show T ∈ grow A t (batch A t X r) from h)
      exact add _ _ (ih.1 _ hs) _ hp fresh sep
    have nn := loss_nn ha t (k+r)
    have h := accumulate (by positivity : 0 ≤ F*r.factorial)
      (add_nonneg hc nn) nn (mass_nn _) ih.2
      (transition ha t (batch A t X r) (k+r) r fun S h => inv _ S (ih.1 S h))
    have e : loss A t (k+r.succ) = 3*loss A t (k+r) := by
      rw [Nat.add_succ,loss,loss,pow_succ];ring
    rw [batch,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,e]
    linarith only [h,nn]

def count (c : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, c i
def fac (c : ℕ → ℕ) (n : ℕ) : ℝ := ∏ i ∈ range n, ((c i).factorial : ℝ)
def charge (A J : ℝ) (c : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, loss A (J+i) (count c (i+1))
def budget (J : ℝ) (c : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, (c i:ℝ)*exp (J+i+1)
def stock (A J : ℝ) (c : ℕ → ℕ) : ℕ → Family
  | 0 => {∅}
  | n+1 => batch A (J+n) (stock A J c n) (c n)

structure Profile (A J : ℝ) (c : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : Prop where
  sp : spaced A S
  bound : ∀ p ∈ S, Nat.Prime p ∧ log p ≤ exp (J+n)
  size : S.card = count c n
  history : ∀ i < n, (S ∩ bin (J+i)).card = c i
  total : L S ≤ budget J c n

structure Partial (A J : ℝ) (c : ℕ → ℕ) (n r : ℕ) (S : Finset ℕ) : Prop where
  sp : spaced A S
  bound : ∀ p ∈ S, Nat.Prime p ∧ log p ≤ exp (J+n+1)
  size : S.card = count c n+r
  history : ∀ i < n, (S ∩ bin (J+i)).card = c i
  quota : (S ∩ bin (J+n)).card = r
  total : L S ≤ budget J c n + r*exp (J+n+1)

lemma beginBin {A J : ℝ} {c : ℕ → ℕ} {n : ℕ} {S : Finset ℕ}
    (h : Profile A J c n S) : Partial A J c n 0 S := by
  refine ⟨h.sp,fun p hp => ⟨(h.bound p hp).1,(h.bound p hp).2.trans
    (exp_le_exp.mpr (by linarith))⟩,h.size,h.history,?_,by simpa using h.total⟩
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun p hp =>
    (not_lt_of_ge (h.bound p (mem_inter.mp hp).1).2) (inBin (mem_inter.mp hp).2).2.1)

lemma advance {A J : ℝ} {c : ℕ → ℕ} {n r p : ℕ} {S : Finset ℕ}
    (h : Partial A J c n r S) (hp : p ∈ bin (J+n)) (fresh : p ∉ S)
    (sep : spaced A (insert p S)) : Partial A J c n (r+1) (insert p S) := by
  refine ⟨sep,?_,?_,?_,by rw [quota S _ fresh hp,h.quota],?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨(inBin hp).1,(inBin hp).2.2⟩
    exact h.bound q hq
  · rw [card_insert_of_notMem fresh,h.size,Nat.add_assoc]
  · intro i hi
    have hle : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have pn : p ∉ bin (J+i) := fun e =>
      disjoint_left.mp (binsApart (by linarith : J+i+1 ≤ J+n)) e hp
    rw [show insert p S ∩ bin (J+i) = S ∩ bin (J+i) by ext; simp; grind]
    exact h.history i hi
  · rw [L,sum_insert fresh,Nat.cast_succ]
    have hl : (∑ q ∈ S, log q) ≤ budget J c n + r*exp (J+n+1) := h.total
    linarith [hl,(inBin hp).2.2]

lemma finish {A J : ℝ} {c : ℕ → ℕ} {n : ℕ} {S : Finset ℕ}
    (h : Partial A J c n (c n) S) : Profile A J c (n+1) S := by
  refine ⟨h.sp,?_,?_,?_,?_⟩
  · rw [Nat.cast_succ,← add_assoc]
    exact h.bound
  · rw [count,sum_range_succ];exact h.size
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact h.quota
    exact h.history _ h'
  rw [budget,sum_range_succ];exact h.total

theorem path {A : ℝ} (ha : 1 < A) (J : ℝ) (c : ℕ → ℕ) (n : ℕ) :
    (∀ S ∈ stock A J c n, Profile A J c n S) ∧
    1-charge A J c n ≤ fac c n * mass (stock A J c n) := by
  induction n with
  | zero =>
    simp only [stock,mem_singleton]
    constructor
    · rintro S rfl
      refine ⟨?_,by simp,by simp [count],by simp,by simp [L,budget]⟩
      intro U h V j ne
      exact False.elim (ne ((subset_empty.mp h).trans (subset_empty.mp j).symm))
    simp [charge,fac,mass,wt]
  | succ n ih =>
    have r := block ha (J+n) (stock A J c n) (Partial A J c n) (count c n)
      (fun S e => beginBin (ih.1 S e)) (fun _ _ h => ⟨h.sp,h.size,h.quota⟩)
      (fun _ _ h _ hp fresh => advance h hp fresh) (fac c n) (charge A J c n)
      (prod_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => loss_nn ha _ _) ih.2 (c n)
    rw [stock,charge,sum_range_succ,fac,prod_range_succ]
    refine ⟨fun _ h => finish (r.1 _ h),?_⟩
    rw [show count c (n+1) = count c n+c n by rw [count,sum_range_succ];rfl]
    exact r.2
end
end StefPrime
#print axioms StefPrime.path
