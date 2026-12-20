import Rate

/-! A finite obstruction, wherever it occurs, can be placed inside a
prescribed reduced progression with just one overlapping prime square. -/
namespace ShiftGap
open Finset

def UniversalFailure (n : ℕ) : Prop := ∀ e : ℕ, 2^e < n → ¬ Squarefree (n-2^e)

def NoCover : Prop := ∀ n, ¬Obstruction n

theorem obs_failure {n : ℕ} (ob : Obstruction n) : UniversalFailure n := by
  obtain ⟨s,hs,h⟩ := ob
  intro e lt sf
  obtain ⟨q,hq,hit⟩ := h e
  have hd := (Nat.modEq_iff_dvd' lt.le).mp hit
  rw [pow_two] at hd
  exact Nat.squarefree_iff_prime_squarefree.mp sf q (hs _ hq).1 hd

theorem coprime_two {p : ℕ} (h : Allowed p) : (2:ℕ).Coprime p :=
  (Nat.coprime_primes Nat.prime_two h.1).mpr h.2.ne

theorem rot {s : Finset ℕ} {n : ℕ} (hs : ∀ p ∈ s, Allowed p) (co : Covers s n)
    (a : ℕ) : Covers s (2^a*n) := by
  apply eventualCover (b:=a) hs
  intro i
  obtain ⟨q,hq,he⟩ := co i
  exact ⟨q,hq,by unfold Hit; rw [pow_add]; exact (Nat.ModEq.mul_left _ he)⟩

theorem active {n : ℕ} (ho : Obstruction n) : ∃ s : Finset ℕ,
    (∀ p ∈ s, Allowed p) ∧ Covers s n ∧ ∀ p ∈ s, ∃ a, Hit p n a := by
  classical
  obtain ⟨s,hs,co⟩ := ho
  refine ⟨s.filter (fun p => ∃ a, Hit p n a),
    fun p hp => hs _ (mem_filter.mp hp).1,?_,fun p hp => (mem_filter.mp hp).2⟩
  intro e
  obtain ⟨p,hp,he⟩ := co e
  exact ⟨p,mem_filter.mpr ⟨hp,e,he⟩,he⟩

theorem align {p n c t : ℕ} (hp : Allowed p) (hc : 2^t ≡ c [MOD p^2])
    (h : ∃ a, Hit p n a) : ∃ a : ℕ, 2^a*n ≡ c [MOD p^2] := by
  obtain ⟨e,he⟩ := h
  have pos : 0 < period p := (finOrder hp).orderOf_pos
  let j := t + e * period p
  have hle : e ≤ j := by
    have := Nat.le_mul_of_pos_right e pos
    unfold j
    omega
  have hj : j ≡ t [MOD period p] := Nat.add_mul_mod_self_right ..
  use j-e
  apply (Nat.ModEq.mul_left (2^(j-e)) (Nat.ModEq.symm he)).trans
  rw [← pow_add,Nat.sub_add_cancel hle]
  exact ((periodic hp).mpr hj).trans hc

theorem unit_mod {m a b : ℕ} (h : a ≡ b [MOD m]) (u : b.Coprime m) : a.Coprime m :=
  h.gcd_eq.trans u

/-- The target c modulo M lies in the orbit of 2 modulo q². Every other
possible obstruction prime must be coprime to M. -/
theorem transfer {M c q t : ℕ} (hm : 0 < M) (hc : c.Coprime M)
    (hq : q^2 ∣ M) (ht : 2^t ≡ c [MOD q^2])
    (disj : ∀ p, Allowed p → p ≠ q → M.Coprime p)
    (bad : ¬NoCover) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧
      ∀ x : ℕ, x ≡ a [MOD D] → x ≡ c [MOD M] ∧ Obstruction x := by
  unfold NoCover at bad
  push Not at bad
  obtain ⟨n,ob⟩ := bad
  obtain ⟨s,hs,co,act⟩ := active ob
  obtain ⟨a,ha⟩ : ∃ a : ℕ, q ∈ s → 2^a*n ≡ c [MOD q^2] := by
    by_cases hs' : q ∈ s
    · obtain ⟨a,ha⟩ := align (hs q hs') ht (act q hs')
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hs' h).elim⟩
  let v := 2^a*n
  let T := s.erase q
  let N := modulus T
  have ok : ∀ p ∈ T, Allowed p := fun p hp => hs p (mem_erase.mp hp).2
  have cop : M.Coprime N := Nat.Coprime.prod_right (fun p hp =>
    (disj p (ok p hp) (mem_erase.mp hp).1).pow_right 2)
  have u : v.Coprime N := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨e,he⟩ := act p (mem_erase.mp hp).2
    have u' := coprime_two (ok p hp)
    exact Nat.Coprime.mul_left (u'.pow a 2) (unit_mod (Nat.ModEq.symm he) (u'.pow e 2))
  obtain ⟨b,hb,hv⟩ := Nat.chineseRemainder cop c v
  refine ⟨M*N,b,Nat.mul_pos hm (mod_pos ok),
    (unit_mod hb hc).mul_right (unit_mod hv u),?_⟩
  intro x hx
  have xc := (hx.of_dvd (dvd_mul_right M N)).trans hb
  have xv := (hx.of_dvd (dvd_mul_left N M)).trans hv
  refine ⟨xc,s,hs,?_⟩
  intro e
  obtain ⟨p,hp,he⟩ := rot hs co a e
  refine ⟨p,hp,Nat.ModEq.trans he ?_⟩
  by_cases eq : p=q
  · subst p
    exact (ha hp).trans (xc.of_dvd hq).symm
  · exact (xv.of_dvd (dvd_prod_of_mem (fun u => u^2) (mem_erase.mpr ⟨eq,hp⟩ : p ∈ T))).symm

theorem transfer36 {c : ℕ} (hc : c.Coprime 36) (bad : ¬NoCover) :
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧
      ∀ x : ℕ, x ≡ a [MOD D] → x ≡ c [MOD 36] ∧ Obstruction x := by
  have table : ∀ i : Fin 36, i.val.Coprime 36 →
      ∃ j : Fin 6, 2^j.val ≡ i.val [MOD 3^2] := by decide +kernel
  have h : c%36 ≡ c [MOD 36] := Nat.mod_mod ..
  obtain ⟨j,hj⟩ := table ⟨c%36,Nat.mod_lt _ (by decide)⟩ (unit_mod h hc)
  have hh : 2^j.val ≡ c [MOD 3^2] := hj.trans (h.of_dvd (by decide))
  apply transfer (by decide) hc (by decide : 3^2 ∣ 36) hh _ bad
  intro p hp hne
  have h2 := coprime_two hp
  have h3 := (Nat.coprime_primes Nat.prime_three hp.1).mpr (Ne.symm hne)
  exact (h2.pow_left 2).mul_left (h3.pow_left 2)

/-- Abstract version, with one allowed exponent class per prime and no n
specified. There is no requirement that the periods be distinct. -/
def OrderCover : Prop := ∃ s : Finset ℕ, (∀ p ∈ s, Allowed p) ∧
  ∃ f : ℕ → ℕ, ∀ e, ∃ p ∈ s, e ≡ f p [MOD period p]

theorem order_criterion : OrderCover ↔ ¬NoCover := by
  classical
  constructor
  · rintro ⟨s,hs,f,h⟩ no
    obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset (fun p => 2^(f p)) (fun p => p^2)
      s (fun p hp => pow_ne_zero 2 (hs _ hp).1.ne_zero)
      (fun p hp q hq ne => ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr ne).pow 2 2)
    apply no n
    refine ⟨s,hs,fun e => ?_⟩
    obtain ⟨p,hp,he⟩ := h e
    exact ⟨p,hp,((periodic (hs p hp)).mpr he).trans (hn p hp).symm⟩
  · intro bad
    unfold NoCover at bad
    push Not at bad
    obtain ⟨n,ho⟩ := bad
    obtain ⟨s,hs,co,act⟩ := active ho
    let f := fun p => if h : p ∈ s then (act p h).choose else 0
    refine ⟨s,hs,f,fun e => ?_⟩
    obtain ⟨p,hp,he⟩ := co e
    have hit : Hit p n (f p) := by
      unfold f
      simp only [hp,dite_true]
      exact (act p hp).choose_spec
    exact ⟨p,hp,(periodic (hs p hp)).mp (Nat.ModEq.trans he (Nat.ModEq.symm hit))⟩

end ShiftGap
