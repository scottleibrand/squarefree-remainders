import PrefixBands

/-! Every bounded Lipschitz statistic at the lower end has an ordinary limit. The upper end recovers that limit in its first half and at every cell for the mean. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open DyadicLaw (laws lowerModel atLength)
open DyadicEdge (control)

lemma block_eq (r h : ℕ) (f : ℝ → ℝ) :
    block h (leave r f) = DyadicLaw.late r h f := by
  rw [DyadicLaw.late,block,block]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [leave,omission (mem_range.mp hi)]

lemma law_lower (ok : DyadicLaw.good f R) (rp : 0 < r) (v : laws r f a z)
    (c : control r f R a z) : Tendsto (firstN (takePowers r f)) atTop (𝓝 a) := by
  have h : unit (takePowers r f) := by
    intro n
    have p := fraction_range (2*n+1) r ⟨n,rfl⟩
    exact ok.2.1 _ p.1 p.2
  refine grid h v.1 (fun d b _ lt => through lt (fun ε ep => ?_))
  obtain ⟨B,l,u,_⟩ := (DyadicEdge.cutoff R (half_pos ep)).exists
  have p : 0 < B := by omega
  have cy := common_cycle B
  have g := ((c B _ 0 p cy).1.trans u.le).trans (half_le_self ep.le)
  exact ⟨earlyP B _ r f,_,modulus B,g,
    (estimate ok rp p cy (half_pos ep)).mono fun _ x => x.1.trans (by linarith only [u]),
    Eventually.of_forall fun w => lower_band cy ok lt w r⟩

lemma law_cell {q : ℕ} (ok : DyadicLaw.good f R) (rp : 0 < r)
    (c : control r f R a z)
    (lo : 2^q ≤ b) (hi : b < 2^(q+1)) (e : d=q+t) (p : 0<t)
    (eq : ∀ B T, atLength B T r t f = lowerModel B T r f) :
    Tendsto (cell (leave r f) d b) atTop (𝓝 a) := by
  have lt : b < 2^d := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine through lt (fun ε ep => ?_)
  obtain ⟨B,l,u,_⟩ := (DyadicEdge.cutoff R (half_pos ep)).exists
  have bp : 0 < B := by omega
  have cy := common_cycle B
  have g := ((c B _ 0 bp cy).1.trans u.le).trans (half_le_self ep.le)
  refine ⟨lateP B _ r f,_,modulus B,g,
    (estimate ok rp bp cy (half_pos ep)).mono (fun _ x => x.2.trans (by linarith only [u])),?_⟩
  exact Eventually.of_forall fun w => by rw [← eq];exact upper_band cy ok lo hi e p w r

lemma two (ok : DyadicLaw.good f R) (rp : 0 < r)
    (v : laws r f a z) (c : control r f R a z) : twoStops (leave r f) 1 a z := by
  apply pair (v.2.congr fun h => (block_eq r h f).symm)
  exact front_limit 1 (law_cell (q:=0) (t:=1) ok rp c (by decide)
    (by decide) rfl (by decide) (fun _ _ => DyadicEdge.one ..))

lemma upper_mean (rp : 0 < r) (v : laws r id a a) (c : control r id 1 a a) :
    Tendsto (firstN (leave r id)) atTop (𝓝 a) := by
  refine grid (fun j => fraction_range _ _ ⟨j,rfl⟩) (v.2.congr fun h =>
    (block_eq r h id).symm) ?_
  intro d b l u
  obtain ⟨q,t,lo,hi,e,p⟩ := band l u
  exact law_cell DyadicEdge.id_good rp c lo hi e p (fun _ _ => DyadicEdge.same _ _ _ p)

#print axioms two
#print axioms upper_mean

end
end Stopping
