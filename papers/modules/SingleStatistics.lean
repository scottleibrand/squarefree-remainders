import SingleStatement
import SingleNine

/-! Ordinary and two-stop conclusions from common estimates, with all quantifiers including the endpoint. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}
lemma lower_any (ok : DyadicLaw.good f R) (v : laws r f a z)
    (c : DyadicEdge.control r f R a z) : Tendsto (firstN (takePowers r f)) atTop (𝓝 a) := by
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
    (all_estimates ok r p cy (half_pos ep)).mono fun _ x => x.1.trans (by linarith only [u]),
    Eventually.of_forall fun w => lower_band cy ok lt w r⟩

lemma cell_any {q : ℕ} (ok : DyadicLaw.good f R)
    (c : DyadicEdge.control r f R a z)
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
    (all_estimates ok r bp cy (half_pos ep)).mono (fun _ x => x.2.trans (by linarith only [u])),?_⟩
  exact Eventually.of_forall fun w => by rw [← eq];exact upper_band cy ok lo hi e p w r

lemma pair_any (ok : DyadicLaw.good f R)
    (v : laws r f a z) (c : DyadicEdge.control r f R a z) : twoStops (leave r f) 1 a z := by
  apply pair (v.2.congr fun h => (block_eq r h f).symm)
  exact front_limit 1 (cell_any (q:=0) (t:=1) ok c (by decide)
    (by decide) rfl (by decide) (fun _ _ => DyadicEdge.one ..))

lemma mean_any (v : laws r id a a) (c : control r id 1 a a) :
    Tendsto (firstN (leave r id)) atTop (𝓝 a) := by
  refine grid (fun j => fraction_range _ _ ⟨j,rfl⟩) (v.2.congr fun h =>
    (block_eq r h id).symm) ?_
  intro d b l u
  obtain ⟨q,t,lo,hi,e,p⟩ := band l u
  exact cell_any DyadicEdge.id_good c lo hi e p (fun _ _ => DyadicEdge.same _ _ _ p)


theorem statistics : SingleStatement.statistics := by
  intro r f R ok
  obtain ⟨a,b,v,c⟩ := all_laws ok r
  have t := DyadicEdge.limits c
  refine ⟨a,b,v,c,?_,fun cf => ?_,lower_any ok v c,pair_any ok v c⟩
  · exact le_of_tendsto_of_tendsto ((t.1).div_const 2) t.2
      ((eventually_ge_atTop 1).mono (fun n h => increases (common_cycle n) ok r h))
  exact le_of_tendsto_of_tendsto t.2 t.1
    (Eventually.of_forall fun n => contract (common_cycle n) ok cf r n)

#print axioms statistics

end
end SingleOmission
