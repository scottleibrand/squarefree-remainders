import TowellConclusion
import TowellLimit

/-! Actual labels stabilize at X because each square divisor divides
a positive remainder at most X. The comparison constant is independent
of the cutoff, so passing to the limit introduces no extra error. -/
namespace TowellComparison
open TowellStatement TowellAllStatement Finset PairBound.Correlation Filter
open scoped Classical Topology
noncomputable section

variable {P H : Finset ℕ} {b N p q h t n X T U : ℕ} {F : Score}

theorem complete_labels : TowellAllStatement.complete := by
  intro X n H lo hi p h
  simp only [observed,mem_filter,mem_product,pool_mem]
  constructor
  · rintro ⟨⟨⟨_,pr,gt⟩,hh⟩,eq⟩
    exact ⟨pr,gt,hh,(Nat.modEq_iff_dvd' (lo h hh).le).mp eq⟩
  rintro ⟨pr,gt,hh,dv⟩
  have pos := Nat.sub_pos_of_lt (lo h hh)
  have px := (Nat.le_of_dvd pos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).trans
    ((Nat.sub_le ..).trans hi)
  exact ⟨⟨⟨px,pr,gt⟩,hh⟩,(Nat.modEq_iff_dvd' (lo h hh).le).mpr dv⟩

lemma stable (lo : ∀ h ∈ H, h < b) (hi : b+2*N ≤ X+2) (xt : X ≤ T) (F : Score) :
    sample (pool T) H b N F = sample (pool X) H b N F := by
  apply sum_congr rfl
  intro i hi'
  have ix := mem_range.mp hi'
  have lower : ∀ h ∈ H, h < b+2*i := fun h m => (lo h m).trans_le (Nat.le_add_right ..)
  congr 1
  ext ⟨p,h⟩
  rw [complete_labels T _ H lower (by omega),complete_labels X _ H lower (by omega)]

theorem all_shifts : comparison := by
  intro ε ep
  obtain ⟨γ,gp,law⟩ := TowellStatement.result ε ep
  refine ⟨γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := law D dp
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro H b N F size odd lo hi ok
  apply le_of_tendsto ((tendsto_const_nhds (x:=sample (pool X) H b N F)).sub
    ((converges H ok).const_mul (N:ℝ))).abs
  filter_upwards [eventually_ge_atTop X] with T xt
  have v := step (pool T) H b N F (fun _ m => (pool_mem.mp m).2) size odd lo hi ok
  rw [stable lo hi xt] at v
  exact v

end
end TowellComparison

namespace TowellAllStatement

theorem result : conclusion :=
  ⟨TowellComparison.complete_labels,TowellComparison.uniform_tail,TowellComparison.all_shifts⟩

#print axioms result

end TowellAllStatement
