import FiniteResult
import Frontier
import Rigidity.StationaryPriceInputs

/-! The bounded antichain potential in Yoon's price space. Its
superharmonic inequality follows by joining two arbitrary frontiers. -/
namespace Ties.Link
open Finset Real Rigidity
noncomputable section

abbrev Tips := {A : Finset Word // Frontier A}

def firstTip : Tips := ⟨{[]},by
  intro i a j b _
  exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm⟩

instance : Nonempty Tips := ⟨firstTip⟩

def mass (x : PriceSpace) (A : Tips) :=
  ∑ u ∈ A.val, (priceAt x.val u)^(-blockExponent)

def capacity (x : PriceSpace) := ⨆ A, mass x A

theorem all_levels : RichLevels := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  exact trial hz

lemma mass_bounded (x : PriceSpace) (A : Tips) : mass x A ≤ frontierCap :=
  A.property.bound all_levels (of_box _) rfl ((agree _).mp x.property)

theorem cap_bound (x : PriceSpace) : 1 ≤ capacity x ∧ capacity x ≤ frontierCap := by
  refine ⟨?_,ciSup_le (mass_bounded x)⟩
  have v : mass x firstTip = 1 := by simp [mass,firstTip,priceAt]
  rw [←v]
  exact le_ciSup ⟨frontierCap,by rintro _ ⟨A,rfl⟩; exact mass_bounded x A⟩ firstTip

theorem cap_pos (x : PriceSpace) : 0 < capacity x := zero_lt_one.trans_le (cap_bound x).1

theorem cap_measurable [MeasurableSpace PriceSpace] [BorelSpace PriceSpace] :
    Measurable capacity := by
  apply Measurable.iSup
  intro A
  apply Continuous.measurable
  refine continuous_finsetSum _ (fun u _ => ?_)
  exact ((priceAt_cont u).comp continuous_subtype_val).rpow_const
    (fun x => Or.inl (priceAt_pos x.val u).ne')

lemma disjoint_children (A B : Tips) :
    Disjoint (hang [false] A.val) (hang [true] B.val) := by
  apply disjoint_left.mpr
  intro w a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,h⟩ := mem_image.mp b
  simp at h

def joinTips (A B : Tips) : Tips := by
  refine ⟨hang [false] A.val ∪ hang [true] B.val,?_⟩
  intro i x j y e
  rcases mem_union.mp x with u|u <;> rcases mem_union.mp y with v|v <;>
    obtain ⟨a,m,rfl⟩ := mem_image.mp u <;> obtain ⟨b,n,rfl⟩ := mem_image.mp v
  · rw [A.property a m b n ((append_pref _ _ _).mp e)]
  · obtain ⟨c,h⟩ := e
    simp at h
  · obtain ⟨c,h⟩ := e
    simp at h
  rw [B.property a m b n ((append_pref _ _ _).mp e)]

lemma entry_mass (x : PriceSpace) (b : Bool) (A : Tips) :
    ∑ u ∈ hang [b] A.val, (priceAt x.val u)^(-blockExponent) =
       (priceRatio b x)^(-blockExponent) * mass (priceChild b x) A := by
  rw [sum_hang,mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [List.singleton_append,priceAt,
    mul_rpow (by linarith [(x.val [] b).property.1]) (priceAt_pos _ _).le]
  rfl

lemma joined_le (x : PriceSpace) (A B : Tips) :
    (priceRatio false x)^(-blockExponent)*mass (priceChild false x) A +
    (priceRatio true x)^(-blockExponent)*mass (priceChild true x) B ≤ capacity x := by
  rw [←entry_mass,←entry_mass,←sum_union (disjoint_children A B)]
  change mass x (joinTips A B) ≤ capacity x
  exact le_ciSup ⟨frontierCap,by rintro _ ⟨C,rfl⟩; exact mass_bounded x C⟩ _

lemma step_pos (i) (x : PriceSpace) : 0 < priceRatio i x :=
  lt_of_lt_of_le (by norm_num) (priceRatio_bounds i x).1

theorem superharmonic (x : PriceSpace) :
    ∑ i, (priceRatio i x)^(-blockExponent)*capacity (priceChild i x) ≤ capacity x := by
  rw [Fintype.sum_bool,add_comm,←le_sub_iff_add_le',←le_div_iff₀'
    (rpow_pos_of_pos (step_pos _ _) _)]
  apply ciSup_le
  intro A
  rw [le_div_iff₀' (rpow_pos_of_pos (step_pos _ _) _),le_sub_iff_add_le',
    ←le_sub_iff_add_le,←le_div_iff₀' (rpow_pos_of_pos (step_pos _ _) _)]
  apply ciSup_le
  intro B
  rw [le_div_iff₀' (rpow_pos_of_pos (step_pos _ _) _),le_sub_iff_add_le]
  exact joined_le x B A

#print axioms Ties.Link.all_levels
#print axioms Ties.Link.cap_bound
#print axioms Ties.Link.cap_measurable
#print axioms Ties.Link.superharmonic
end
end Ties.Link
