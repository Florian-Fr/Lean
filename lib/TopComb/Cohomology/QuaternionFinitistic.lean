module

public import TopComb.Cohomology.QuaternionCenter
public import TopComb.Cohomology.BorelFinitistic

/-!
# Central fixed spheres in finitistic quaternion spaces

The finitistic localization theorem supplies cyclic localization without
assuming that the complement itself is finitistic. The fixed-space Betti
numbers detect the range of surjectivity and the equality of ranks which
makes the restriction of top classes injective.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler
open CyclicCohomologyRing (Coh)

section Cyclic

variable {X : Type} [TopologicalSpace X] [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
  [T2Space X] [ParacompactSpace X] {n r : ℕ} {t : Coh 2 2}
local notation "FX" => Fixed 2 X

omit [TopologicalSpace X] [ContinuousConstSMul (Cg 2) X] [T2Space X] [ParacompactSpace X] in
private theorem stabilizer_cyclic {x : X} (hx : x ∉ fixedSetSubMulAction (Cg 2) X) :
    MulAction.stabilizer (Cg 2) x = ⊥ := by
  have : Fact (Nat.card (Cg 2)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]; decide⟩
  exact (MulAction.stabilizer (Cg 2) x).eq_bot_or_eq_top_of_prime_card.resolve_right fun he =>
    hx fun g => MulAction.mem_stabilizer_iff.mp (he.symm ▸ Subgroup.mem_top g)

private theorem surjective_fixed (hX : IsSphere 2 X n) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSetSubMulAction (Cg 2) X))
    (ht : t ≠ 0) (i : ℕ) (hi : n ≤ i) : Function.Surjective (resF 2 X i) := by
  have loc := borelLocalization_of_finitistic hfin (BorelClass.isMultiplicative_powers
    (G := Cg 2) (k := ZMod 2) ⟨2,t⟩) (Fp 2) (isClosed_fixedSetSubMulAction _ _) htaut
    (fun _ hx => (borelFamily_powers_zmod 2 ht _).mpr (stabilizer_cyclic hx))
  intro y
  obtain ⟨s,hs,x,hx⟩ := loc.2 i y
  obtain ⟨z,hz⟩ := (high_degree_powers 2 X hX.vanish ht hs i _ rfl).2 hi x
  refine ⟨z, injective_action_trivial 2 (fixed_trivial 2 X) ht hs i _ rfl ?_⟩
  exact (borelCupAction_borelCohomologyMap (ZMod 2) (Fp 2) (inclusion 2 X)
    s.1 i _ rfl s.2 z).trans ((congrArg (resF 2 X (s.1+i)) hz).trans hx)

omit [ContinuousConstSMul (Cg 2) X] [T2Space X] [ParacompactSpace X] in
private theorem fixed_rank (hF : IsSphere 2 FX r) (i : ℕ) :
    Module.finrank (ZMod 2) (H 2 (Base 2 FX) i) = bettiSum 2 FX i :=
  finrank_borelCohomology_trivial_zmod 2 (fixed_trivial 2 X) i (fun j _ => hF.finite j)

private theorem fixed_le (hX : IsSphere 2 X n) (hF : IsSphere 2 FX r) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSetSubMulAction (Cg 2) X)) (ht : t ≠ 0) : r ≤ n := by
  by_contra! h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hs : Function.Surjective (action 2 FX t i (i+2) (add_comm 2 i)) := by
    intro z
    obtain ⟨y,rfl⟩ := surjective_fixed hX hfin htaut ht (i+2) (by omega) z
    obtain ⟨x,rfl⟩ := (high_degree 2 X hX.vanish ht i).2 (by omega) y
    exact ⟨resF 2 X i x, (fixedRestriction_action 2 X _ t x).symm⟩
  have := (dimension_borel 2 FX hF.finite i).1
  have hl := LinearMap.finrank_le_finrank_of_surjective hs
  rw [fixed_rank hF,fixed_rank hF,bettiSum_stable 2 FX hF.vanish (by omega : i+1 ≤ i+2),
    hF.betti] at hl
  have hb := hF.betti
  unfold bettiSum at hb
  rw [Finset.sum_range_succ,hF.2.1 (by omega)] at hb
  unfold bettiSum at hl
  omega

/-- Restriction of top reduced classes is injective. -/
private theorem reduced_injective (hX : IsSphere 2 X n) (hF : IsSphere 2 FX r)
    (hfin : Cech.Finitistic X) (htaut : IsBorelTaut (Fp 2) (fixedSetSubMulAction (Cg 2) X))
    (ht : t ≠ 0) (hle : r ≤ n) : Function.Injective (reducedBorelPull 2 (inclusion 2 X) n) := by
  have hsur : Function.Surjective (borelPull 2 (inclusion 2 X) n) :=
    surjective_fixed hX hfin htaut ht n le_rfl
  obtain ⟨_,hl⟩ := dimension_borel 2 X hX.finite n
  have := (dimension_borel 2 FX hF.finite n).1
  have hr := fixed_rank hF n
  rw [bettiSum_stable 2 FX hF.vanish hle,hF.betti] at hr
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (hl.trans_eq (hX.betti.trans hr.symm))
      (LinearMap.finrank_le_finrank_of_surjective hsur))).mpr hsur
  refine (injective_iff_map_eq_zero _).mpr fun b hb => ?_
  obtain ⟨y,rfl⟩ := (LinearMap.range (baseClass 2 X n)).mkQ_surjective b
  rw [reducedBorelPull_apply,reduceB,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hb
  obtain ⟨u,hu⟩ := hb
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨u,hi
    ((borelPull_baseClass 2 (inclusion 2 X) n u).trans hu)⟩

variable [MulAction Q X] [ContinuousConstSMul Q X]

/-- Finitistic version of III(4.32) for a quaternion subgroup of order eight. -/
theorem fixed_dimension (hz : ∀ x : X, generator • x = qz • x) (hX : IsSphere 2 X n)
    (hF : IsSphere 2 FX r) (hfin : Cech.Finitistic X)
    (htaut : IsBorelTaut (Fp 2) (fixedSetSubMulAction (Cg 2) X)) : r ≤ n ∧ 4 ∣ n - r := by
  have : Nontrivial (Coh 2 2) := (Module.finrank_pos_iff (R := ZMod 2)).mp
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨t,ht⟩ := exists_ne (0 : Coh 2 2)
  have hle := fixed_le hX hF hfin htaut ht
  refine ⟨hle,?_⟩
  by_contra hgap
  obtain ⟨x,hd,hne,he⟩ := exists_descent (F := centralSet hz) hX hF hle hgap
  let z := (cochains 2 (TopCat.of X)).moduleCatCyclesMk x (n+1) (by simp) hd
  have hzx : (cochains 2 (TopCat.of X)).iCycles n z = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  obtain ⟨b,hb,hzero⟩ := descent_lift hz z (by rw [hzx]; exact he)
  have hb0 : b = 0 := reduced_injective hX hF hfin htaut ht hle (hzero.trans (map_zero _).symm)
  rw [hb0,map_zero] at hb
  exact hne (hzx ▸ (negligible_iff z).mpr hb.symm)

theorem empty_dimension (hz : ∀ x : X, generator • x = qz • x) (hX : IsSphere 2 X n)
    (hF : IsEmpty FX) (hfin : Cech.Finitistic X) : 4 ∣ n + 1 := by
  have : Nontrivial (Coh 2 2) := (Module.finrank_pos_iff (R := ZMod 2)).mp
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨t,ht⟩ := exists_ne (0 : Coh 2 2)
  exact four_dvd_succ hz hX ht (OrbitCover.finiteType hfin fun x =>
    (borelFamily_powers_zmod 2 ht _).mpr (stabilizer_cyclic fun h => hF.false ⟨x,h⟩))

end Cyclic

end TopComb.QuaternionAction
