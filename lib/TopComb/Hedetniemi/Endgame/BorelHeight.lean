module

public import TopComb.Index.Spaces
public import TopComb.Index.FadellHusseini.Spheres
public import TopComb.Index.FadellHusseini.VolovikovIndex
public import TopComb.Cohomology.DoubleCover.PullbackKernel
public import TopComb.Cohomology.BorelEulerCone

/-!
# Borel height and the ordinary mapping index

The Borel generator is the characteristic class of the double cover `EG × X → X_G`, by the
universal double cover and naturality. For a free Hausdorff space the projection `EG × X → X`
gives the ordinary Stiefel–Whitney height, so a nonzero Borel class bounds the height from
below.
-/

@[expose] public section

set_option maxHeartbeats 1000000
noncomputable section
open Set Topology CategoryTheory AlgebraicTopology TauCeti TopComb
open TopComb.Height TopComb.Height.DoubleCover
namespace TopComb.Hedetniemi.Endgame

/-- The group of order two, written multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The isomorphism between the group of order two and the units of the integers. -/
def unitsEquiv : C2 ≃* ℤˣ :=
  MulEquiv.ofBijective FadellHusseini.toUnits FadellHusseini.bijective_toUnits

/-- The homomorphism from the units of the integers to the group of order two. -/
def fromUnits : ℤˣ →* C2 := unitsEquiv.symm.toMonoidHom

theorem fromUnits_bijective : Function.Bijective fromUnits := unitsEquiv.symm.bijective

theorem toUnits_fromUnits (g : ℤˣ) : FadellHusseini.toUnits (fromUnits g) = g :=
  unitsEquiv.apply_symm_apply g

/-- The universal double cover, with its group reindexed by the units. -/
@[instance_reducible, local instance] def universalUnitsAction :
    MulAction ℤˣ (universalGSpace C2) :=
  MulAction.compHom _ fromUnits

/-- The projection from the universal free space of the group of order two to its classifying space.
-/
def universalCover : C(universalGSpace C2,classifyingSpace C2) :=
  ⟨classifyingSpaceProj C2,continuous_classifyingSpaceProj C2⟩

theorem universalCover_principal : IsQuotientCoveringMap universalCover ℤˣ :=
  (isQuotientCoveringMap_classifyingSpaceProj C2).of_monoidHom
    fromUnits fromUnits_bijective (fun _ _ => rfl)

theorem gen_eq_universal_w₁ : FadellHusseini.gen = w₁ universalCover_principal := by
  apply (eq_w₁_iff_ne_zero_of_contractibleSpace universalCover_principal _).mpr
  exact FadellHusseini.mono_gen_ne_zero 1

section Borel

variable {X : Type} [TopologicalSpace X]
  [MulAction C2 X] [ContinuousConstSMul C2 X]
  [MulAction ℤˣ X]
  (hcompat : ∀ g : C2, ∀ x : X, g • x = FadellHusseini.toUnits g • x)

/-- The double-cover projection onto the actual Borel construction. -/
def borelCover : C(universalGSpace C2 × X,borelSpace C2 X) :=
  ⟨fun z => borelMk C2 z.1 z.2,continuous_quotient_mk'⟩

include hcompat in
theorem borelCover_principal : IsQuotientCoveringMap (borelCover (X:=X)) ℤˣ := by
  have q : IsQuotientCoveringMap (borelCover (X:=X)) C2 :=
    BalancedProduct.isQuotientCoveringMap_mk X (isQuotientCoveringMap_classifyingSpaceProj C2)
  apply q.of_monoidHom fromUnits fromUnits_bijective
  intro g z
  apply Prod.ext
  · rfl
  · change g • z.2 = fromUnits g • z.2
    rw [hcompat,toUnits_fromUnits]

/-- The nonzero degree-one generator pulls back to the actual double-cover
characteristic class on the Borel construction. -/
theorem borelPull_gen_eq_w₁ :
    TopComb.Postnikov.pull (borelBaseProj C2 X) R 1 FadellHusseini.gen =
      w₁ (borelCover_principal hcompat) := by
  rw [gen_eq_universal_w₁]
  exact w₁_natural (borelCover_principal hcompat) universalCover_principal
    ContinuousMap.fst (borelBaseProj C2 X) (fun z => (borelBaseProj_mk z.1 z.2).symm)
    (fun _ => rfl)

include hcompat in
/-- Positive Borel height gives the ordinary height of the Borel total space.
This usable intermediate does not require the action on X itself to be free. -/
theorem heightGE_total_of_borelInjective {d : ℕ} (hd : 0<d)
    (hinj : Function.Injective (Volovikov.borelPull 2 C2 X d)) :
    Z2.HeightGE (universalGSpace C2 × X) d := by
  let q := borelCover (X:=X)
  let hq := borelCover_principal hcompat
  have he : d-1+1=d := by omega
  have hw : power (w₁ hq) (d-1) ≠ 0 := by
    have hne : TopComb.Postnikov.pull (borelBaseProj C2 X) R (d-1+1)
        (mono FadellHusseini.gen (d-1+1)) ≠ 0 := by
      rw [he]
      intro hz
      exact FadellHusseini.mono_gen_ne_zero d (hinj (hz.trans (map_zero _).symm))
    rw [pull_mono,borelPull_gen_eq_w₁ hcompat] at hne
    exact hne
  refine (Z2.heightGE_iff_of_cover hq).mpr ⟨?_,?_⟩
  · by_cases hn : Nonempty (universalGSpace C2 × X)
    · exact hn
    · have : IsEmpty (universalGSpace C2 × X) := not_nonempty_iff.mp hn
      exact (hw ((Z2.heightLE_iff_of_cover hq).mp (Z2.heightLE_of_isEmpty (d-1)))).elim
  · intro j hj hz
    exact hw (persist _ hz (by omega))

include hcompat in
/-- On a free Hausdorff space, positive Borel height implies the ordinary
Stiefel–Whitney height under the corresponding units action. -/
theorem heightGE_of_borelInjective [T2Space X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] {d : ℕ} (hd : 0<d)
    (hinj : Function.Injective (Volovikov.borelPull 2 C2 X d)) :
    Z2.HeightGE X d :=
  (heightGE_total_of_borelInjective hcompat hd hinj).map Z2.sndMap

local instance two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

omit [ContinuousConstSMul C2 X] [MulAction ℤˣ X] in
/-- In degree d the source of the Borel projection is one-dimensional over
F₂. Nonvanishing of any base class therefore suffices for injectivity. -/
theorem borelInjective_of_baseClass_nonzero {d : ℕ}
    (u : CyclicCohomologyRing.Coh 2 d) (hu : BorelEuler.baseClass 2 X d u ≠ 0) :
    Function.Injective (Volovikov.borelPull 2 C2 X d) := by
  let f := BorelEuler.baseClass 2 X d
  have hrank : Module.finrank F (CyclicCohomologyRing.Coh 2 d) ≤ 1 :=
    (CyclicCohomologyRing.finrank_coh 2 d).le
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hrank
  have key (y : CyclicCohomologyRing.Coh 2 d) (hy : y ≠ 0) : y = v := by
    obtain ⟨c,hc⟩ := hv y
    have hc' : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hy hc.symm
    have he : c = (1:F) := Fin.eq_one_of_ne_zero c hc'
    rw [he,one_smul] at hc
    exact hc.symm
  have hnu : u ≠ 0 := fun h => hu (h ▸ map_zero f)
  intro a b hab
  change f a = f b at hab
  by_contra hne
  have hz : a-b ≠ 0 := sub_ne_zero.mpr hne
  have eq : a-b=u := (key _ hz).trans (key _ hnu).symm
  apply hu
  change f u = 0
  rw [← eq,map_sub,hab,sub_self]

include hcompat in
/-- A nonzero Borel base class in a positive degree implies the ordinary
height, for any compatible pair of actions and any nonzero base class. -/
theorem heightGE_of_baseClass_nonzero [T2Space X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] {d : ℕ} (hd : 0<d)
    (u : CyclicCohomologyRing.Coh 2 d) (hu : BorelEuler.baseClass 2 X d u ≠ 0) :
    Z2.HeightGE X d :=
  heightGE_of_borelInjective hcompat hd (borelInjective_of_baseClass_nonzero u hu)

end Borel
end TopComb.Hedetniemi.Endgame
