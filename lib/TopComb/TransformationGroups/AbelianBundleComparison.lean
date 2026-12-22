module

public import TopComb.TransformationGroups.AbelianBundleAlpha
public import TopComb.TransformationGroups.UniversalTwistedQuotient

/-!
# The comparison formula for the Borel homomorphism

Under the comparison of I (8.15.1), the classifying map for the Borel
image of the universal bundle is projection to the second factor of
`BG × BA`. This gives the formula for I (8.20) in terms of a homotopy
inverse of the comparison map.
-/

@[expose] public section

noncomputable section

open ContinuousMap TauCeti

namespace TopComb.AbelianBundle

open TwistedBundle MilnorJoin

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

local notation "B" => ClassifyingSpace G A
local notation "α₀" => (1 : G →* MulAut A)

attribute [local instance] joinBaseAction joinAct joinFiber continuousAct

/-- Pulling back the Borel image of the universal class along `J` gives the
ordinary universal class pulled back along the second projection. -/
theorem comparison_pull (F : C(MilnorJoin A, JoinTotal α₀))
    (j : Base A ≃ₕ B)
    (he : ∀ (a : A) x, F (a • x) = a • F x)
    (hi : ∀ (g : G) x, g • F x = F x)
    (hj : ∀ x, j (proj A x) = joinProj α₀ (F x)) :
    letI := trivialAction G (Base A)
    ∀ J : Borel G (Base A) ≃ₕ Borel G B,
      (∀ u b, J (BalancedProduct.mk G u b) = BalancedProduct.mk G u (j b)) →
      pullOrdinary A J.toFun (alpha G B A (universal G A)) =
        pullOrdinary A (ContinuousMap.snd.comp
          (trivialBorel G (Base A) : C(Borel G (Base A), Base G × Base A)))
          (ordinaryUniversal A) := by
  let := trivialAction G (Base A)
  let := trivialAction G (MilnorJoin A)
  let : ContinuousSMul G (Base A) := ⟨continuous_snd⟩
  intro J hJ
  have h : IsTwistedBundle α₀ (proj A) :=
    ⟨continuous_snd, (milnorBundle A).principal, inferInstance, ⟨continuous_snd⟩,
      inferInstance, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let k := joinTwisted (α := α₀) continuous_snd
  let := borelAction h
  let := borelAction k
  let L := borelMap F (fun (g : G) x => (hi g x).symm)
  let R : C(Borel G (MilnorJoin A), MilnorJoin A) :=
    ContinuousMap.snd.comp
      (trivialBorel G (MilnorJoin A) : C(Borel G (MilnorJoin A), Base G × MilnorJoin A))
  unfold universal
  rw [alpha_bundleClass]
  refine Eq.trans (b := bundleClass (borelBundle h)) ?_ ?_
  · symm
    refine bundleClass_eq_pull (borelBundle h) (borelBundle k)
      (⟨J.toFun, fun _ _ => rfl⟩ : EquivariantMap Unit _ _) L ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨u, x⟩
      change BalancedProduct.mk G u (joinProj α₀ (F x)) = J (BalancedProduct.mk G u (proj A x))
      rw [hJ, hj]
    · rintro a ⟨u, x⟩
      exact congrArg (BalancedProduct.mk G u) (he a x)
  · refine bundleClass_eq_pull (borelBundle h) (milnorBundle A)
      (⟨ContinuousMap.snd.comp (trivialBorel G (Base A) : C(Borel G (Base A), Base G × Base A)),
        fun _ _ => rfl⟩ :
        EquivariantMap Unit _ _) R ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨u, x⟩
      rfl
    · rintro a ⟨u, x⟩
      rfl

variable [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

/-- **I (8.20) using I (8.15.1).** Apply the Borel construction to the
classifying map, compose with the inverse of `J`, and project to `BA`. -/
theorem alpha_comparison :
    letI := trivialAction G (Base A)
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    ∃ (j : Base A ≃ₕ B) (J : Borel G (Base A) ≃ₕ Borel G B),
      (∀ (g : G) b, g • j b = j b) ∧
      (∀ u b, J (BalancedProduct.mk G u b) = BalancedProduct.mk G u (j b)) ∧
      ∀ f : EquivariantMap G X B,
        alphaHomotopy X hG hA (EquivariantHomotopyClasses.mk f) =
          BorelComparison.Classes.mk ((ContinuousMap.snd.comp
            (trivialBorel G (Base A) : C(Borel G (Base A), Base G × Base A))).comp
              (J.invFun.comp (BorelComparison.map f))) := by
  let := trivialAction G (Base A)
  have : T2Space A := hA.1
  obtain ⟨F, j, J, he, hi, hj, hfix, hJ⟩ := exists_comparisons G A
  obtain ⟨κ, hκ⟩ := exists_borel_classifier hG hA
  let π : C(Borel G (Base A), Base A) :=
    ContinuousMap.snd.comp (trivialBorel G (Base A) : C(Borel G (Base A), Base G × Base A))
  have hp := comparison_pull F j he hi hj J hJ
  rw [hκ] at hp
  have hπ : (κ.comp J.toFun).Homotopic π := by
    apply (pull_ordinary_eq_iff hA _ _).mp
    unfold pullOrdinary at hp ⊢
    rw [← pull_comp] at hp
    exact hp
  have hk : κ.Homotopic (π.comp J.invFun) :=
    ((Homotopic.refl κ).comp J.right_inv.symm).trans
      (hπ.comp (Homotopic.refl J.invFun))
  refine ⟨j, J, hfix, hJ, fun f => ?_⟩
  rw [alphaHomotopy_mk hG hA hκ]
  exact BorelComparison.Classes.mk_eq_iff.mpr
    (hk.comp (Homotopic.refl (BorelComparison.map f)))

end TopComb.AbelianBundle
