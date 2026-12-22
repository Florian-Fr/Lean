module

public import TopComb.TransformationGroups.AbelianBundleOrdinary

/-!
# The Borel homomorphism on numerable bundles and classifying spaces

Choose a classifying map `κ : EG ×_G B(G,A) → BA` for the Borel image of the
universal equivariant bundle. Then the classifying map of the Borel image of a
bundle classified by `f` is `κ ∘ (EG ×_G f)`. This formula realizes I (8.20) on
the two homotopy sets with their tensor-product group structures.
-/

@[expose] public section

noncomputable section

open TopologicalSpace

namespace TopComb.AbelianBundle

open TwistedBundle MilnorJoin

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

local notation "B" => ClassifyingSpace G A
local notation "α₀" => (1 : G →* MulAut A)
attribute [local instance] joinBaseAction continuousAct

include hG hA in
/-- A single ordinary classifying map for the Borel image of the universal
equivariant bundle exists because its base is metrizable. -/
theorem exists_borel_classifier :
    ∃ κ : C(Borel G B, Base A),
      alpha G B A (universal G A) = pullOrdinary A κ (ordinaryUniversal A) := by
  have : MetrizableSpace B := joinBase_metrizableSpace α₀ continuous_snd hG hA
  have : T2Space G := hG.1
  obtain ⟨-, n, cG, -⟩ := hG
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) G
  have : MetrizableSpace G := by infer_instance
  have := MilnorJoin.metrizableSpace G
  have : MetrizableSpace (Borel G B) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := MilnorJoin G × B)
  let : ContinuousSMul Unit (Borel G B) := ⟨continuous_snd⟩
  exact (mem_ordinary_iff hA _).mp (all_classified unitLie hA _)

omit [CompactSpace A] [CompactSpace G] in
/-- The universal Borel class determines the map on the classes of all
bundles given by classifying maps. -/
theorem alpha_classifier_formula {κ : C(Borel G B, Base A)}
    (hκ : alpha G B A (universal G A) = pullOrdinary A κ (ordinaryUniversal A))
    (f : EquivariantMap G X B) :
    alpha G X A (pull A f (universal G A)) =
      pullOrdinary A (κ.comp (BorelComparison.map f)) (ordinaryUniversal A) := by
  rw [alpha_classifying, hκ]
  unfold pullOrdinary
  rw [← pull_comp]
  rfl

/-- The change of base carries numerable classes to numerable classes. -/
theorem alpha_mem {c : Classes G X A} (hc : c ∈ numerableClasses X hG hA) :
    alpha G X A c ∈ numerableClasses (Borel G X) unitLie hA := by
  obtain ⟨f, rfl⟩ := hc
  obtain ⟨κ, hκ⟩ := exists_borel_classifier hG hA
  exact (mem_ordinary_iff hA _).mpr ⟨_, alpha_classifier_formula hκ f⟩

variable (X) in
/-- **Tom Dieck I (8.20)** on the groups of numerable principal bundles. -/
def alphaNumerable : ↥(numerableClasses X hG hA) →*
    ↥(numerableClasses (Borel G X) unitLie hA) :=
  ((alpha G X A).comp (numerableClasses X hG hA).subtype).codRestrict _
    (fun c => alpha_mem hG hA c.property)

@[simp]
theorem alphaNumerable_val (c : ↥(numerableClasses X hG hA)) :
    (alphaNumerable X hG hA c).val = alpha G X A c.val := rfl

variable (X) in
/-- **Tom Dieck I (8.20)** from equivariant to ordinary homotopy classes. -/
def alphaHomotopy :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    EquivariantHomotopyClasses G X B →* BorelComparison.Classes (Borel G X) (Base A) :=
  letI := classGroup X hG hA
  letI := ordinaryGroup (Borel G X) hA
  (ordinaryEquiv (Borel G X) hA).mulEquiv.symm.toMonoidHom.comp
    ((alphaNumerable X hG hA).comp (classEquiv X hG hA).mulEquiv.toMonoidHom)

/-- Commutativity with the two classification bijections. -/
theorem alphaHomotopy_commutes (c : EquivariantHomotopyClasses G X B) :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    ordinaryEquiv (Borel G X) hA (alphaHomotopy X hG hA c) =
      alphaNumerable X hG hA (classEquiv X hG hA c) :=
  (ordinaryEquiv (Borel G X) hA).apply_symm_apply _

/-- The classifying-space formula for the change-of-base homomorphism. -/
theorem alphaHomotopy_mk {κ : C(Borel G B, Base A)}
    (hκ : alpha G B A (universal G A) = pullOrdinary A κ (ordinaryUniversal A))
    (f : EquivariantMap G X B) :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    alphaHomotopy X hG hA (EquivariantHomotopyClasses.mk f) =
      BorelComparison.Classes.mk (κ.comp (BorelComparison.map f)) := by
  apply (ordinaryEquiv (Borel G X) hA).injective
  rw [alphaHomotopy_commutes]
  exact Subtype.ext (alpha_classifier_formula hκ f)

end TopComb.AbelianBundle
