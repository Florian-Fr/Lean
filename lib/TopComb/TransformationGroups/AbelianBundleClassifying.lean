module

public import TopComb.TransformationGroups.AbelianBundlePullback
public import TopComb.TransformationGroups.TwistedClassification

/-!
# Classifying maps for the Borel homomorphism

For compact Lie groups, the equivariant homotopy classes of maps to `B(G,A)`
embed in the group of all bundle classes. Their image consists exactly of the
classes admitting a numerable representative. The homomorphism on these classes
is obtained by applying the Borel construction to the classifying map and pulling
back the Borel image of the universal class.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.AbelianBundle

open TwistedBundle

variable (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The join model of `B(G,A)`. -/
abbrev ClassifyingSpace := JoinBase (1 : G →* MulAut A)

local notation "α₀" => (1 : G →* MulAut A)

attribute [local instance] joinBaseAction
local instance joinFiber : MulAction A (JoinTotal α₀) := leftAction α₀ _
local instance joinAct : MulAction G (JoinTotal α₀) := rightAction α₀ _
local instance continuousAct : ContinuousSMul G (ClassifyingSpace G A) :=
  continuous_join_base (α := α₀) continuous_snd

/-- The universal equivariant principal bundle class. -/
def universal : Classes G (ClassifyingSpace G A) A :=
  bundleClass (joinTwisted (α := α₀) continuous_snd)

variable {G A} {X E : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace E] [MulAction G E] [MulAction A E] {p : E → X}

/-- Every numerable bundle class is a pullback of the universal class. -/
theorem exists_classifying_map (h : IsTwistedBundle α₀ p) (hn : h.IsNumerable) :
    ∃ f : EquivariantMap G X (ClassifyingSpace G A),
      bundleClass h = pull A f (universal G A) := by
  obtain ⟨f, hf, hi⟩ := exists_iso_join_pullback h hn
  let k := joinTwisted (α := α₀) continuous_snd
  let := InducedBundle.mulAction (f := f) k.principal.proj_smul
  let := k.pullAction (f := f) hf
  let u : EquivariantMap G X (ClassifyingSpace G A) := ⟨f, hf⟩
  refine ⟨u, ?_⟩
  unfold universal
  rw [← bundleClass_pullback k u]
  exact (bundleClass_eq_iff_iso h _).mpr hi

/-- The image of the universal class after applying the Borel construction. -/
theorem alpha_classifying (f : EquivariantMap G X (ClassifyingSpace G A)) :
    alpha G X A (pull A f (universal G A)) =
      pullOrdinary A (BorelComparison.map f)
        (alpha G (ClassifyingSpace G A) A (universal G A)) := by
  exact alpha_natural _ _

variable [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

include hG hA in
/-- For compact Lie groups, the universal class distinguishes precisely the
equivariant homotopy classes of classifying maps. -/
theorem pull_universal_eq_iff (f g : EquivariantMap G X (ClassifyingSpace G A)) :
    pull A f (universal G A) = pull A g (universal G A) ↔ EquivariantHomotopic f g := by
  let k := joinTwisted (α := α₀) continuous_snd
  let := InducedBundle.mulAction (f := f) k.principal.proj_smul
  let := InducedBundle.mulAction (f := g) k.principal.proj_smul
  let := k.pullAction (f := f) f.map_smul
  let := k.pullAction (f := g) g.map_smul
  unfold universal
  rw [← bundleClass_pullback k f, ← bundleClass_pullback k g, bundleClass_eq_iff_iso]
  have h := pullbacksIso_iff (α := α₀) continuous_snd (f₀ := f.toContinuousMap)
    (f₁ := g.toContinuousMap) f.map_smul g.map_smul hG hA
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨H, hH⟩
    exact ⟨⟨H, hH⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.toHomotopy, H.prop'⟩

/-- The identification of `[X,B(G,A)]_G` with its image in the group of bundle
classes. The target also allows bundles without a numeration. -/
def classify (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) :
    EquivariantHomotopyClasses G X (ClassifyingSpace G A) ↪ Classes G X A where
  toFun := Quotient.lift (fun f => pull A f (universal G A))
    (fun f g => (pull_universal_eq_iff hG hA f g).mpr)
  inj' := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun f g h => ?_)
    exact EquivariantHomotopyClasses.mk_eq_mk_iff.mpr
      ((pull_universal_eq_iff hG hA f g).mp h)

@[simp]
theorem classify_mk (f : EquivariantMap G X (ClassifyingSpace G A)) :
    classify hG hA (EquivariantHomotopyClasses.mk f) = pull A f (universal G A) := rfl

/-- The comparison expressed directly on classifying maps, using the Borel
construction on the map and on the universal bundle. -/
theorem alpha_classify (f : EquivariantMap G X (ClassifyingSpace G A)) :
    alpha G X A (classify hG hA (EquivariantHomotopyClasses.mk f)) =
      pullOrdinary A (BorelComparison.map f)
        (alpha G (ClassifyingSpace G A) A (universal G A)) :=
  alpha_classifying f

end TopComb.AbelianBundle
