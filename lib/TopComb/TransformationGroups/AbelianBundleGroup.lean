module

public import TopComb.TransformationGroups.AbelianBundleNumerable

/-!
# The abelian group on equivariant homotopy classes

The universal class and its inverse live on a metrizable space. The product of
the two universal classes on the square also lives on a metrizable space. Hence
all these classes are represented by maps to the classifying space. Pulling back
these maps gives the group operations on arbitrary bases.
-/

@[expose] public section

noncomputable section

open TopologicalSpace

namespace TopComb.AbelianBundle

open TwistedBundle

variable {G A X Y Z : Type*} [Group G] [TopologicalSpace G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

theorem pull_comp (f : EquivariantMap G X Y) (g : EquivariantMap G Y Z)
    (c : Classes G Z A) : pull A (g.comp f) c = pull A f (pull A g c) := by
  induction c using QuotientGroup.induction_on with
  | H d => rfl

variable [IsTopologicalGroup G] [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

local notation "B" => ClassifyingSpace G A
local notation "α₀" => (1 : G →* MulAut A)

attribute [local instance] joinBaseAction
attribute [local instance] continuousAct

/-- Pair two equivariant maps to the same space. -/
def pair (f g : EquivariantMap G X Y) : EquivariantMap G X (Y × Y) :=
  ⟨⟨fun x => (f x, g x), f.continuous.prodMk g.continuous⟩,
    fun a x => Prod.ext (f.map_smul a x) (g.map_smul a x)⟩

include hG hA in
/-- A multiplication on the classifying space inducing tensor product on every base. -/
theorem exists_multiplication :
    ∃ m : EquivariantMap G (B × B) B,
      ∀ f g : EquivariantMap G X B, pull A (m.comp (pair f g)) (universal G A) =
        pull A f (universal G A) * pull A g (universal G A) := by
  have : MetrizableSpace B := joinBase_metrizableSpace α₀ continuous_snd hG hA
  let r : EquivariantMap G (B × B) B := ⟨ContinuousMap.fst, fun _ _ => rfl⟩
  let s : EquivariantMap G (B × B) B := ⟨ContinuousMap.snd, fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ := all_classified hG hA
    (pull A r (universal G A) * pull A s (universal G A))
  refine ⟨m, fun f g => ?_⟩
  rw [pull_comp, ← hm, map_mul, ← pull_comp, ← pull_comp]
  rfl

include hG hA in
/-- An inverse on the classifying space inducing duality on every base. -/
theorem exists_inversion :
    ∃ i : EquivariantMap G B B,
      ∀ f : EquivariantMap G X B, pull A (i.comp f) (universal G A) =
        (pull A f (universal G A))⁻¹ := by
  have : MetrizableSpace B := joinBase_metrizableSpace α₀ continuous_snd hG hA
  obtain ⟨i, hi⟩ := all_classified hG hA (universal G A)⁻¹
  exact ⟨i, fun f => by rw [pull_comp, ← hi, map_inv]⟩

variable (X) in
/-- The subgroup of bundle classes represented by classifying maps. -/
def numerableClasses (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) : Subgroup (Classes G X A) where
  carrier := {c | ∃ f : EquivariantMap G X B, c = pull A f (universal G A)}
  one_mem' := by
    let : ContinuousSMul G Unit := ⟨continuous_snd⟩
    let f : EquivariantMap G X Unit := ⟨ContinuousMap.const X (), fun _ _ => rfl⟩
    obtain ⟨j, hj⟩ := all_classified hG hA (1 : Classes G Unit A)
    exact ⟨j.comp f, by rw [pull_comp, ← hj, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    obtain ⟨m, hm⟩ := exists_multiplication (X := X) hG hA
    exact ⟨m.comp (pair f g), (hm f g).symm⟩
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨i, hi⟩ := exists_inversion (X := X) hG hA
    exact ⟨i.comp f, (hi f).symm⟩

variable [ContinuousSMul G X]

/-- The subgroup consists precisely of classes admitting a numerable representative.
The total space can always be taken in the universe of the induced bundle. -/
theorem mem_numerableClasses (c : Classes G X A) :
    c ∈ numerableClasses X hG hA ↔
      ∃ f : EquivariantMap G X B,
        letI := leftAction α₀ (JoinTotal α₀)
        letI := rightAction α₀ (JoinTotal α₀)
        let h := joinTwisted (α := α₀) continuous_snd
        letI := InducedBundle.mulAction (f := f) h.principal.proj_smul
        letI := h.pullAction (f := f) f.map_smul
        let k := h.pullback (f := f) f.map_smul f.continuous
        k.IsNumerable ∧ c = bundleClass k := by
  let := leftAction α₀ (JoinTotal α₀)
  let := rightAction α₀ (JoinTotal α₀)
  let h := joinTwisted (α := α₀) continuous_snd
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, numerable_join_pullback (α := α₀) continuous_snd (f₀ := f.toContinuousMap)
      f.map_smul, (bundleClass_pullback h f).symm⟩
  · rintro ⟨f, _, he⟩
    exact ⟨f, he.trans (bundleClass_pullback h f)⟩

variable (X) in
/-- Equivariant classification as a bijection onto the numerable subgroup. -/
def classEquiv : EquivariantHomotopyClasses G X B ≃ ↥(numerableClasses X hG hA) := by
  let Φ : EquivariantHomotopyClasses G X B → ↥(numerableClasses X hG hA) :=
    fun c => ⟨classify hG hA c, by
      induction c using EquivariantHomotopyClasses.ind with
      | _ f => exact ⟨f, rfl⟩⟩
  refine Equiv.ofBijective Φ ⟨fun a b hab => (classify hG hA).injective
    (congrArg Subtype.val hab), ?_⟩
  rintro ⟨c, f, hf⟩
  exact ⟨EquivariantHomotopyClasses.mk f, Subtype.ext hf.symm⟩

variable (X) in
/-- The abelian group structure on `[X,B(G,A)]_G`. -/
abbrev classGroup : CommGroup (EquivariantHomotopyClasses G X B) :=
  (classEquiv X hG hA).commGroup

variable (X) in
/-- The change-of-base homomorphism with domain the group of equivariant
homotopy classes of classifying maps. -/
def alphaClasses : letI := classGroup X hG hA
    EquivariantHomotopyClasses G X B →* Classes Unit (Borel G X) A :=
  letI := classGroup X hG hA
  ((alpha G X A).comp (numerableClasses X hG hA).subtype).comp
    (classEquiv X hG hA).mulEquiv.toMonoidHom

theorem alphaClasses_mk (f : EquivariantMap G X B) :
    letI := classGroup X hG hA
    alphaClasses X hG hA (EquivariantHomotopyClasses.mk f) =
      pullOrdinary A (BorelComparison.map f) (alpha G B A (universal G A)) :=
  alpha_classifying f

end TopComb.AbelianBundle
