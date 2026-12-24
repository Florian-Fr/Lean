module

public import TopComb.TransformationGroups.SecondClassificationTheoremExists
public import TopComb.TransformationGroups.FirstClassification

/-!
# The sets classified by the Second Classification Theorem

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.6.1
and Corollary V.6.2 (p. 257). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups,
`N = N(H)/H`, `S ⊆ N` the image of `N(H) ∩ N(K)`, and `ρ = G/H ×_N P` a regular bundle over `X₁`.

* `TopComb.ProperSpaceOver`: a proper Hausdorff `G`-space over `X` with regular bundle `ρ`;
  `TopComb.ProperSpaceClasses`: their classes up to equivalence over `X`.
* `TopComb.ProperSpaceOver.ofReduction`: the space `Y(ρ, (Q, f))` of an `S`-reduction
  `f : Q → P|B₁`.
* `TopComb.MapClasses B Y`: the set `[B, Y]` of homotopy classes of maps;
  `TopComb.RegularMapInvariants`: the set `[B, N ⧸ S]/π₀(N)` of Corollary V.6.2, the quotient of
  `[B, N ⧸ S]` by the action of `N` by translation, which factors through `π₀(N)`
  (`TopComb.MapClasses.smul_eq_of_joined`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

/-! ### Homotopy classes of maps -/

section MapClasses

variable (B Y : Type*) [TopologicalSpace B] [TopologicalSpace Y]

/-- Homotopy of maps `B → Y` as a setoid. -/
def mapHomotopySetoid : Setoid C(B, Y) where
  r := ContinuousMap.Homotopic
  iseqv := ⟨ContinuousMap.Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- **The set `[B, Y]`** of homotopy classes of maps `B → Y`. -/
abbrev MapClasses : Type _ :=
  Quotient (mapHomotopySetoid B Y)

variable {B Y} {N : Type*} [Group N] [TopologicalSpace N] [MulAction N Y]

/-- The translate `n • f` of a map `f : B → Y`. -/
def translateMap [ContinuousConstSMul N Y] (n : N) (f : C(B, Y)) : C(B, Y) :=
  ⟨fun b => n • f b, (continuous_const_smul n).comp f.continuous⟩

omit [TopologicalSpace N] in
theorem translateMap_apply [ContinuousConstSMul N Y] (n : N) (f : C(B, Y)) (b : B) :
    translateMap n f b = n • f b :=
  rfl

/-- **The action of `N` on `[B, Y]`** by translation in `Y`. -/
instance MapClasses.instMulAction [ContinuousConstSMul N Y] : MulAction N (MapClasses B Y) where
  smul n := Quotient.map (translateMap n) fun _ _ h =>
    (ContinuousMap.Homotopic.refl ⟨(n • · : Y → Y), continuous_const_smul n⟩).comp h
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk _) (ContinuousMap.ext fun b => one_smul N (f b))
  mul_smul m n x := by
    induction x using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk _) (ContinuousMap.ext fun b => mul_smul m n (f b))

omit [TopologicalSpace N] in
theorem MapClasses.smul_mk [ContinuousConstSMul N Y] (n : N) (f : C(B, Y)) :
    n • (Quotient.mk _ f : MapClasses B Y) = Quotient.mk _ (translateMap n f) :=
  rfl

/-- **The action of `N` on `[B, Y]` factors through `π₀(N)`**: elements in the same path
component act alike. -/
theorem MapClasses.smul_eq_of_joined [ContinuousSMul N Y] {n n' : N} (h : Joined n n')
    (x : MapClasses B Y) : n • x = n' • x := by
  induction x using Quotient.inductionOn with
  | h f =>
  obtain ⟨γ⟩ := h
  exact Quotient.sound ⟨{
    toFun := fun p => γ p.1 • f p.2
    continuous_toFun := (γ.continuous.comp continuous_fst).smul (f.continuous.comp continuous_snd)
    map_zero_left := fun b => by simp [translateMap_apply]
    map_one_left := fun b => by simp [translateMap_apply] }⟩

end MapClasses

universe u

attribute [local instance] balancedProductSMulLeft

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type u} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)

/-! ### Proper `G`-spaces with regular bundle `ρ` -/

/-- **A proper `G`-space over `X` with regular bundle `ρ = G/H ×_N P`** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem V.6.1 (p. 257)): a Hausdorff `G`-space `Y` over `X` with
orbit types `τ`, proper with respect to `(H, K)`, whose part over `X₁` is equivalent over `X₁` to
`G/H ×_N P`. -/
structure ProperSpaceOver where
  /-- The total space. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [mulAction : MulAction G carrier]
  [continuousSMul : ContinuousSMul G carrier]
  [t2Space : T2Space carrier]
  /-- The structure of a `G`-space over `X`. -/
  space : SpaceOver τ carrier
  isProper : IsProper.{u, u, u, u, u} hHK c space
  regular : (space.restrict c.regular).Equivalent
    (regularSpaceOver c hP (orbitType_regular_of_forall_ne c hτH))

attribute [instance] ProperSpaceOver.topologicalSpace ProperSpaceOver.mulAction
  ProperSpaceOver.continuousSMul ProperSpaceOver.t2Space

/-- Equivalence over `X` of proper `G`-spaces. -/
def properSpaceSetoid : Setoid (ProperSpaceOver hHK c hP hτH) where
  r Y Y' := Y.space.Equivalent Y'.space
  iseqv := ⟨fun Y => ⟨EquivariantHomeomorph.refl G Y.carrier, fun _ => rfl⟩,
    fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The equivalence classes over `X` of proper `G`-spaces over `X` with regular bundle `ρ`**
(Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.1 (p. 257)). -/
abbrev ProperSpaceClasses : Type (u + 1) :=
  Quotient (properSpaceSetoid hHK c hP hτH)

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

/-- **The proper `G`-space `Y(ρ, (Q, f))`** of an `S`-reduction `f : Q → P|B₁` (Bredon,
*Introduction to Compact Transformation Groups*, p. 255). -/
def ProperSpaceOver.ofReduction [T2Space P] {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B} {f : Q → regularTop c hP}
    (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f) :
    ProperSpaceOver hHK c hP hτH :=
  letI := continuousSMul_secondClassSpace hHK c hP hG hH hK hτH hf
  letI := t2Space_secondClassSpace hHK c hP hG hH hK hτH hf
  letI := continuousSMul_regularSpace c hP
  letI := continuousSMul_singularSpace hHK c hP hG hH hK hf
  letI := hP.continuousSMul
  letI := t2Space_balancedProduct (E := P) hH
  letI := t2Space_singularSpace hHK c hP hG hH hK hf
  ⟨secondClassSpace hHK c hP hf hτH, secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH,
    isProper_secondClassSpaceOver hHK c hP hf hτH hG hH hK hτK,
    glueSpaceOver_restrict_regular_equivalent _ _⟩

/-! ### The set `[B, N ⧸ S]/π₀(N)` -/

/-- **The set `[B, N ⧸ S]/π₀(N)`** of Corollary V.6.2 (Bredon, *Introduction to Compact
Transformation Groups*, p. 257): homotopy classes of maps `B → N ⧸ S` modulo the translations by
`N`, which act through `π₀(N)` (`TopComb.MapClasses.smul_eq_of_joined`). -/
abbrev RegularMapInvariants (B : Type*) [TopologicalSpace B] : Type _ :=
  Quotient (MulAction.orbitRel (NormalizerQuotient H)
    (MapClasses B (NormalizerQuotient H ⧸ normalizerInfQuotient hHK)))

end TopComb
