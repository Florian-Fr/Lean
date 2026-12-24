module

public import TopComb.Smooth.WhitneyTheorem
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Maps.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Functional structures and the orbit spaces of `ℝⁿ⁺ᵐ`

G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.5 (pp. 319–324).

A *functional structure* on a space `X` (`TopComb.Whitney.FunctionalStructure`) assigns to every
open set `U` a subalgebra of `C(U, ℝ)`, stable under restriction to smaller open sets and local
(a continuous function that is in the structure near every point is in it). A map `φ : X → Y` is
a morphism (`TopComb.Whitney.FunctionalStructure.IsMorphism`) if `f ∘ φ` is in the structure of
`X` for every `f` in the structure of `Y`; an isomorphism is a homeomorphism that is a morphism in
both directions.

* `TopComb.Whitney.FunctionalStructure.ofInducing`: the structure on a subspace `X` of a real
  normed space `M` whose functions near `x` are the restrictions of functions smooth near `x`.
  For `X = M` (`TopComb.Whitney.smoothStructure`) these are the smooth functions; for
  `X = ℝ₊ × E` (`TopComb.Whitney.halfSpaceStructure`) these are the functions that are smooth in
  the sense of Section VI.5.
* `TopComb.Whitney.FunctionalStructure.coinduced`: the structure induced on `Y` by a map
  `π : X → Y`: `f` is smooth iff `f ∘ π` is.
* `TopComb.Whitney.firstFactorMulAction` (scoped in `TopComb.Whitney`): a group acting on `V` acts
  on `V × E` through the first factor.
* `TopComb.Whitney.orbitHomeomorph`: for `G` acting on a real inner product space `V` by linear
  isometries, transitively on the unit sphere, the map induced by `θ(x, y) = (‖x‖², y)` is a
  homeomorphism `(V × E)/G ≅ ℝ₊ × E`.
* `TopComb.Whitney.isIso_orbitHomeomorph`: Corollary VI.5.4: this homeomorphism is an
  isomorphism of functional structures, `(V × E)/G` carrying the structure induced by the orbit
  map.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function TopologicalSpace
open scoped ContDiff

namespace TopComb.Whitney

/-! ### Functional structures -/

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The inclusion `V → U` of open sets with `V ≤ U`. -/
def opensInclusion {U V : Opens X} (h : V ≤ U) : C(V, U) :=
  ⟨fun x => ⟨x, h x.2⟩, by fun_prop⟩

/-- The restriction `φ⁻¹(U) → U` of a map `φ : X → Y`. -/
def opensRestrict (φ : C(X, Y)) (U : Opens Y) : C(Opens.comap φ U, U) :=
  ⟨fun x => ⟨φ x, x.2⟩, by fun_prop⟩

/-- **Functional structure** (Bredon, Section VI.1 and VI.5): a sheaf-like assignment to every
open set `U ⊆ X` of a subalgebra of `C(U, ℝ)`, stable under restriction and local. -/
structure FunctionalStructure (X : Type*) [TopologicalSpace X] where
  /-- The functions of the structure on the open set `U`. -/
  sections : ∀ U : Opens X, Subalgebra ℝ C(U, ℝ)
  /-- Restrictions of functions of the structure are in the structure. -/
  restrict_mem : ∀ {U V : Opens X} (h : V ≤ U) {f : C(U, ℝ)}, f ∈ sections U →
    f.comp (opensInclusion h) ∈ sections V
  /-- A function that is in the structure near every point is in the structure. -/
  mem_of_locally : ∀ {U : Opens X} (f : C(U, ℝ)),
    (∀ x : U, ∃ (V : Opens X) (h : V ≤ U), (x : X) ∈ V ∧ f.comp (opensInclusion h) ∈ sections V) →
      f ∈ sections U

namespace FunctionalStructure

/-- **Morphisms of functional structures**: `φ : X → Y` such that `f ∘ φ` is in the structure of
`X` on `φ⁻¹(U)` for every `f` in the structure of `Y` on `U`. -/
def IsMorphism (𝓕 : FunctionalStructure X) (𝓖 : FunctionalStructure Y) (φ : C(X, Y)) : Prop :=
  ∀ (U : Opens Y) (f : C(U, ℝ)), f ∈ 𝓖.sections U →
    f.comp (opensRestrict φ U) ∈ 𝓕.sections (Opens.comap φ U)

/-- **Isomorphisms of functional structures**: homeomorphisms that are morphisms in both
directions. -/
def IsIso (𝓕 : FunctionalStructure X) (𝓖 : FunctionalStructure Y) (e : X ≃ₜ Y) : Prop :=
  IsMorphism 𝓕 𝓖 ⟨e, e.continuous⟩ ∧ IsMorphism 𝓖 𝓕 ⟨e.symm, e.symm.continuous⟩

/-- **The functional structure induced by a map** `π : X → Y`: a function `f` on an open set
`U ⊆ Y` is in the structure iff `f ∘ π` is in the structure of `X` on `π⁻¹(U)`. -/
def coinduced (𝓕 : FunctionalStructure X) (π : C(X, Y)) : FunctionalStructure Y where
  sections U := (𝓕.sections (Opens.comap π U)).comap
    (ContinuousMap.compRightAlgHom ℝ ℝ (opensRestrict π U))
  restrict_mem := by
    intro U V h f hf
    have h' : Opens.comap π V ≤ Opens.comap π U := fun x hx => h hx
    have := 𝓕.restrict_mem h' hf
    simp only [Subalgebra.mem_comap, ContinuousMap.compRightAlgHom_apply] at hf this ⊢
    convert this using 1
    ext x; rfl
  mem_of_locally := by
    intro U f hf
    simp only [Subalgebra.mem_comap, ContinuousMap.compRightAlgHom_apply]
    refine 𝓕.mem_of_locally _ fun x => ?_
    obtain ⟨V, hVU, hxV, hV⟩ := hf ⟨π x, x.2⟩
    refine ⟨Opens.comap π V, fun y hy => hVU hy, hxV, ?_⟩
    simp only [Subalgebra.mem_comap, ContinuousMap.compRightAlgHom_apply] at hV
    convert hV using 1
    ext y; rfl

theorem mem_coinduced {𝓕 : FunctionalStructure X} {π : C(X, Y)} {U : Opens Y} {f : C(U, ℝ)} :
    f ∈ (𝓕.coinduced π).sections U ↔ f.comp (opensRestrict π U) ∈ 𝓕.sections (Opens.comap π U) :=
  Iff.rfl

/-- The orbit map is a morphism for the induced structure. -/
theorem isMorphism_coinduced (𝓕 : FunctionalStructure X) (π : C(X, Y)) :
    IsMorphism 𝓕 (𝓕.coinduced π) π := fun _ _ hf => hf

end FunctionalStructure

/-! ### Smooth structures on subspaces of normed spaces -/

section Normed

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The functions on an open set `U ⊆ X` that near every point agree with a function on `M`
smooth near that point, `X` mapping to `M` by `ι`. -/
def smoothSubalgebra (ι : X → M) (U : Opens X) : Subalgebra ℝ C(U, ℝ) where
  carrier := {f | ∀ p : U, ∃ V ∈ 𝓝 (ι p), ∃ g : M → ℝ, ContDiffOn ℝ ∞ g V ∧
    ∀ q : U, ι q ∈ V → f q = g (ι q)}
  mul_mem' := by
    intro f₁ f₂ h₁ h₂ p
    obtain ⟨V₁, hV₁, g₁, hg₁, e₁⟩ := h₁ p
    obtain ⟨V₂, hV₂, g₂, hg₂, e₂⟩ := h₂ p
    refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, g₁ * g₂, (hg₁.mono inter_subset_left).mul
      (hg₂.mono inter_subset_right), fun q hq => ?_⟩
    simp [e₁ q hq.1, e₂ q hq.2]
  one_mem' := fun p => ⟨univ, univ_mem, fun _ => 1, contDiffOn_const, fun _ _ => rfl⟩
  add_mem' := by
    intro f₁ f₂ h₁ h₂ p
    obtain ⟨V₁, hV₁, g₁, hg₁, e₁⟩ := h₁ p
    obtain ⟨V₂, hV₂, g₂, hg₂, e₂⟩ := h₂ p
    refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, g₁ + g₂, (hg₁.mono inter_subset_left).add
      (hg₂.mono inter_subset_right), fun q hq => ?_⟩
    simp [e₁ q hq.1, e₂ q hq.2]
  zero_mem' := fun p => ⟨univ, univ_mem, fun _ => 0, contDiffOn_const, fun _ _ => rfl⟩
  algebraMap_mem' := fun c p => ⟨univ, univ_mem, fun _ => c, contDiffOn_const, fun _ _ => rfl⟩

theorem mem_smoothSubalgebra {ι : X → M} {U : Opens X} {f : C(U, ℝ)} :
    f ∈ smoothSubalgebra ι U ↔ ∀ p : U, ∃ V ∈ 𝓝 (ι p), ∃ g : M → ℝ, ContDiffOn ℝ ∞ g V ∧
      ∀ q : U, ι q ∈ V → f q = g (ι q) :=
  Iff.rfl

/-- **The smooth functional structure on a subspace of a normed space**: near every point the
functions are restrictions of functions smooth near that point. -/
def FunctionalStructure.ofInducing (ι : X → M) (hι : IsInducing ι) : FunctionalStructure X where
  sections := smoothSubalgebra ι
  restrict_mem := by
    intro U V h f hf p
    obtain ⟨W, hW, g, hg, e⟩ := hf (opensInclusion h p)
    exact ⟨W, hW, g, hg, fun q hq => e (opensInclusion h q) hq⟩
  mem_of_locally := by
    intro U f hf p
    obtain ⟨V, hVU, hpV, hV⟩ := hf p
    obtain ⟨O, hO, hOV⟩ := hι.isOpen_iff.1 V.isOpen
    obtain ⟨W, hW, g, hg, e⟩ := hV ⟨p, hpV⟩
    have hpO : ι p ∈ O := by
      have : (p : X) ∈ ι ⁻¹' O := by rw [hOV]; exact hpV
      exact this
    refine ⟨W ∩ O, inter_mem hW (hO.mem_nhds hpO), g, hg.mono inter_subset_left,
      fun q hq => ?_⟩
    have hqV : (q : X) ∈ V := by
      have : (q : X) ∈ ι ⁻¹' O := hq.2
      rwa [hOV] at this
    exact e ⟨q, hqV⟩ hq.1

/-- The smooth functional structure of a real normed space. -/
def smoothStructure (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] :
    FunctionalStructure M :=
  FunctionalStructure.ofInducing id IsInducing.id

end Normed

/-- The functional structure of `ℝ₊ × E` of Bredon, Section VI.5: functions that extend locally
to smooth functions on `ℝ × E`. -/
def halfSpaceStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FunctionalStructure (halfSpace E) :=
  FunctionalStructure.ofInducing Subtype.val IsInducing.subtypeVal

/-! ### Groups acting on the first factor -/

/-- A group acting on `V` acts on `V × E` through the first factor. -/
@[instance_reducible] def firstFactorMulAction (G V E : Type*) [Group G] [MulAction G V] :
    MulAction G (V × E) where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul G p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

attribute [scoped instance] firstFactorMulAction

theorem firstFactor_smul_def {G V E : Type*} [Group G] [MulAction G V] (g : G) (p : V × E) :
    g • p = (g • p.1, p.2) :=
  rfl

/-! ### The orbit space of `V × E` -/

section Orbit

variable {G V E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MulAction G V] [SMulCommClass ℝ G V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The orbit map `V × E → (V × E)/G`. -/
def orbitProj (G V E : Type*) [Group G] [MulAction G V] [TopologicalSpace V]
    [TopologicalSpace E] : C(V × E, MulAction.orbitRel.Quotient G (V × E)) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The map `θ(x, y) = (‖x‖², y)` into the half-space. -/
def normSqHalf (q : V × E) : halfSpace E := ⟨normSqMap q, normSqMap_nonneg q⟩

theorem continuous_normSqHalf : Continuous (normSqHalf (V := V) (E := E)) :=
  (contDiff_normSqMap.continuous).subtype_mk _

variable (hnorm : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖)
  (htrans : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → ∃ g : G, g • x = y)

omit [InnerProductSpace ℝ V] [SMulCommClass ℝ G V] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hnorm in
theorem normSqHalf_smul (g : G) (q : V × E) : normSqHalf (g • q) = normSqHalf q := by
  simp only [normSqHalf, normSqMap, firstFactor_smul_def, hnorm]

include hnorm in
/-- The map `φ : (V × E)/G → ℝ₊ × E` induced by `θ`. -/
def orbitToHalf : MulAction.orbitRel.Quotient G (V × E) → halfSpace E :=
  Quotient.lift normSqHalf fun a b hab => by
    obtain ⟨g, rfl⟩ := hab
    exact normSqHalf_smul hnorm g b

/-- A unit vector of `V`. -/
def unitVec (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] : V :=
  (exists_norm_eq V zero_le_one).choose

theorem norm_unitVec [Nontrivial V] : ‖unitVec V‖ = 1 :=
  (exists_norm_eq V zero_le_one).choose_spec

/-- The section `ψ(t, y) = [(√t e, y)]` of the orbit map over `ℝ₊ × E`. -/
def halfToOrbit [Nontrivial V] (p : halfSpace E) : MulAction.orbitRel.Quotient G (V × E) :=
  Quotient.mk _ ((√(p : ℝ × E).1) • unitVec V, (p : ℝ × E).2)

omit [SMulCommClass ℝ G V] [NormedSpace ℝ E] in
theorem continuous_halfToOrbit [Nontrivial V] :
    Continuous (halfToOrbit (G := G) (V := V) (E := E)) := by
  refine continuous_quotient_mk'.comp ?_
  exact ((Real.continuous_sqrt.comp (continuous_fst.comp continuous_subtype_val)).smul
    continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include htrans in
theorem halfToOrbit_mk [Nontrivial V] (q : V × E) :
    halfToOrbit (G := G) (normSqHalf q) = Quotient.mk _ q := by
  obtain ⟨x, y⟩ := q
  simp only [halfToOrbit, normSqHalf, normSqMap, Real.sqrt_sq (norm_nonneg x)]
  refine Quotient.sound ?_
  by_cases hx : x = 0
  · subst hx
    exact ⟨1, by simp⟩
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    obtain ⟨g, hg⟩ := htrans (‖x‖⁻¹ • x) (unitVec V) (by simp [norm_smul, hx']) norm_unitVec
    have hg' : g • x = ‖x‖ • unitVec V := by
      rw [← hg, smul_comm ‖x‖ g (‖x‖⁻¹ • x), smul_smul, mul_inv_cancel₀ hx', one_smul]
    exact ⟨g, by show g • (x, y) = _; rw [firstFactor_smul_def, hg']⟩

include hnorm htrans in
/-- **The orbit space `(V × E)/G` is homeomorphic to `ℝ₊ × E`** through `θ(x, y) = (‖x‖², y)`,
for `G` acting on `V` by linear isometries, transitively on the unit sphere. -/
def orbitHomeomorph [Nontrivial V] :
    MulAction.orbitRel.Quotient G (V × E) ≃ₜ halfSpace E where
  toFun := orbitToHalf hnorm
  invFun := halfToOrbit
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h q => exact halfToOrbit_mk htrans q
  right_inv := by
    rintro ⟨⟨t, y⟩, ht⟩
    simp only [halfToOrbit, orbitToHalf, Quotient.lift_mk, normSqHalf, normSqMap]
    congr 1
    simp [norm_smul, norm_unitVec, Real.sq_sqrt (show 0 ≤ t from ht)]
  continuous_toFun := continuous_quot_lift _ continuous_normSqHalf
  continuous_invFun := continuous_halfToOrbit

theorem orbitHomeomorph_mk [Nontrivial V] (q : V × E) :
    (orbitHomeomorph hnorm htrans (Quotient.mk _ q) : ℝ × E) = normSqMap q :=
  rfl

/-- **Corollary VI.5.4**, Bredon, *Introduction to Compact Transformation Groups*, Corollary
VI.5.4 (p. 324): for `G` acting on the nonzero real inner product space `V` by linear isometries,
transitively on the unit sphere, the homeomorphism `φ : (V × E)/G → ℝ₊ × E` induced by
`θ(x, y) = (‖x‖², y)` is an isomorphism of functional structures (a diffeomorphism), the orbit
space carrying the structure induced by the orbit map. -/
theorem isIso_orbitHomeomorph [Nontrivial V] [FiniteDimensional ℝ E] :
    ((smoothStructure (V × E)).coinduced (orbitProj G V E)).IsIso (halfSpaceStructure E)
      (orbitHomeomorph hnorm htrans) := by
  constructor
  · -- `φ` is a morphism: `f ∘ θ` is smooth for `f` smooth on `ℝ₊ × E`
    intro U f hf
    rw [FunctionalStructure.mem_coinduced]
    intro v
    obtain ⟨W, hW, g, hg, e⟩ := hf (opensRestrict _ U (opensRestrict (orbitProj G V E) _ v))
    refine ⟨normSqMap ⁻¹' W, contDiff_normSqMap.continuous.continuousAt.preimage_mem_nhds hW,
      g ∘ normSqMap, hg.comp contDiff_normSqMap.contDiffOn fun _ h => h, fun w hw => ?_⟩
    exact e (opensRestrict _ U (opensRestrict (orbitProj G V E) _ w)) hw
  · -- `φ⁻¹` is a morphism: Corollary VI.5.3
    intro U f hf
    rw [FunctionalStructure.mem_coinduced] at hf
    set φ := orbitHomeomorph (E := E) hnorm htrans
    -- the open set of `ℝ × E` corresponding to `φ(U)`
    obtain ⟨O, hO, hOU⟩ := IsInducing.subtypeVal.isOpen_iff.1
      (Opens.comap ⟨φ.symm, φ.symm.continuous⟩ U).isOpen
    have hmemO : ∀ p : halfSpace E, (p : ℝ × E) ∈ O ↔ φ.symm p ∈ U := by
      intro p
      have : p ∈ Subtype.val ⁻¹' O ↔ p ∈ (Opens.comap ⟨φ.symm, φ.symm.continuous⟩ U : Set _) := by
        rw [hOU]
      exact this
    -- the function on `ℝ × E`
    classical
    let F : ℝ × E → ℝ := fun p => if h : 0 ≤ p.1 ∧ p ∈ O then
      f ⟨φ.symm ⟨p, h.1⟩, ((hmemO ⟨p, h.1⟩).1 h.2)⟩ else 0
    have hF : ∀ q : V × E, normSqMap q ∈ O →
        ∃ hq : orbitProj G V E q ∈ U, F (normSqMap q) = f ⟨orbitProj G V E q, hq⟩ := by
      intro q hq
      have hU : φ.symm (normSqHalf q) ∈ U := (hmemO (normSqHalf q)).1 hq
      have hsymm : φ.symm (normSqHalf q) = orbitProj G V E q :=
        halfToOrbit_mk htrans q
      refine ⟨hsymm ▸ hU, ?_⟩
      simp only [F, normSqMap_nonneg q, hq, and_self, ↓reduceDIte]
      congr 1
      exact Subtype.ext hsymm
    -- `F ∘ θ` is smooth on `θ⁻¹(O)`
    have hsm : ContDiffOn ℝ ∞ (F ∘ normSqMap (V := V)) (normSqMap ⁻¹' O) := by
      intro q hq
      obtain ⟨hqU, -⟩ := hF q hq
      obtain ⟨W, hW, g, hg, e⟩ := hf ⟨q, hqU⟩
      refine ContDiffAt.contDiffWithinAt ((hg.contDiffAt hW).congr_of_eventuallyEq ?_)
      filter_upwards [hW, (hO.preimage contDiff_normSqMap.continuous).mem_nhds hq] with w hwW hwO
      obtain ⟨hwU, hFw⟩ := hF w hwO
      rw [Function.comp_apply, hFw]
      exact e ⟨w, hwU⟩ hwW
    have hsmooth : SmoothOnHalf F O := (smoothOnHalf_iff_contDiffOn_comp hO).2 hsm
    intro p
    have hpO : ((p : halfSpace E) : ℝ × E) ∈ O := (hmemO p).2 p.2
    obtain ⟨W, hW, g, hg, e⟩ := hsmooth _ hpO (p : halfSpace E).2
    refine ⟨W, hW, g, hg, fun q hq => ?_⟩
    have hqO : ((q : halfSpace E) : ℝ × E) ∈ O := (hmemO q).2 q.2
    rw [← e _ hq (q : halfSpace E).2]
    have hq0 : 0 ≤ ((q : halfSpace E) : ℝ × E).1 := (q : halfSpace E).2
    simp only [F, hq0, hqO, and_self, ↓reduceDIte]
    rfl

end Orbit

end TopComb.Whitney
