module

public import TopComb.TransformationGroups.TubeTheoremSections
public import TopComb.TransformationGroups.TubeTheoremStraightening
public import TopComb.TransformationGroups.StraighteningQuotient
public import TopComb.TransformationGroups.ReductionHomotopy
public import TopComb.TransformationGroups.ReductionHomotopyEquivalence

/-!
# The Tube Theorem

Theorem V.4.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 242–244. Let `G` be a compact Lie group, `H ⊆ K` closed subgroups, `π : G/H → G/K` the
canonical projection, `T = Homeo_I^G(M_π)` and `S = [N(H) ∩ N(K)]/H ⊆ T` (the range of
`TopComb.straighteningHom`). For a Hausdorff `G`-space `W` over `I × B` with local cross sections
whose isotropy groups are `K` over `0 × B` and `H` elsewhere:

* `TopComb.exists_tubeReduction`: there are a principal `S`-bundle `X → B` and an equivariant
  homeomorphism `M_π ×_S X ≅ W` over `I × B` (Theorem V.3.3(a) applied to the frame bundle
  `Y → B` of `W ≅ M_π ×_T Y`, with the Straightening Lemma V.4.1), and `M_φ ≅ W` over `I × B`
  for `φ = π ×_S X` (`TopComb.exists_tubeCylinder`: `M_φ ≅ M_π ×_S X`);
* `TopComb.exists_tubeReduction_unique`: the bundle `X` is unique up to equivalence (an equivariant
  homeomorphism `M_π ×_S X ≅ M_π ×_S X'` over `I × B` is a `T`-equivalence, and Theorem V.3.3(b)
  deforms it to an `S`-equivalence);
* `TopComb.exists_tubeTheorem`: Theorem V.4.2 for a connected base, from the local cross sections
  of `TopComb.exists_hasCylinderSections`.

The general step is `TopComb.reductionBalancedHomeomorph`: for an `S`-reduction `f : X → Y` of a
principal `T`-bundle, `[a, x] ↦ [a, f x]` is a homeomorphism `A ×_S X ≅ A ×_T Y`.

The hypotheses on `B` follow the book with these readings: `I × B` hereditarily paracompact (the
hypothesis of the covering homotopy theorem) in place of `B` paracompact, locally connected and of
the homotopy type of a CW complex, and the subgroup `H` of type `G/H` chosen inside `K`, so that
`π` is the canonical projection, as in the proof of the book.

The height `M_π → I` of `TauCeti.MappingCylinder` puts the base `G/K` at height `1`; the
coordinate `t` of the book on `I × B` is `1 - height` (`unitInterval.symm`).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder

/-! ### Associated bundles of a reduction -/

section Reduction

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {A X Y B : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [MulAction T A] [MulAction S X] [MulAction T Y]
  {pX : X → B} {pY : Y → B} {f : X → Y}

variable (A) in
/-- The map `A ×_S X → A ×_T Y`, `[a, x] ↦ [a, f x]`, of an `S`-reduction `f : X → Y`. -/
def reductionBalancedMap (hf : IsReduction S pX pY f) :
    BalancedProduct S A X → BalancedProduct T A Y :=
  Quotient.lift (fun z : A × X => BalancedProduct.mk T z.1 (f z.2)) fun z z' h => by
    obtain ⟨s, hs⟩ := h
    subst hs
    exact Quotient.sound ⟨(s : T), Prod.ext rfl (hf.map_smul s z'.2).symm⟩

omit [IsTopologicalGroup T] [TopologicalSpace A] in
theorem reductionBalancedMap_mk (hf : IsReduction S pX pY f) (a : A) (x : X) :
    reductionBalancedMap A hf (BalancedProduct.mk S a x) = BalancedProduct.mk T a (f x) :=
  rfl

omit [IsTopologicalGroup T] [TopologicalSpace A] in
theorem bijective_reductionBalancedMap (hY : HasEquivariantCharts T pY)
    (hf : IsReduction S pX pY f) : Bijective (reductionBalancedMap A hf) := by
  refine ⟨fun z z' h => ?_, fun z => ?_⟩
  · induction z using Quotient.inductionOn with
    | h z =>
    induction z' using Quotient.inductionOn with
    | h z' =>
    have h' : BalancedProduct.mk T z.1 (f z.2) = BalancedProduct.mk T z'.1 (f z'.2) := h
    obtain ⟨t, ht1, ht2⟩ := BalancedProduct.mk_eq_mk_iff.1 h'
    have hp : pX z'.2 = pX z.2 := by
      rw [← hf.proj_apply, ← hf.proj_apply, ← ht2, hY.proj_smul]
    obtain ⟨s, hs⟩ := hf.hasEquivariantCharts.exists_smul_eq hp
    have hts : (s : T) = t := by
      have h1 : ((s : T)⁻¹ * t) • f z'.2 = f z'.2 := by
        rw [mul_smul, ht2, ← hs, hf.map_smul, inv_smul_smul]
      exact inv_mul_eq_one.1 (hY.eq_one_of_smul_eq h1)
    refine Quotient.sound ⟨s, Prod.ext ?_ hs⟩
    change (s : T) • z'.1 = z.1
    rw [hts, ht1]
  · induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨a, y⟩ := z
    obtain ⟨x, hx⟩ := hf.hasEquivariantCharts.surjective (pY y)
    obtain ⟨t, ht⟩ := hY.exists_smul_eq (x := f x) (y := y) (by rw [hf.proj_apply, hx])
    refine ⟨BalancedProduct.mk S (t⁻¹ • a) x, ?_⟩
    change BalancedProduct.mk T (t⁻¹ • a) (f x) = BalancedProduct.mk T a y
    rw [BalancedProduct.mk_smul_left, inv_inv, ht]

variable [ContinuousSMul T A]

/-- **The associated bundles of a reduction** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2, p. 244: the induced homeomorphism `M_π ×_S X ≅ M_π ×_T Y`). For an
`S`-reduction `f : X → Y` of a principal `T`-bundle `Y → B` and a `T`-space `A`,
`[a, x] ↦ [a, f x]` is a homeomorphism `A ×_S X ≅ A ×_T Y`. Over a chart of `X` with section
`ρ`, the inverse is `[a, y] ↦ [τ(y)⁻¹ a, ρ(p_Y y)]` for the translation function
`τ(y) = τ(f ρ(p_Y y), y)` of `Y`. -/
def reductionBalancedHomeomorph (hY : HasEquivariantCharts T pY) (hf : IsReduction S pX pY f) :
    BalancedProduct S A X ≃ₜ BalancedProduct T A Y :=
  have := hY.continuousSMul
  have := hf.hasEquivariantCharts.continuousSMul
  let e := Equiv.ofBijective _ (bijective_reductionBalancedMap (A := A) hY hf)
  { toEquiv := e
    continuous_toFun := isOpenQuotientMap_balancedProduct_mk.isQuotientMap.continuous_iff.2
      (continuous_quotient_mk'.comp (continuous_fst.prodMk (hf.continuous.comp continuous_snd)))
    continuous_invFun := by
      rw [isOpenQuotientMap_balancedProduct_mk.isQuotientMap.continuous_iff,
        continuous_iff_continuousAt]
      rintro ⟨a₀, y₀⟩
      obtain ⟨φ, -, hb⟩ := hf.hasEquivariantCharts.exists_chart (pY y₀)
      set O : Set (A × Y) := {q | pY q.2 ∈ φ.base}
      have hO : IsOpen O := φ.isOpen_base.preimage (hY.continuous_proj.comp continuous_snd)
      refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hb)
      rw [continuousOn_iff_continuous_domRestrict]
      let u : O → φ.base := fun q => ⟨pY (q : A × Y).2, q.2⟩
      have hu : Continuous u :=
        (hY.continuous_proj.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      let ρ : φ.base → X := fun b => φ (1, b)
      have hρ : Continuous ρ := continuous_subtype_val.comp
        (φ.toHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
      have hmem : ∀ q : O, (f (ρ (u q)), (q : A × Y).2) ∈ translationDomain T Y := fun q =>
        hY.exists_smul_eq (by rw [hf.proj_apply]; exact φ.proj_apply _)
      let τ : O → T := fun q => translationFunction ⟨_, hmem q⟩
      have hτ : Continuous τ := hY.continuous_translationFunction.comp
        (((hf.continuous.comp (hρ.comp hu)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      refine Continuous.congr (f := fun q : O =>
          BalancedProduct.mk S ((τ q)⁻¹ • (q : A × Y).1) (ρ (u q)))
        (continuous_quotient_mk'.comp
          ((hτ.inv.smul (continuous_fst.comp continuous_subtype_val)).prodMk (hρ.comp hu)))
        fun q => ?_
      symm
      refine e.symm_apply_eq.2 ?_
      change BalancedProduct.mk T (q : A × Y).1 (q : A × Y).2 =
        BalancedProduct.mk T ((τ q)⁻¹ • (q : A × Y).1) (f (ρ (u q)))
      rw [BalancedProduct.mk_smul_left, inv_inv]
      exact congrArg (BalancedProduct.mk T (q : A × Y).1)
        (translationFunction_smul (⟨_, hmem q⟩ : translationDomain T Y)).symm }

theorem reductionBalancedHomeomorph_mk (hY : HasEquivariantCharts T pY)
    (hf : IsReduction S pX pY f) (a : A) (x : X) :
    reductionBalancedHomeomorph hY hf (BalancedProduct.mk S a x) = BalancedProduct.mk T a (f x) :=
  rfl

end Reduction

/-! ### The straightening group of the canonical projection -/

section Canonical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

omit [CompactSpace G] in
/-- **`Homeo_I^G(M_π)` is Hausdorff.** -/
theorem t2Space_straighteningGroup (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    T2Space (straighteningGroup hHK) :=
  have := t2Space_cylinder (hHK := hHK) hH hK
  inferInstance

/-- **`[N(H) ∩ N(K)]/H` is closed in `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 238), for a compact Lie group `G` and closed `H ⊆ K`. -/
theorem isClosed_range_straighteningHom (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    IsClosed ((straighteningHom hHK).range : Set (straighteningGroup hHK)) := by
  have h := (isClosedEmbedding_straighteningQuotient hHK hG hH hK).isClosed_range
  convert h using 1
  ext φ
  refine ⟨fun hφ => ⟨(straighteningQuotientEquiv hHK).symm ⟨φ, hφ⟩, ?_⟩, ?_⟩
  · simp only [MulEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    exact (straighteningQuotientEquiv hHK x).2

include hHK in
/-- **The inclusion `[N(H) ∩ N(K)]/H ⊆ Homeo_I^G(M_π)` is a homotopy equivalence** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma V.4.1, p. 238: a strong deformation
retract), for a compact Lie group `G` and closed `H ⊆ K`. -/
theorem exists_homotopyEquiv_range_straighteningHom
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) :
    ∃ e : ContinuousMap.HomotopyEquiv (straighteningHom hHK).range (straighteningGroup hHK),
      ∀ s, e s = (s : straighteningGroup hHK) := by
  obtain ⟨Φ, h0, h1, hfix, -⟩ := exists_equivariantDeformation_straighteningGroup hHK hH hK hG
  let ι : C((straighteningHom hHK).range, straighteningGroup hHK) := ⟨Subtype.val,
    continuous_subtype_val⟩
  let r : C(straighteningGroup hHK, (straighteningHom hHK).range) :=
    ⟨fun φ => ⟨Φ (1, φ), h1 φ⟩,
      (Φ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hri : r.comp ι = ContinuousMap.id _ :=
    ContinuousMap.ext fun s => Subtype.ext (hfix 1 s s.2)
  let F : ContinuousMap.Homotopy (ContinuousMap.id (straighteningGroup hHK)) (ι.comp r) :=
    { toContinuousMap := Φ
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  exact ⟨⟨ι, r, by rw [hri], ⟨F.symm⟩⟩, fun _ => rfl⟩

omit [CompactSpace G] in
/-- The actions of `G` and of `[N(H) ∩ N(K)]/H ⊆ Homeo_I^G(M_π)` on `M_π` commute. -/
theorem smulCommClass_range_straighteningHom :
    SMulCommClass G (straighteningHom hHK).range Mπ :=
  ⟨fun g l m => ((mem_equivariantHomeomorphOver.1
    ((l : straighteningGroup hHK) : equivariantHomeomorphOver G (height π₀)).2).1 g m).symm⟩

omit [CompactSpace G] in
/-- **`[N(H) ∩ N(K)]/H` preserves the cylinder structure of `M_π`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 244): `n` maps `[t, g H]` to `[t, g n⁻¹ H]` and `g K` to
`g n⁻¹ K`. -/
theorem preservesCylinder_range_straighteningHom :
    PreservesCylinder (straighteningHom hHK).range π₀ := by
  rintro ⟨_, n, rfl⟩
  refine ⟨⟨fun x : G ⧸ H => ((x.out * (n : G)⁻¹ : G) : G ⧸ H), fun q => ?_⟩,
    ⟨fun y : G ⧸ K => ((y.out * (n : G)⁻¹ : G) : G ⧸ K), fun y => ?_⟩⟩
  · obtain ⟨t, x⟩ := q
    have h := straighteningHom_apply_mkCyl hHK n t x.out
    rw [QuotientGroup.out_eq'] at h
    exact h
  · have h := straighteningHom_apply_mkBase hHK n y.out
    rw [QuotientGroup.out_eq'] at h
    exact h

namespace TubeTheorem

/-- The action of `[N(H) ∩ N(K)]/H` on `G/H`: `n` acts by `g H ↦ g n⁻¹ H`. -/
scoped instance rangeSourceAction : MulAction (straighteningHom hHK).range (G ⧸ H) :=
  (preservesCylinder_range_straighteningHom hHK).sourceAction

/-- The action of `[N(H) ∩ N(K)]/H` on `G/K`: `n` acts by `g K ↦ g n⁻¹ K`. -/
scoped instance rangeTargetAction : MulAction (straighteningHom hHK).range (G ⧸ K) :=
  (preservesCylinder_range_straighteningHom hHK).targetAction

end TubeTheorem

open scoped TubeTheorem

omit [CompactSpace G] in
/-- **`π` is `[N(H) ∩ N(K)]/H`-equivariant.** -/
theorem cosetProjection_range_smul (l : (straighteningHom hHK).range) (x : G ⧸ H) :
    cosetProjection hHK (l • x) = l • cosetProjection hHK x :=
  (preservesCylinder_range_straighteningHom hHK).map_smul l x

omit [CompactSpace G] in
theorem smulCommClass_range_source : SMulCommClass G (straighteningHom hHK).range (G ⧸ H) :=
  have := smulCommClass_range_straighteningHom hHK
  (preservesCylinder_range_straighteningHom hHK).smulCommClass_source
    (fun g q => TopComb.MappingCylinder.smul_mkCyl g q.1 q.2)

omit [CompactSpace G] in
theorem smulCommClass_range_target : SMulCommClass G (straighteningHom hHK).range (G ⧸ K) :=
  have := smulCommClass_range_straighteningHom hHK
  (preservesCylinder_range_straighteningHom hHK).smulCommClass_target
    (fun g y => TopComb.MappingCylinder.smul_mkBase g y)

attribute [local instance] smulCommClass_range_straighteningHom smulCommClass_range_source
  smulCommClass_range_target balancedProductSMulLeft continuousConstSMul_balancedProductSMulLeft

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

include hH hK in
/-- **`M_{π ×_S P} ≅ M_π ×_S P`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.4.2, second part, and its proof, p. 244), for the canonical projection
`π : G/H → G/K` and `S = [N(H) ∩ N(K)]/H`. For any `S`-space `P` with an `S`-invariant map
`p : P → B`, the mapping cylinder of `φ = π ×_S P` is equivalent to `M_π ×_S P` by a
`G`-homeomorphism `Θ` over `I × B`: if `Θ(m) = [z, x]`, then `m` and `z` have the same height and
`m` lies over `p(x)` (through the retraction `M_φ → G/K ×_S P`). -/
theorem exists_tubeCylinder (P : Type*) [TopologicalSpace P]
    [MulAction (straighteningHom hHK).range P] {B : Type*} (p : P → B)
    (hp : ∀ (l : (straighteningHom hHK).range) x, p (l • x) = p x) :
    ∃ Θ : EquivariantHomeomorph G
      (MappingCylinder (balancedEquivariantMap P (cosetProjection hHK)
        (cosetProjection_range_smul hHK)).toContinuousMap)
      (BalancedProduct (straighteningHom hHK).range Mπ P),
      ∀ m z x, Θ m = BalancedProduct.mk _ z x →
        height _ m = height π₀ z ∧ balancedProj _ _ p (proj _ m) = p x := by
  have : IsClosed (H : Set G) := hH
  have : IsClosed (K : Set G) := hK
  have hcyl := (preservesCylinder_range_straighteningHom hHK).smul_mkCyl
  have hbase := (preservesCylinder_range_straighteningHom hHK).smul_mkBase
  refine ⟨balancedCylinderEquivariantHomeomorph (cosetProjection hHK)
    (cosetProjection_range_smul hHK) hcyl hbase, fun m z x hz => ⟨?_, ?_⟩⟩
  · exact balancedCylinderHomeomorph_height (cosetProjection_range_smul hHK) hcyl hbase m hz
  · exact balancedCylinderHomeomorph_proj (cosetProjection_range_smul hHK) hcyl hbase p hp m hz

end Canonical

/-! ### The Tube Theorem -/

section Tube

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) {B : Type v} {W : Type w} [TopologicalSpace B]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  {ω : I × B → OrbitType G} (s : SpaceOver ω W)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

variable {X X' : Type*} [TopologicalSpace X] [MulAction (straighteningHom hHK).range X]
  [TopologicalSpace X'] [MulAction (straighteningHom hHK).range X'] {pX : X → B} {pX' : X' → B}

omit [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- Two presentations `e : M_π ×_S X ≅ W` and `e' : M_π ×_S X' ≅ W` over `I × B` give the map
`e'⁻¹ e : M_π ×_S X → M_π ×_S X'` over `B`. -/
theorem balancedProj_tubeTransition (hX : HasEquivariantCharts (straighteningHom hHK).range pX)
    (hX' : HasEquivariantCharts (straighteningHom hHK).range pX')
    (e : BalancedProduct (straighteningHom hHK).range Mπ X ≃ₜ W)
    (hep : ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX x))
    (e' : BalancedProduct (straighteningHom hHK).range Mπ X' ≃ₜ W)
    (hep' : ∀ m x, s.proj (e' (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX' x))
    (z : BalancedProduct (straighteningHom hHK).range Mπ X) :
    balancedProj _ Mπ pX' (e'.symm (e z)) = balancedProj _ Mπ pX z := by
  induction z using Quotient.inductionOn with
  | h z =>
  obtain ⟨⟨m', x'⟩, hz'⟩ := Quotient.exists_rep (e'.symm (e (Quotient.mk _ z)))
  rw [← hz']
  have h3 : e' (BalancedProduct.mk _ m' x') = e (BalancedProduct.mk _ z.1 z.2) := by
    change e' (Quotient.mk _ (m', x')) = _
    rw [hz', Homeomorph.apply_symm_apply]
  change balancedProj _ Mπ pX' (BalancedProduct.mk _ m' x') =
    balancedProj _ Mπ pX (BalancedProduct.mk _ z.1 z.2)
  rw [hX'.proj_balancedProj_mk, hX.proj_balancedProj_mk]
  exact congrArg Prod.snd (((hep' m' x').symm.trans (congrArg s.proj h3)).trans (hep z.1 z.2))

/-- The map `e'⁻¹ e : M_π ×_S X → M_π ×_S X'` over `B` of two presentations of `W`. -/
def tubeTransition (hX : HasEquivariantCharts (straighteningHom hHK).range pX)
    (hX' : HasEquivariantCharts (straighteningHom hHK).range pX')
    (e : BalancedProduct (straighteningHom hHK).range Mπ X ≃ₜ W)
    (hep : ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX x))
    (e' : BalancedProduct (straighteningHom hHK).range Mπ X' ≃ₜ W)
    (hep' : ∀ m x, s.proj (e' (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX' x)) :
    {φ : C(BalancedProduct (straighteningHom hHK).range Mπ X,
        BalancedProduct (straighteningHom hHK).range Mπ X') //
      ∀ z, balancedProj _ Mπ pX' (φ z) = balancedProj _ Mπ pX z} :=
  ⟨⟨fun z => e'.symm (e z), e'.symm.continuous.comp e.continuous⟩,
    balancedProj_tubeTransition hHK s hX hX' e hep e' hep'⟩

include hH hK in
/-- **Uniqueness in Theorem V.4.2** (Bredon, *Introduction to Compact Transformation Groups*,
p. 242: "unique to equivalence"). For a compact Lie group `G` and `B` paracompact, two principal
`S`-bundles `X, X' → B` with equivariant homeomorphisms `M_π ×_S X ≅ W ≅ M_π ×_S X'` over `I × B`
are equivalent: there is an `S`-equivariant homeomorphism `X ≅ X'` over `B`. The map
`M_π ×_S X → M_π ×_S X'` is a `T`-equivalence (on each fiber an equivariant homeomorphism of `M_π`
over `I`), and Theorem V.3.3(b) deforms it to an `S`-equivalence. -/
theorem exists_tubeReduction_unique (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [ParacompactSpace B] [T2Space X] [T2Space X']
    (hX : HasEquivariantCharts (straighteningHom hHK).range pX)
    (hX' : HasEquivariantCharts (straighteningHom hHK).range pX')
    (e : BalancedProduct (straighteningHom hHK).range Mπ X ≃ₜ W)
    (he : ∀ (g : G) m x, e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x))
    (hep : ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX x))
    (e' : BalancedProduct (straighteningHom hHK).range Mπ X' ≃ₜ W)
    (he' : ∀ (g : G) m x,
      e' (BalancedProduct.mk _ (g • m) x) = g • e' (BalancedProduct.mk _ m x))
    (hep' : ∀ m x, s.proj (e' (BalancedProduct.mk _ m x)) = (σ (height π₀ m), pX' x)) :
    ∃ f : X ≃ₜ X', (∀ (l : (straighteningHom hHK).range) x, f (l • x) = l • f x) ∧
      ∀ x, pX' (f x) = pX x := by
  have := t2Space_of_spaceOver s
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  have := t2Space_straighteningGroup hHK hH hK
  let φ := tubeTransition hHK s hX hX' e hep e' hep'
  let ψ := tubeTransition hHK s hX' hX e' hep' e hep
  have hφ : IsGroupEquivalence hX hX' ⊤ φ := by
    intro δ
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : C(Mπ, Mπ), (familyOfMap hX hX' φ δ).toMap = Φ := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : C(Mπ, Mπ),
      (familyOfMap hX' hX ψ (FiberProd.swap hX hX' δ)).toMap = Ψ := ⟨_, rfl⟩
    have hΦ : ∀ a, BalancedProduct.mk _ (Φ a) δ.snd =
        e'.symm (e (BalancedProduct.mk _ a δ.fst)) := fun a => by
      rw [← hΦdef]
      exact mk_familyOfMap hX hX' φ δ a
    have hΨ : ∀ a, BalancedProduct.mk _ (Ψ a) δ.fst =
        e.symm (e' (BalancedProduct.mk _ a δ.snd)) := fun a => by
      rw [← hΨdef]
      exact mk_familyOfMap hX' hX ψ _ a
    have hΨΦ : ∀ a, Ψ (Φ a) = a := fun a => hX.eq_of_mk_eq (show
        BalancedProduct.mk (straighteningHom hHK).range (Ψ (Φ a)) δ.fst =
          BalancedProduct.mk _ a δ.fst by
      rw [hΨ, hΦ, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply])
    have hΦΨ : ∀ a, Φ (Ψ a) = a := fun a => hX'.eq_of_mk_eq (show
        BalancedProduct.mk (straighteningHom hHK).range (Φ (Ψ a)) δ.snd =
          BalancedProduct.mk _ a δ.snd by
      rw [hΦ, hΨ, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply])
    have hGΦ : ∀ (g : G) a, Φ (g • a) = g • Φ a := fun g a => by
      refine hX'.eq_of_mk_eq (x := δ.snd) ?_
      rw [hΦ (g • a)]
      apply e'.injective
      rw [Homeomorph.apply_symm_apply, he', hΦ a, Homeomorph.apply_symm_apply, he]
    have hhΦ : ∀ a, height π₀ (Φ a) = height π₀ a := fun a => by
      have h1 := hep' (Φ a) δ.snd
      rw [hΦ a, Homeomorph.apply_symm_apply, hep] at h1
      have h2 := congrArg (fun z : I × B => σ z.1) h1
      simp only [symm_symm] at h2
      exact h2.symm
    let t₀ : Mπ ≃ₜ Mπ :=
      { toFun := Φ
        invFun := Ψ
        left_inv := hΨΦ
        right_inv := hΦΨ
        continuous_toFun := Φ.continuous
        continuous_invFun := Ψ.continuous }
    exact ⟨⟨t₀, mem_equivariantHomeomorphOver.2 ⟨hGΦ, hhΦ⟩⟩, Subgroup.mem_top _,
      fun a => DFunLike.congr_fun hΦdef a⟩
  obtain ⟨eqv, heqv⟩ := exists_homotopyEquiv_range_straighteningHom hHK hG hH hK
  have hT := isEmbedding_actionMap_homeomorphSubgroup (straighteningGroup hHK)
  obtain ⟨Φt, -, -, -, h1⟩ := exists_homotopy_isGroupEquivalence hX hX' hT eqv heqv φ hφ
  obtain ⟨f, hfS, hfp, -⟩ := (isGroupEquivalence_iff_exists_equivariantMap hX hX' hT (Φt 1)).1 h1
  have := hX.continuousSMul
  have hfh := isHomeomorph_of_continuous_translationFunction
    ⟨hX.orbitHomeomorph, hX.orbitHomeomorph_mk⟩ ⟨hX'.orbitHomeomorph, hX'.orbitHomeomorph_mk⟩
    (fun _ _ => hX'.eq_one_of_smul_eq) ⟨f, hfS⟩ hfp hX'.continuous_translationFunction
  exact ⟨IsHomeomorph.homeomorph _ hfh, hfS, hfp⟩

end Tube

/-! ### Theorem V.4.2 for a connected base -/

section Connected

universe u v w u₁ u₂

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {B : Type v} {W : Type w} [TopologicalSpace B] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [T2Space W] {ω : I × B → OrbitType G} (s : SpaceOver ω W)

open scoped TubeTheorem

attribute [local instance] smulCommClass_range_straighteningHom smulCommClass_range_source
  smulCommClass_range_target balancedProductSMulLeft continuousConstSMul_balancedProductSMulLeft

/-- **Theorem V.4.2, existence** (Bredon, *Introduction to Compact Transformation Groups*,
pp. 242–244). Let `G` be a compact Lie group, `H ⊆ K` closed, `π : G/H → G/K` the canonical
projection and `S = [N(H) ∩ N(K)]/H ⊆ Homeo_I^G(M_π)`. Let `W` be a Hausdorff `G`-space over
`I × B`, `B` paracompact, with local cross sections whose isotropy groups are `K` over `0 × B` and
`H` elsewhere. Then there are a principal `S`-bundle `X → B` and an equivariant homeomorphism
`M_π ×_S X ≅ W` over `I × B` (`[m, x]` lies over `(1 - height(m), p_X(x))`), and for
`φ = π ×_S X : G/H ×_S X → G/K ×_S X` an equivariant homeomorphism `M_φ ≅ W` over `I × B` (`m`
lies over `(1 - height(m), b)` for the image `b` of its retraction to `G/K ×_S X`). The bundle `X`
is the `S`-reduction (Theorem V.3.3(a), with the Straightening Lemma V.4.1) of the frame bundle
`Y → B` of `W ≅ M_π ×_T Y`. -/
theorem exists_tubeReduction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [ParacompactSpace B] {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hs : HasCylinderSections H K s) :
    ∃ (X : Type (max u v w)) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : MulAction (straighteningHom hHK).range X) (pX : X → B),
      HasEquivariantCharts (straighteningHom hHK).range pX ∧
      (∃ e : BalancedProduct (straighteningHom hHK).range
          (MappingCylinder (cosetProjection hHK).toContinuousMap) X ≃ₜ W,
        (∀ (g : G) m x,
          e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x)) ∧
        ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) =
          (σ (height (cosetProjection hHK).toContinuousMap m), pX x)) ∧
      ∃ F : MappingCylinder (balancedEquivariantMap X (cosetProjection hHK)
          (cosetProjection_range_smul hHK)).toContinuousMap ≃ₜ W,
        (∀ (g : G) m, F (g • m) = g • F m) ∧
        ∀ m, s.proj (F m) = (σ (height _ m), balancedProj _ _ pX (proj _ m)) := by
  have := t2Space_of_spaceOver s
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace (cosetProjection hHK).toContinuousMap
  have := isTopologicalGroup_straighteningGroup hHK hH hK
  have := t2Space_straighteningGroup hHK hH hK
  have := contractibleSpace_straighteningGroup_quotient hHK hH hK hG
  have hframe := exists_cylinderFrame hHK s hH hK hs
  obtain ⟨hY, e, he⟩ := hframe
  have hred := exists_reduction_of_contractible hY
    (exists_localSection_straighteningGroup_quotient hHK hH hK hG)
  obtain ⟨σ', -, hf⟩ := hred
  let e₁ := (reductionBalancedHomeomorph hY hf).trans e
  have he₁ : ∀ (g : G) m x, e₁ (BalancedProduct.mk _ (g • m) x) =
      g • e₁ (BalancedProduct.mk _ m x) := fun g m x => (he m x).2.1 g
  have hep₁ : ∀ m (x : sectionSubMulAction _ hY σ'), s.proj (e₁ (BalancedProduct.mk _ m x)) =
      (σ (height (cosetProjection hHK).toContinuousMap m),
        FrameBundle.proj (x : FrameBundle (straighteningGroup hHK) (cylinderCharts hHK s))) :=
    fun m x => (he m x).2.2
  refine ⟨sectionSubMulAction _ hY σ', inferInstance, inferInstance, inferInstance, _,
    hf.hasEquivariantCharts, ⟨e₁, he₁, hep₁⟩, ?_⟩
  have hcyl := exists_tubeCylinder hHK hH hK (sectionSubMulAction _ hY σ')
    (fun y : sectionSubMulAction _ hY σ' =>
      frameProj (straighteningGroup hHK) (cylinderCharts hHK s) y)
    hf.hasEquivariantCharts.proj_smul
  obtain ⟨Θ, hΘ⟩ := hcyl
  refine ⟨Θ.toHomeomorph.trans e₁, fun g m => ?_, fun m => ?_⟩
  · have hq := Quotient.exists_rep (Θ.toHomeomorph m)
    obtain ⟨⟨z, x⟩, hzx⟩ := hq
    refine (congrArg e₁ (Θ.map_smul' g m)).trans ?_
    refine (congrArg (fun q => e₁ (g • q)) hzx.symm).trans ?_
    exact (he₁ g z x).trans (congrArg (fun q => g • e₁ q) hzx)
  · have hq := Quotient.exists_rep (Θ.toHomeomorph m)
    obtain ⟨⟨z, x⟩, hzx⟩ := hq
    have h12 := hΘ m z x hzx.symm
    refine (congrArg (fun q => s.proj (e₁ q)) hzx.symm).trans ?_
    exact (hep₁ z x).trans (Prod.ext (congrArg σ h12.1.symm) h12.2.symm)

/-- **The Tube Theorem** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.4.2,
pp. 242–244). Let `G` be a compact Lie group and `W` a Hausdorff `G`-space over `I × B`, `B`
connected and `I × B` hereditarily paracompact, whose orbits over `0 × B` have type `G/K` and whose
other orbits have type `G/H`. Then `K` is closed and there is a closed subgroup `H' ⊆ K` of type
`G/H` such that, for the canonical projection `π : G/H' → G/K` and `S = [N(H') ∩ N(K)]/H'`:

* there are a principal `S`-bundle `X → B` and an equivariant homeomorphism `M_π ×_S X ≅ W` over
  `I × B` (`[m, x]` lies over `(1 - height(m), p_X(x))`);
* for `φ = π ×_S X : G/H' ×_S X → G/K ×_S X`, there is an equivariant homeomorphism `M_φ ≅ W`
  over `I × B` (`m` lies over `(1 - height(m), b)` for the image `b` of its retraction to
  `G/K ×_S X`);
* `X` is unique up to equivalence: for two such bundles `X, X'` there is an `S`-equivariant
  homeomorphism `X ≅ X'` over `B`. -/
theorem exists_tubeTheorem [ConnectedSpace B] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hBp : HereditarilyParacompact (I × B)) {H K : Subgroup G}
    (hK : ∀ u, ω (0, u) = OrbitType.mk K) (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H) :
    ∃ (H' : Subgroup G) (hHK : H' ≤ K), IsClosed (H' : Set G) ∧ IsClosed (K : Set G) ∧
      OrbitType.mk H' = OrbitType.mk H ∧
      (∃ (X : Type (max u v w)) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : MulAction (straighteningHom hHK).range X) (pX : X → B),
        HasEquivariantCharts (straighteningHom hHK).range pX ∧
        (∃ e : BalancedProduct (straighteningHom hHK).range
            (MappingCylinder (cosetProjection hHK).toContinuousMap) X ≃ₜ W,
          (∀ (g : G) m x,
            e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x)) ∧
          ∀ m x, s.proj (e (BalancedProduct.mk _ m x)) =
            (σ (height (cosetProjection hHK).toContinuousMap m), pX x)) ∧
        ∃ F : MappingCylinder (balancedEquivariantMap X (cosetProjection hHK)
            (cosetProjection_range_smul hHK)).toContinuousMap ≃ₜ W,
          (∀ (g : G) m, F (g • m) = g • F m) ∧
          ∀ m, s.proj (F m) = (σ (height _ m), balancedProj _ _ pX (proj _ m))) ∧
      ∀ {X : Type u₁} {X' : Type u₂} [TopologicalSpace X] [T2Space X]
        [MulAction (straighteningHom hHK).range X] [TopologicalSpace X'] [T2Space X']
        [MulAction (straighteningHom hHK).range X'] {pX : X → B} {pX' : X' → B}
        (_ : HasEquivariantCharts (straighteningHom hHK).range pX)
        (_ : HasEquivariantCharts (straighteningHom hHK).range pX')
        (e : BalancedProduct (straighteningHom hHK).range
          (MappingCylinder (cosetProjection hHK).toContinuousMap) X ≃ₜ W)
        (e' : BalancedProduct (straighteningHom hHK).range
          (MappingCylinder (cosetProjection hHK).toContinuousMap) X' ≃ₜ W),
        (∀ (g : G) m x,
          e (BalancedProduct.mk _ (g • m) x) = g • e (BalancedProduct.mk _ m x)) →
        (∀ m x, s.proj (e (BalancedProduct.mk _ m x)) =
          (σ (height (cosetProjection hHK).toContinuousMap m), pX x)) →
        (∀ (g : G) m x,
          e' (BalancedProduct.mk _ (g • m) x) = g • e' (BalancedProduct.mk _ m x)) →
        (∀ m x, s.proj (e' (BalancedProduct.mk _ m x)) =
          (σ (height (cosetProjection hHK).toContinuousMap m), pX' x)) →
        ∃ f : X ≃ₜ X', (∀ (l : (straighteningHom hHK).range) x, f (l • x) = l • f x) ∧
          ∀ x, pX' (f x) = pX x := by
  have := t2Space_of_spaceOver s
  have : ParacompactSpace (I × B) := hBp.paracompactSpace
  have : ParacompactSpace B := IsClosedEmbedding.paracompactSpace
    ⟨isEmbedding_prodMkRight (0 : I), (isClosedMap_prodMk_left (0 : I)).isClosed_range⟩
  have hc := exists_hasCylinderSections (H := H) (K := K) s hG hBp hK hH
  obtain ⟨hKc, H', hHK, hH'c, hHH', hs⟩ := hc
  exact ⟨H', hHK, hH'c, hKc, hHH', exists_tubeReduction s hG hHK hH'c hKc hs,
    fun hX hX' e e' he hep he' hep' =>
      exists_tubeReduction_unique hHK s hH'c hKc hG hX hX' e he hep e' he' hep'⟩

end Connected

end TopComb
