module

public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedShear
public import TopComb.EquivariantHomotopy.AdmissibleStable.Restriction
public import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationEmbedding

/-!
# Stable maps out of an induced space, for closed subgroups of compact groups

Let `H` be a closed subgroup of a compact Hausdorff topological group `G`, for example of a compact
Lie group, `X` a pointed `H`-space with continuous action and `Y` a pointed `G`-space. Restriction
to `H` followed by the map induced by `i : X → G₊ ∧_H X`, `i(x) = [e, x]`, is an isomorphism

`ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)`

for the stable groups over the continuous representations
(`TopComb.StableClassesOver.inducedEquivOfIsClosed`; T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, II.(6.9), p. 146). It is natural in `X` and in `Y`
(`TopComb.StableClassesOver.inducedHom_mapHom`). There is an isomorphism
`ω_nᴳ(G₊ ∧_H X; Y) ≅ ω_nᴴ(X; Y)` for each `n ∈ ℤ`
(`TopComb.GradedStableClassesOver.inducedEquivOfIsClosed`).

The proof combines the bijections `[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G ≅ [S^V ∧ X, S^V ∧ Y]⁰_H` for the
representations `V` of `G` (`TopComb.InducedSpace.bijective_inducedRep`) with the fact that each
continuous representation of `H` is a direct summand of the restriction of a continuous
representation of `G` (`TopComb.AdmissibleReps.isCofinalAlong_continuous`). The statements are
given for classes `𝒜` and `ℬ` of representations of `G` and `H` with this property
(`TopComb.AdmissibleReps.IsCofinalAlong`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v v'

namespace TopComb

/-! ### Cofinality of the restricted representations -/

/-- **Cofinality along a homomorphism** `φ : H → G`: each representation of `H` of the class `ℬ` is
a direct summand of a representation `φ^*W` with `W ∈ 𝒜`. -/
def AdmissibleReps.IsCofinalAlong {G : Type v} [Group G] {H : Type v'} [Group H] (φ : H →* G)
    (𝒜 : AdmissibleReps G) (ℬ : AdmissibleReps H) : Prop :=
  ∀ V ∈ ℬ, ∃ W ∈ 𝒜, ∃ U : ComplexRep H, Nonempty ((U.prod V).Iso (W.res φ))

/-- **The restrictions of the continuous representations of a compact group are cofinal** in the
continuous representations of a closed subgroup. -/
theorem AdmissibleReps.isCofinalAlong_continuous {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    IsCofinalAlong H.subtype (AdmissibleReps.continuous G) (AdmissibleReps.continuous H) := by
  intro V hV
  have hc : ContinuousSMul H V := AdmissibleReps.mem_continuous_iff.1 hV
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  obtain ⟨n, π, J, hπ, -, hJ, hJG⟩ := exists_equivariant_embedding_unitary (𝕜 := ℂ) H hH
    (Representation.ofDistribMulAction ℂ H V) fun ℓ v ↦
      (LinearMap.continuous_of_finiteDimensional ℓ).comp (continuous_id.smul continuous_const)
  let act : DistribMulAction G (EuclideanSpace ℂ (Fin n)) :=
    { smul := fun g v ↦ π g v
      one_smul := fun v ↦ congrArg (fun T ↦ T v) (map_one π)
      mul_smul := fun g g' v ↦ congrArg (fun T ↦ T v) (map_mul π g g')
      smul_zero := fun g ↦ map_zero (π g)
      smul_add := fun g ↦ map_add (π g) }
  have hcomm : SMulCommClass G ℂ (EuclideanSpace ℂ (Fin n)) :=
    ⟨fun g c v ↦ map_smul (π g) c v⟩
  let W : ComplexRep G := ⟨EuclideanSpace ℂ (Fin n)⟩
  have hW : W ∈ AdmissibleReps.continuous G := AdmissibleReps.mem_continuous_iff.2
    ⟨(hπ.comp continuous_fst).clm_apply continuous_snd⟩
  have hW' : ContinuousSMul H (W.res H.subtype) := AdmissibleReps.mem_continuous_iff.1
    (AdmissibleReps.mem_comap.1 (AdmissibleReps.continuous_le_comap H.subtype
      continuous_subtype_val hW))
  obtain ⟨U, e, he, -⟩ := ComplexRep.exists_isIsomorphic_prod_of_continuous (U := V)
    (V := W.res H.subtype) J hJ hJG
  exact ⟨W, hW, U, ⟨(ComplexRep.Iso.swap U V).trans ⟨e, he⟩⟩⟩

namespace StableClassesOver

section Induced

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X : Type*} [TopologicalSpace X] [MulAction H X] {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap H.subtype)

variable (x₀) in
/-- The map `X → G₊ ∧_H X`, `x ↦ [e, x]`, with values in the restricted space. -/
def unitInflated : PointedEquivariantMap H X (Inflated H.subtype (PointedInduced (H := H) x₀)) x₀
    (Inflated.of H.subtype PointedInduced.base) :=
  (toInflated H.subtype PointedInduced.base fun _ _ ↦ rfl).comp (InducedSpace.unit x₀)

/-- **The homomorphism `ω₀ᴳ(G₊ ∧_H X; Y) → ω₀ᴴ(X; Y)`**: restriction to `H` followed by the map
induced by `i : X → G₊ ∧_H X`, `i(x) = [e, x]`. -/
def inducedHom : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ →+
    StableClassesOver ℬ hx₀ (resFix H hy₀) :=
  AddMonoidHom.comp (N := StableClassesOver ℬ (resFix H PointedInduced.smul_base) (resFix H hy₀))
    (mapHom (InducedSpace.unit x₀) (.id H y₀)) (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h)

theorem inducedHom_apply
    (z : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedHom h z : StableClassesOver ℬ hx₀ (resFix H hy₀)) =
      mapHom (InducedSpace.unit x₀) (.id H y₀) (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h
        z : StableClassesOver ℬ (resFix H PointedInduced.smul_base) (resFix H hy₀)) := rfl

theorem inducedHom_eq_changeHom
    (z : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedHom h z : StableClassesOver ℬ hx₀ (resFix H hy₀)) =
      changeHom H.subtype h (unitInflated x₀) (ofInflated H.subtype y₀ fun _ _ ↦ rfl) z :=
  mapHom_changeHom h _ _ _ _ z

/-- **The homomorphism on representatives** `S^V ∧ (G₊ ∧_H X) → S^V ∧ Y`. -/
theorem inducedHom_stableClassOver {V : ComplexRep G} (hV : V ∈ 𝒜)
    (c : RepClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V) :
    (inducedHom h (stableClassOver hV c) : StableClassesOver ℬ hx₀ (resFix H hy₀)) =
      stableClassOver (V := V.res H.subtype) (AdmissibleReps.mem_comap.1 (h hV))
        (InducedSpace.inducedRep (hx₀ := hx₀) V c) := by
  rw [inducedHom_eq_changeHom]
  induction c using Quotient.inductionOn with
  | h f =>
    refine changeHom_eq_of_forall h _ _ hV (W := V.res H.subtype)
      (AdmissibleReps.mem_comap.1 (h hV)) (.refl ℂ V) (fun _ _ ↦ rfl) f _ fun v x ↦ ?_
    have key : ∀ w : RepSuspension G V hy₀,
        (repSmashMap (resFix H hy₀) (resFix H hy₀) V (.id H y₀)).1 ((toRes H hy₀ V).1 w) =
          (suspTarget (hy₀ := hy₀) (hy₀' := resFix H hy₀) (B := V.res H.subtype)
            ((LinearEquiv.refl ℂ V).restrictScalars ℝ) (fun _ _ ↦ rfl)
              (ofInflated H.subtype y₀ fun _ _ ↦ rfl)).1 (Inflated.of H.subtype w) := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y => rfl
    exact key _

/-- The homomorphism on representatives is compatible with the stabilization maps. -/
theorem inducedRep_stab {U V W : ComplexRep G} (e : (U.prod V).Iso W)
    (c : RepClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V) :
    (InducedSpace.inducedRep W (stab e.toEquiv e.map_smul c) :
      RepClasses hx₀ (resFix H hy₀) (W.res H.subtype)) =
        stab (e.resSum H.subtype).toEquiv (e.resSum H.subtype).map_smul
          (InducedSpace.inducedRep (hx₀ := hx₀) V c) :=
  (congrArg (repClassesMap _ _ _) (resRep_stab H _ c)).trans
    (stabClasses_repClassesMap _ _ _ _ _).symm

variable [CompactSpace G] [ContinuousConstSMul H X] [ContinuousSMul G Y]

/-- **Bijectivity**: the homomorphism `ω₀ᴳ(G₊ ∧_H X; Y) → ω₀ᴴ(X; Y)` is bijective for a class `𝒜`
of continuous representations of `G` whose restrictions are cofinal in the class `ℬ`. -/
theorem bijective_inducedHom (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) :
    Function.Bijective (inducedHom h : StableClassesOver 𝒜
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ → StableClassesOver ℬ hx₀
        (resFix H hy₀)) := by
  have hb : ∀ V ∈ 𝒜, Function.Bijective (InducedSpace.inducedRep (H := H) (x₀ := x₀) (hx₀ := hx₀)
      (hy₀ := hy₀) V) := fun V hV ↦
    have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 (h𝒜 hV)
    InducedSpace.bijective_inducedRep V
  constructor
  · intro z w hzw
    obtain ⟨V, hV, c, d, rfl, rfl⟩ : ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c d : RepClasses
        (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V),
          stableClassOver hV c = z ∧ stableClassOver hV d = w := by
      obtain ⟨V, hV, c, d, h1, h2⟩ := exists_stableClassOver_eq₂ z w
      exact ⟨_, _, c, d, h1, h2⟩
    rw [inducedHom_stableClassOver, inducedHom_stableClassOver] at hzw
    obtain ⟨U, U', L, hL, e, e', h1⟩ := stableClassOver_eq_iff.1 hzw
    obtain ⟨W, hW, T, ⟨k⟩⟩ := hcof L hL
    let hN := AdmissibleReps.prod_mem hW hV
    let ι : (W.prod V).Iso (W.prod V) := .refl _
    -- Over `W ⊕ V` the classes agree after restriction to `H`.
    have key : ∀ {U₁ : ComplexRep H} (e₁ : (U₁.prod (V.res H.subtype)).Iso L)
        (a : RepClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V),
        InducedSpace.inducedRep (hx₀ := hx₀) (W.prod V) (stab ι.toEquiv ι.map_smul a) =
          stab (((ComplexRep.Iso.swap _ _).toEquiv)) ((ComplexRep.Iso.swap (V.res H.subtype)
            (W.res H.subtype)).map_smul) (stab k.toEquiv k.map_smul (stab e₁.toEquiv e₁.map_smul
              (InducedSpace.inducedRep (hx₀ := hx₀) V a))) := by
      intro U₁ e₁ a
      let V' := V.res H.subtype
      let W' := W.res H.subtype
      let e₃ : ((V'.prod (T.prod U₁)).prod V').Iso (W'.prod V') :=
        ⟨compIso (ComplexRep.Iso.swap V' W').toEquiv (compIso k.toEquiv e₁.toEquiv),
          compIso_smul (ComplexRep.Iso.swap V' W').map_smul (compIso_smul k.map_smul e₁.map_smul)⟩
      let k₀ : W'.Iso (V'.prod (T.prod U₁)) :=
        ((k.symm.trans ((ComplexRep.Iso.refl T).prod e₁.symm)).trans
          (ComplexRep.Iso.assoc T U₁ V').symm).trans (ComplexRep.Iso.swap _ _)
      refine (inducedRep_stab ι a).trans ((stab_eq_of_iso k₀ (.refl (W'.prod V')) e₃ _).trans ?_)
      refine Eq.trans (stab_stab _ _ _).symm (congrArg (stab _ _) (stab_stab _ _ _).symm)
    have h2 := (hb _ hN).1 ((key e c).trans ((congrArg (fun x ↦ stab _ _ (stab k.toEquiv k.map_smul
      x)) h1).trans (key e' d).symm))
    rw [← stableClassOver_stab hN ι c, ← stableClassOver_stab hN ι d, h2]
  · intro z
    induction z using stableClassOver_induction with | _ V hV c
    obtain ⟨W, hW, U, ⟨e⟩⟩ := hcof V hV
    obtain ⟨d, hd⟩ := (hb W hW).2 (stab e.toEquiv e.map_smul c)
    refine ⟨stableClassOver hW d, (inducedHom_stableClassOver h hW d).trans ?_⟩
    rw [hd]
    exact stableClassOver_stab _ e c

/-- **T. tom Dieck, *Transformation Groups*, II.(6.9)**, for classes of representations: the
isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)`. -/
def inducedEquiv (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) :
    StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ ≃+
      StableClassesOver ℬ hx₀ (resFix H hy₀) :=
  AddEquiv.ofBijective (inducedHom h) (bijective_inducedHom h h𝒜 hcof)

theorem inducedEquiv_apply (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ)
    (z : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedEquiv h h𝒜 hcof z : StableClassesOver ℬ hx₀ (resFix H hy₀)) = inducedHom h z := rfl

/-- **T. tom Dieck, *Transformation Groups*, II.(6.9)**: for a closed subgroup `H` of a compact
Hausdorff group `G`, for example of a compact Lie group, a pointed `H`-space `X` and a pointed
`G`-space `Y` restriction to `H` followed by the map induced by `i(x) = [e, x]` is an isomorphism
`ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)`. The stable groups are formed over the continuous
representations. -/
def inducedEquivOfIsClosed [T2Space G] (hH : IsClosed (H : Set G)) :
    StableClassesOver (AdmissibleReps.continuous G)
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ ≃+
        StableClassesOver (AdmissibleReps.continuous H) hx₀ (resFix H hy₀) :=
  inducedEquiv (AdmissibleReps.continuous_le_comap H.subtype continuous_subtype_val) le_rfl
    (AdmissibleReps.isCofinalAlong_continuous hH)

theorem inducedEquivOfIsClosed_apply [T2Space G] (hH : IsClosed (H : Set G))
    (z : StableClassesOver (AdmissibleReps.continuous G)
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedEquivOfIsClosed hH z : StableClassesOver _ hx₀ (resFix H hy₀)) =
      mapHom (InducedSpace.unit x₀) (.id H y₀) (resHomSubgroup H z) := rfl

/-! ### Naturality -/

variable {X' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
  {hx₀' : ∀ h : H, h • x₀' = x₀'} {Y' : Type*} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- The `G`-map `G₊ ∧_H α`, `[g, x] ↦ [g, α(x)]`, of an `H`-map `α`, for a compact group `G`. -/
def _root_.TopComb.InducedSpace.inducedMap (α : PointedEquivariantMap H X' X x₀' x₀) :
    PointedEquivariantMap G (PointedInduced (H := H) x₀') (PointedInduced (H := H) x₀)
      PointedInduced.base PointedInduced.base :=
  PointedInduced.extend PointedInduced.smul_base ((InducedSpace.unit x₀).comp α)

omit [ContinuousSMul G Y] in
theorem _root_.TopComb.InducedSpace.inducedMap_mk (α : PointedEquivariantMap H X' X x₀' x₀)
    (g : G) (x : X') : (InducedSpace.inducedMap α).1
      (PointedInduced.mk g x : PointedInduced (H := H) x₀') = PointedInduced.mk g (α.1 x) :=
  (PointedInduced.extend_apply PointedInduced.smul_base ((InducedSpace.unit x₀).comp α) g x).trans
    ((PointedInduced.smul_mk g 1 (α.1 x)).trans (by rw [mul_one]))

omit [ContinuousSMul G Y] in
/-- **The homomorphism `ω₀ᴳ(G₊ ∧_H X; Y) → ω₀ᴴ(X; Y)` is natural in both variables**: for a pointed
`H`-map `α : X' → X` and a pointed `G`-map `β : Y → Y'` it commutes with the homomorphisms of
`G₊ ∧_H α` and `β` and of `α` and `β`. -/
theorem inducedHom_mapHom (α : PointedEquivariantMap H X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedHom h (mapHom (InducedSpace.inducedMap α) β z :
      StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀')) hy₀') :
        StableClassesOver ℬ hx₀' (resFix H hy₀')) =
      mapHom α (β.res H) (inducedHom h z : StableClassesOver ℬ hx₀ (resFix H hy₀)) := by
  rw [inducedHom_apply, inducedHom_apply]
  refine (congrArg (mapHom _ _) (resHom_mapHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h
    (hx₀' := resFix H PointedInduced.smul_base) (hy₀' := resFix H hy₀)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (InducedSpace.inducedMap α) β z)).trans ?_
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  have h1 : ((InducedSpace.inducedMap α).res H).comp (InducedSpace.unit x₀') =
      (InducedSpace.unit x₀).comp α :=
    Subtype.ext (EquivariantMap.ext fun x ↦ InducedSpace.inducedMap_mk α 1 x)
  exact congrArg (fun γ ↦ mapHom γ (β.res H) (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h z :
    StableClassesOver ℬ (resFix H PointedInduced.smul_base) (resFix H hy₀))) h1

end Induced

end StableClassesOver

end TopComb
