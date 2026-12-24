module

public import TopComb.EquivariantHomotopy.WirthmullerLie.StableProjection

/-!
# The Wirthmüller isomorphism for closed subgroups of compact groups

Let `H` be a closed subgroup of a compact group `G` with a local section `s : L → G` of `G → G/H` on
an `H`-representation `L` (`TopComb.LocalSection`); for a compact Lie group `L` is the tangent
representation of `G/H`. Let `X` be a pointed `G`-space and `Y` a pointed `H`-space. We assume that
there is a representation of `G` with a tubular neighbourhood of an orbit `G/H`
(`TopComb.LocalSection.HasTube`).

* `TopComb.StableClassesOver.wirthmullerLie` is **the Wirthmüller isomorphism**
  `ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
  (6.13) and Proposition (6.14), pp. 148–149).
* `TopComb.StableClassesOver.wirthmullerLie_stableClassOver`: for each representation `V` with a
  tube `T`, and for each representative `f : S^U ∧ X → S^U ∧ (S^L ∧ Y)`, `U` a representation of
  `G`, the isomorphism is given by the map
  `S^V ∧ S^U ∧ X → S^V ∧ (G₊ ∧_H (S^U ∧ Y)) ≅ S^V ∧ S^U ∧ (G₊ ∧_H Y)` of the book. In particular
  the class of this map depends only on the stable class of `f`, and not on the choices of the
  representation `V`, of the orbit and of the tubular neighbourhood
  (`TopComb.StableClassesOver.tubeClass_eq`).
* `TopComb.StableClassesOver.projectHom_wirthmullerLie`: the composite of the isomorphism with the
  projection homomorphism `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)` is the homomorphism induced by the
  reflection `-1` of `S^L`.
* `TopComb.StableClassesOver.wirthmullerLie_mapHom`: the isomorphism is natural in `X` and `Y`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v

namespace TopComb

/-- The condition that the class `𝒜` contains a representation with a tubular neighbourhood of an
orbit `G/H` with respect to the local section `s : L → G`. -/
inductive LocalSection.HasTube {G : Type v} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L]
    (s : LocalSection H L) (𝒜 : AdmissibleReps G) : Prop
  | intro (V : ComplexRep G) (hV : V ∈ 𝒜) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] [DistribMulAction H W] (T : OrbitTube s V W) : HasTube s 𝒜

theorem ComplexRep.smulCommClass_real {G : Type v} [Group G] (V : ComplexRep G) :
    SMulCommClass G ℝ V :=
  ⟨fun g r v ↦ smul_comm g (r : ℂ) v⟩

/-- The action of `H` on the slice is linear. -/
theorem OrbitTube.smulCommClass {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L]
    {s : LocalSection H L} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction H W] (T : OrbitTube s V W) : SMulCommClass H ℝ W := by
  refine ⟨fun h r w ↦ congrArg Prod.snd (T.sum.injective (?_ :
    T.sum (0, h • r • w) = T.sum (0, r • h • w)))⟩
  have h1 : ∀ w, T.sum (0, h • w) = (h : G) • T.sum (0, w) := fun w ↦ by
    rw [← T.sum_smul]
    exact congrArg T.sum (Prod.ext (smul_zero h).symm rfl)
  have h2 : ∀ w, T.sum (0, r • w) = r • T.sum (0, w) := fun w ↦ by
    rw [← map_smul]
    exact congrArg T.sum (Prod.ext (smul_zero r).symm rfl)
  rw [h1, h2, h2, h1, smul_comm]

namespace StableClassesOver

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [SMulCommClass H ℝ L]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} (s : LocalSection H L)
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap H.subtype)
  (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G) (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ)
  (hs : s.HasTube 𝒜)

include h𝒜 hcof hs in
theorem bijective_projectHom_of_hasTube : Function.Bijective (projectHom s h :
    StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) →
      StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) := by
  obtain ⟨V, hV, W, T⟩ := hs
  have := V.smulCommClass_real
  have := T.smulCommClass
  exact bijective_projectHom s h T h𝒜 hV hcof

/-- The automorphism of `ω₀(X; S^L ∧ Y)` given by the reflection `-1` of `S^L`. -/
def negEquiv (L : Type*) [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {X' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
    {hx₀' : ∀ h : H, h • x₀' = x₀'} :
    StableClassesOver ℬ hx₀' (suspBase L hy₀) ≃+ StableClassesOver ℬ hx₀' (suspBase L hy₀) :=
  homeoEquiv (.id H x₀') (negSmash hy₀ L) (.id H x₀') (negSmash hy₀ L) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (negSmash_negSmash hy₀) (negSmash_negSmash hy₀)

/-- **The Wirthmüller isomorphism** `ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` (T. tom Dieck,
*Transformation Groups*, (6.13) and Proposition (6.14)) for classes of representations. -/
def wirthmullerLie : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀) ≃+
    StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  (negEquiv L).trans (AddEquiv.ofBijective (projectHom s h)
    (bijective_projectHom_of_hasTube s h h𝒜 hcof hs)).symm

/-- The composite of the Wirthmüller isomorphism with the projection homomorphism is the
homomorphism induced by the reflection `-1` of `S^L`. -/
theorem projectHom_wirthmullerLie (z : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) :
    (projectHom s h (wirthmullerLie s h h𝒜 hcof hs z :
      StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
        StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) =
          mapHom (.id H x₀) (negSmash hy₀ L) z :=
  AddEquiv.apply_symm_apply (AddEquiv.ofBijective (projectHom s h)
    (bijective_projectHom_of_hasTube s h h𝒜 hcof hs)) _

/-- **The Wirthmüller isomorphism on representatives** is given by the construction (6.13) of
T. tom Dieck, *Transformation Groups*, for each representation `V` with a tube. -/
theorem wirthmullerLie_stableClassOver {V : ComplexRep G} (hV : V ∈ 𝒜) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (T : OrbitTube s V W) {U : ComplexRep G} (hU : U ∈ 𝒜)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    (wirthmullerLie s h h𝒜 hcof hs (stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (h hU)) (.mk f) : StableClassesOver ℬ (resFix H hx₀)
        (suspBase L hy₀)) : StableClassesOver 𝒜 hx₀ PointedInduced.smul_base) =
      tubeClass s T h𝒜 hV hU f := by
  have := V.smulCommClass_real
  refine (bijective_projectHom_of_hasTube (hy₀ := hy₀) s h h𝒜 hcof hs).1 ?_
  exact (projectHom_wirthmullerLie s h h𝒜 hcof hs _).trans
    (projectHom_tubeClass s h T h𝒜 hV hU f).symm

include h hcof in
/-- **Independence of the choices** (T. tom Dieck, *Transformation Groups*, p. 148): the element of
`ω₀ᴳ(X; G₊ ∧_H Y)` does not depend on the representation `V`, on the orbit `G/H` in `V` and on the
tubular neighbourhood, and it depends only on the stable class of the `H`-map `f`. -/
theorem tubeClass_eq {V V' : ComplexRep G} (hV : V ∈ 𝒜) (hV' : V' ∈ 𝒜) {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [DistribMulAction H W'] [SMulCommClass H ℝ W'] (T : OrbitTube s V W) (T' : OrbitTube s V' W')
    {U U' : ComplexRep G} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base)
    (f' : PointedEquivariantMap H (RepSuspension H U' (resFix H hx₀))
      (RepSuspension H U' (suspBase L hy₀)) Smash.base Smash.base)
    (hf : (stableClassOver (V := U.res H.subtype) (AdmissibleReps.mem_comap.1 (h hU)) (.mk f) :
      StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) =
        stableClassOver (V := U'.res H.subtype) (AdmissibleReps.mem_comap.1 (h hU')) (.mk f')) :
    (tubeClass s T h𝒜 hV hU f : StableClassesOver 𝒜 hx₀ PointedInduced.smul_base) =
      tubeClass s T' h𝒜 hV' hU' f' := by
  have := V.smulCommClass_real
  have := V'.smulCommClass_real
  refine (bijective_projectHom (hy₀ := hy₀) s h T h𝒜 hV hcof).1 ?_
  exact (projectHom_tubeClass s h T h𝒜 hV hU f).trans ((congrArg _ hf).trans
    (projectHom_tubeClass s h T' h𝒜 hV' hU' f').symm)

/-! ### Naturality -/

section Naturality

variable {X' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} {Y' : Type*} [TopologicalSpace Y'] [MulAction H Y']
  [ContinuousSMul H Y'] {y₀' : Y'} {hy₀' : ∀ h : H, h • y₀' = y₀'}

/-- The projection `G₊ ∧_H Y → S^L ∧ Y` is natural in `Y`. -/
theorem _root_.TopComb.LocalSection.project_inducedMap
    (β : PointedEquivariantMap H Y Y' y₀ y₀') (z : PointedInduced (H := H) y₀) :
    (s.project hy₀').1 ((InducedSpace.inducedMap β).1 z) =
      (repSmashMap hy₀ hy₀' L β).1 ((s.project hy₀).1 z) := by
  obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
  rw [InducedSpace.inducedMap_mk]
  rcases s.section_cases (Y := Y) (B := Y) g with ⟨l, k, hl, rfl⟩ | ⟨h1, -⟩
  · rw [s.project_mk hy₀' hl.le, s.project_mk hy₀ hl.le, ← β.1.map_smul]
    rfl
  · rw [s.project_of_forall_ne hy₀' h1, s.project_of_forall_ne hy₀ h1]
    exact (repSmashMap hy₀ hy₀' L β).2.symm

omit [ContinuousSMul G X] in
theorem projectHom_mapHom (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀')
    (z : StableClassesOver 𝒜 hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
    (projectHom s h (mapHom α (InducedSpace.inducedMap β) z :
      StableClassesOver 𝒜 hx₀' (PointedInduced.smul_base (H := H) (x₀ := y₀'))) :
        StableClassesOver ℬ (resFix H hx₀') (suspBase L hy₀')) =
      mapHom (α.res H) (repSmashMap hy₀ hy₀' L β) (projectHom s h z :
        StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) := by
  refine (congrArg (mapHom _ _) (resHom_mapHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h
    (hx₀' := resFix H hx₀) (hy₀' := resFix H PointedInduced.smul_base)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α (InducedSpace.inducedMap β) z)).trans ?_
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  have h1 : (s.project hy₀').comp ((InducedSpace.inducedMap β).res H) =
      (repSmashMap hy₀ hy₀' L β).comp (s.project hy₀) :=
    Subtype.ext (EquivariantMap.ext fun z ↦ LocalSection.project_inducedMap s β z)
  exact congrArg (fun γ ↦ mapHom (α.res H) γ (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h z :
    StableClassesOver ℬ (resFix H hx₀) (resFix H PointedInduced.smul_base))) h1

/-- **Naturality of the Wirthmüller isomorphism** in `X` and `Y`: for a pointed `G`-map
`α : X' → X` and a pointed `H`-map `β : Y → Y'` it commutes with the homomorphisms of `α` and
`id ∧ β : S^L ∧ Y → S^L ∧ Y'` and of `α` and `G₊ ∧_H β`. -/
theorem wirthmullerLie_mapHom [ContinuousSMul G X'] (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀')
    (z : StableClassesOver ℬ (resFix H hx₀) (suspBase L hy₀)) :
    (wirthmullerLie s h h𝒜 hcof hs (mapHom (α.res H) (repSmashMap hy₀ hy₀' L β) z :
      StableClassesOver ℬ (resFix H hx₀') (suspBase L hy₀')) :
        StableClassesOver 𝒜 hx₀' PointedInduced.smul_base) =
      mapHom α (InducedSpace.inducedMap β) (wirthmullerLie s h h𝒜 hcof hs z :
        StableClassesOver 𝒜 hx₀ PointedInduced.smul_base) := by
  refine (bijective_projectHom_of_hasTube (hy₀ := hy₀') s h h𝒜 hcof hs).1 ?_
  refine (projectHom_wirthmullerLie s h h𝒜 hcof hs _).trans ?_
  refine Eq.trans ?_ (projectHom_mapHom (hy₀ := hy₀) s h α β _).symm
  refine Eq.trans ?_ (congrArg _ (projectHom_wirthmullerLie s h h𝒜 hcof hs z).symm)
  refine (mapHom_mapHom _ _ _ _ _).trans (Eq.trans ?_ (mapHom_mapHom _ _ _ _ _).symm)
  have h1 : (negSmash hy₀' L).comp (repSmashMap hy₀ hy₀' L β) =
      (repSmashMap hy₀ hy₀' L β).comp (negSmash hy₀ L) := Smash.map_ext fun l y ↦
    (negSmash_mk hy₀' l (β.1 y)).trans (congrArg (repSmashMap hy₀ hy₀' L β).1
      (negSmash_mk hy₀ l y)).symm
  exact congrArg (fun γ ↦ mapHom (α.res H) γ z) h1

end Naturality

end StableClassesOver

end TopComb
