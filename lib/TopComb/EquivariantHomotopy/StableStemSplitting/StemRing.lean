module

public import TopComb.EquivariantHomotopy.StableStemSplitting.StemSplitting
public import TopComb.EquivariantHomotopy.StableStem.TransferIndex

/-!
# The splitting of the ring `ω₀ᴳ`

The ring `ω₀ᴳ = TopComb.StableStem G` is defined with the one-point compactification of `ℝ⁰` as
the space `S⁰`, and the splitting theorem for `ω_nᴳ(X)` is stated with the space `S⁰ = pt⁺`. This
file compares the two (`TopComb.zeroStemEquiv`), and defines the splitting map

`ζ_H : ω₀ᵂ(S⁰; E⁺) → ω₀ᴳ`, `W = NH/H`,

with values in the ring (`TopComb.stemSplitting`). The main result is
`TopComb.stemSplitting_freeUnit`: `ζ_H(1_H)` is the index `I(G/H)` of the orbit `G/H`, see T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, (8.5), p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u w

attribute [local instance] continuousConstSMul_of_discreteSpace

/-! ### The two models of `S⁰` -/

section Models

variable (G : Type*) [Group G]

/-- The pointed `G`-homeomorphism `pt⁺ → S⁰ = {0, ∞}`. -/
def zeroSphereToSphere : PointedEquivariantMap G ZeroSphere.{u} (SphereZero G) (Sum.inr ()) ∞ :=
  ⟨⟨⟨Sum.elim (fun _ ↦ zeroPoint G) fun _ ↦ ∞, continuous_of_discreteTopology⟩, fun g t ↦ by
    rcases t with t | t <;> rfl⟩, rfl⟩

/-- The pointed `G`-homeomorphism `S⁰ = {0, ∞} → pt⁺`. -/
def sphereToZeroSphere : PointedEquivariantMap G (SphereZero G) ZeroSphere.{u} ∞ (Sum.inr ()) :=
  ⟨⟨⟨fun x ↦ x.elim (Sum.inr ()) fun _ ↦ Sum.inl PUnit.unit, continuous_of_discreteTopology⟩,
    fun g x ↦ by cases x <;> rfl⟩, rfl⟩

/-- The composite `S⁰ → pt⁺ → S⁰` is the identity. -/
theorem zeroSphereToSphere_comp :
    (zeroSphereToSphere.{u} G).comp (sphereToZeroSphere G) = .id G ∞ :=
  Subtype.ext (EquivariantMap.ext fun x ↦ by
    rcases sphereZero_cases x with rfl | rfl <;> rfl)

/-- The composite `pt⁺ → S⁰ → pt⁺` is the identity. -/
theorem sphereToZeroSphere_comp :
    (sphereToZeroSphere G).comp (zeroSphereToSphere.{u} G) = .id G (Sum.inr ()) :=
  Subtype.ext (EquivariantMap.ext fun x ↦ by rcases x with x | x <;> rfl)

/-- **The comparison** `ω₀ᴳ(pt⁺; pt⁺) ≅ ω₀ᴳ` of the two descriptions of the group of stable
self-maps of `S⁰`. -/
def zeroStemEquiv : StableClasses (ZeroSphere.fix.{u} G) (ZeroSphere.fix.{u} G) ≃+ StableStem G :=
  StableClasses.mapAddEquiv (sphereToZeroSphere G) (zeroSphereToSphere G) (zeroSphereToSphere G)
    (sphereToZeroSphere G) (by rw [sphereToZeroSphere_comp]; exact .refl _)
      (by rw [zeroSphereToSphere_comp]; exact .refl _)
        (by rw [sphereToZeroSphere_comp]; exact .refl _)
          (by rw [zeroSphereToSphere_comp]; exact .refl _)

/-- The value of `TopComb.zeroStemEquiv`. -/
theorem zeroStemEquiv_apply (z : StableClasses (ZeroSphere.fix.{u} G) (ZeroSphere.fix.{u} G)) :
    zeroStemEquiv G z = StableClasses.map (sphereToZeroSphere G) (zeroSphereToSphere G) z := rfl

/-- The class of the identity is the unit of the ring `ω₀ᴳ`. -/
theorem classOfMap_id_sphereZero :
    StableClasses.classOfMap (smul_infty_sphereZero G) (smul_infty_sphereZero G) (.id G ∞) = 1 := by
  refine congrArg (fun F ↦ stableClass (V := TrivialLine G)
    (PointedEquivariantHomotopyClasses.mk F)) ?_
  exact Smash.map_ext fun _ _ ↦ rfl

/-- The comparison sends the class of the identity to the unit. -/
theorem zeroStemEquiv_id : zeroStemEquiv G (StableClasses.classOfMap (ZeroSphere.fix.{u} G)
    (ZeroSphere.fix.{u} G) (.id G _)) = 1 := by
  rw [zeroStemEquiv_apply, StableClasses.map_classOfMap, ← classOfMap_id_sphereZero]
  exact congrArg (StableClasses.classOfMap _ _) (zeroSphereToSphere_comp G)

end Models

/-! ### The image of the class of an orbit -/

section Index

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The class of the identity of `S⁰` in the two models, for the action of a subgroup. -/
theorem map_classOfMap_id_res :
    (StableClasses.map ((sphereToZeroSphere.{0} G).res H) ((zeroSphereToSphere.{0} G).res H)
      (StableClasses.classOfMap (resFix H (ZeroSphere.fix.{0} G))
        (resFix H (ZeroSphere.fix.{0} G)) (.id H _)) :
          StableClasses (resFix H (smul_infty_sphereZero G)) (resFix H (smul_infty_sphereZero G))) =
      StableClasses.res H (StableClasses.classOfMap (smul_infty_sphereZero G)
        (smul_infty_sphereZero G) (.id G ∞)) := by
  rw [StableClasses.map_classOfMap, StableClasses.res_classOfMap]
  exact congrArg (StableClasses.classOfMap _ _) (Subtype.ext (EquivariantMap.ext fun x ↦
    congrArg (fun f ↦ f.1 x) (zeroSphereToSphere_comp.{0} G)))

/-- The two maps `G₊ ∧_H S⁰ → S⁰`, `[g, x] ↦ gx`, for the two models of `S⁰`. -/
theorem inducedSphereZeroMap_comp :
    (inducedSphereZeroMap H).comp (inducedMap (G := G) ((zeroSphereToSphere.{0} G).res H)) =
      (zeroSphereToSphere.{0} G).comp (((isOrbitPoint_quotient H).lift (ZeroSphere.fix.{0} G)
        (Sum.inl PUnit.unit) fun _ _ ↦ rfl).comp (isOrbitPoint_quotient H).ofInduced) := by
  refine (PointedInduced.equiv (smul_infty_sphereZero G)).injective
    (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · refine Eq.trans (b := zeroPoint G) ?_ ?_
    · refine (congrArg (inducedSphereZeroMap H).1 (inducedMap_mk (G := G)
        ((zeroSphereToSphere.{0} G).res H) 1 (Sum.inl PUnit.unit))).trans ?_
      exact (inducedSphereZeroMap_mk H 1 _).trans (one_smul G _)
    · refine Eq.symm ((congrArg (fun t ↦ (zeroSphereToSphere.{0} G).1
        (((isOrbitPoint_quotient H).lift (ZeroSphere.fix.{0} G)
          (Sum.inl PUnit.unit) fun _ _ ↦ rfl).1 t)) (IsOrbitPoint.ofInduced_mk.{0}
            (isOrbitPoint_quotient H) 1)).trans ?_)
      exact congrArg (zeroSphereToSphere.{0} G).1
        ((isOrbitPoint_quotient H).lift_smul (ZeroSphere.fix.{0} G) _ _ 1)
  · exact (PointedInduced.restrict ((inducedSphereZeroMap H).comp (inducedMap (G := G)
      ((zeroSphereToSphere.{0} G).res H)))).2.trans (PointedInduced.restrict _).2.symm

/-- The transfer of the class of the identity, in the two models of `S⁰`. -/
theorem map_inducedSphereZeroMap_wirthmuller :
    StableClasses.map (.id G ∞) (inducedSphereZeroMap H)
      (StableClasses.wirthmuller H (hx₀ := smul_infty_sphereZero G) (StableClasses.res H
        (StableClasses.classOfMap (smul_infty_sphereZero G) (smul_infty_sphereZero G)
          (.id G ∞)))) =
    (StableClasses.map (sphereToZeroSphere G) (zeroSphereToSphere G)
      (StableClasses.map (.id G _) ((isOrbitPoint_quotient H).lift
        (ZeroSphere.fix.{0} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl)
          (StableClasses.orbitUnit (isOrbitPoint_quotient H)) :
            StableClasses (ZeroSphere.fix.{0} G) (ZeroSphere.fix.{0} G)) :
      StableClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G)) := by
  have := continuousSMul_of_discreteTopology G ZeroSphere.{0}
  rw [← map_classOfMap_id_res, StableClasses.wirthmuller_map (hx₀ := ZeroSphere.fix.{0} G)
    (hx₀' := smul_infty_sphereZero G) (hy₀ := resFix H (ZeroSphere.fix.{0} G)),
    StableClasses.map_map, inducedSphereZeroMap_comp, StableClasses.orbitUnit,
    StableClasses.orbitExtension_apply, StableClasses.map_map, StableClasses.map_map]
  rfl

/-- **The image of the class of the orbit** `G/H` under `ω₀ᴳ(S⁰; (G/H)⁺) → ω₀ᴳ(S⁰; S⁰)` is the
index `I(G/H)`. -/
theorem zeroStemEquiv_map_orbitUnit :
    zeroStemEquiv G (StableClasses.map (.id G _) ((isOrbitPoint_quotient H).lift
      (ZeroSphere.fix.{0} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl)
        (StableClasses.orbitUnit (isOrbitPoint_quotient H))) = stemIndex G (G ⧸ H) := by
  refine (map_inducedSphereZeroMap_wirthmuller H).symm.trans (Eq.trans ?_ (stemTransfer_one H))
  rw [← classOfMap_id_sphereZero]
  exact (congrArg (StableClasses.map (.id G ∞) (inducedSphereZeroMap H))
    (StableClasses.wirthmullerEquiv_apply _)).symm

end Index

/-! ### The splitting maps with values in the ring -/

section Splitting

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The splitting map** `ζ_H : ω₀ᵂ(S⁰; E⁺) → ω₀ᴳ`, `W = NH/H`, for a `W`-space `E`: the map
`TopComb.weylSplitting` for `X = S⁰` and `n = 0`, with values in the ring `ω₀ᴳ` (T. tom Dieck,
*Transformation Groups*, (8.1), p. 156). -/
def stemSplitting (H : Subgroup G) (E : Type u) [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E] :
    StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E)) →+ StableStem G :=
  (zeroStemEquiv G).toAddMonoidHom.comp (zeroSphereSplitting H E)

/-- The value of `TopComb.stemSplitting`. -/
theorem stemSplitting_apply (H : Subgroup G) (E : Type u) [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E]
    (z : StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E))) :
    stemSplitting H E z = zeroStemEquiv G (zeroSphereSplitting H E z) := rfl

variable {J : Type w} {H : J → Subgroup G} (E : J → Type u) [∀ j, TopologicalSpace (E j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (E j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (E j)]

/-- **The splitting of `ω₀ᴳ`** (T. tom Dieck, *Transformation Groups*, (8.1), p. 156): if `H j`,
`j ∈ J`, is a complete set of representatives of the conjugacy classes of subgroups of the finite
group `G`, `W_j = NH_j/H_j`, and `EW_j` is a classifying space of the family `{1}` of `W_j`, then
each element of `ω₀ᴳ` is `∑ ζ_{H_j}(a_j)` for exactly one family of elements
`a_j ∈ ω₀^{W_j}(S⁰; EW_j⁺)`. -/
theorem bijective_sum_stemSplitting [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hE : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (E j)) :
    Function.Bijective fun a : ∀ j, StableClasses
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := E j)) ↦
          ∑ j, stemSplitting (H j) (E j) (a j) := by
  have h2 := (zeroStemEquiv G).bijective.comp (bijective_sum_zeroSphereSplitting E hH hE)
  convert h2 using 1
  funext a
  exact (map_sum (zeroStemEquiv G) _ _).symm

/-- A homomorphism on a finite direct sum is the sum of its components. -/
theorem directSum_toAddMonoid_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] {B : Type*} [AddCommMonoid B] (f : ∀ i, A i →+ B)
    (a : DirectSum ι A) : DirectSum.toAddMonoid f a = ∑ i, f i (a i) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i z =>
    rw [DirectSum.toAddMonoid_of]
    refine Eq.symm ((Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      fun h ↦ (h (Finset.mem_univ i)).elim).trans ?_)
    · rw [DirectSum.of_eq_of_ne _ _ _ hj, map_zero]
    · rw [DirectSum.of_eq_same]
  | add a a' h h' =>
    rw [map_add, h, h', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (map_add (f i) _ _).symm

/-- **The splitting of** `ω₀ᴳ` as a direct sum: the map
`(ζ_{H_j}) : ⨁_j ω₀^{W_j}(S⁰; EW_j⁺) → ω₀ᴳ` is an isomorphism (T. tom Dieck, *Transformation
Groups*, (8.1), p. 156). -/
theorem bijective_toAddMonoid_stemSplitting [DecidableEq J] (hH : IsConjugacyRepresentatives H)
    (hE : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (E j)) :
    Function.Bijective (DirectSum.toAddMonoid (fun j ↦ stemSplitting (H j) (E j)) :
      (DirectSum J fun j ↦ StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := E j))) →+
          StableStem G) := by
  have := hH.finite
  have := Fintype.ofFinite J
  exact (congrArg Function.Bijective (funext (directSum_toAddMonoid_eq_sum _))).mpr
    ((bijective_sum_stemSplitting E hH hE).comp (DirectSum.addEquivProd _).bijective)

end Splitting

/-- **Proposition II.(8.5)** of T. tom Dieck, *Transformation Groups*, p. 157, for a finite group
`G`: the image of `1_H ∈ ω₀ᵂ(S⁰; E⁺)`, `W = NH/H`, under `ζ_H` is the index `I(G/H)`. This holds
for each `W`-space `E` and each point `e` of `E`. -/
theorem stemSplitting_freeUnit {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E] (e : E) :
    stemSplitting H E (freeUnit.{0} e) = stemIndex G (G ⧸ H) := by
  rw [stemSplitting_apply, zeroSphereSplitting_freeUnit, zeroStemEquiv_map_orbitUnit]

end TopComb
