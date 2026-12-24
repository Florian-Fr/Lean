module

public import TopComb.EquivariantHomotopy.IndexedSpectraLie.StableBifunctors
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.SuspensionOver

/-!
# The theories of a spectrum over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the continuous
representations of a compact Lie group, and let `E` be a spectrum.

* `TopComb.HomotopySpectrum.exact_right_over`, `TopComb.HomotopySpectrum.exact_left_over`: the
  exact sequences of a mapping cone for the groups `χ₀ᴳ(X; Y)` over `𝒜`; T. tom Dieck,
  *Transformation Groups*, de Gruyter, 1987, (6.3), p. 142.
* `TopComb.HomotopySpectrum.bifunctorOver`: the groups `χ₀ᴳ(X; Y)` over `𝒜` form a stable
  bifunctor. This gives the groups `χ_nᴳ(X; Y)`, `n ∈ ℤ`, with the exact sequences (6.3), the
  suspension isomorphisms (6.5) and (6.6), and the homology and cohomology theories of `E` over
  `𝒜`, pp. 142–145.
* `TopComb.HomotopySpectrum.toBifunctor`: the comparison with the groups over all representations;
  it is an isomorphism if `𝒜` consists of all representations, for example for the continuous
  representations of a finite group with the discrete topology
  (`TopComb.HomotopySpectrum.bijective_toBifunctor_continuous`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe v u u' u₁ u₂

namespace TopComb

open ComplexRep AdmissibleReps PointedGSpace

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

namespace HomotopySpectrum

variable {E : HomotopySpectrum.{v, u} G} {E' : HomotopySpectrum.{v, u'} G} {𝒜 ℬ : AdmissibleReps G}

/-! ### The exact sequences -/

/-- **Exactness in the second variable**: `χ₀ᴳ(A; X) → χ₀ᴳ(A; Y) → χ₀ᴳ(A; C(f))` is exact, for the
groups over a class of representations. -/
theorem exact_right_over (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y) :
    Function.Exact
    (mapHomOver (HoMap.id A) (of (PointedGSpace.map f)) :
      E.ClassesOver 𝒜 A X →+ E.ClassesOver 𝒜 A Y)
    (mapHomOver (HoMap.id A) (of (PointedGSpace.map (coneIncl f))) : _ →+
      E.ClassesOver 𝒜 A (cone f)) := by
  intro z
  constructor
  · intro hz
    induction z using repOver_induction with | _ V hV c
    rw [mapHomOver_repOver, hoRight_id, comp_id] at hz
    obtain ⟨U, W, hW, e, h⟩ := exists_bond_eq_zero_of_repOver hz
    rw [bond_hoRight] at h
    rw [← repOver_bond hW e]
    generalize bond e c = d at h
    obtain ⟨k, hk⟩ := exists_factor_suspension _ f h
    obtain ⟨w, hw⟩ := (bijective_suspendOver (E := E) (𝒜 := 𝒜) (X := A) (Y := X) (TrivialRep G 1)
      (memReal_trivialRep 1) (hasBoundedOrbits_trivialRep 1)).2
        (repOver hW (k ⊚ exchHo (repSphere G W) (repSphere G (TrivialRep G 1)) A))
    refine ⟨w, (bijective_suspendOver (TrivialRep G 1) (memReal_trivialRep 1)
      (hasBoundedOrbits_trivialRep 1)).1 ?_⟩
    rw [suspendOver_mapHomOver, hw, mapHomOver_repOver, hoRight_id, hoRight_id, comp_id,
      ← comp_assoc, hk, suspendOver_repOver, suspendRep, comp_assoc]
  · rintro ⟨w, rfl⟩
    rw [mapHomOver_mapHomOver, StableBifunctor.coneIncl_comp, mapHomOver_zero_right]

/-- **Exactness in the first variable**: `χ₀ᴳ(C(f); A) → χ₀ᴳ(Y; A) → χ₀ᴳ(X; A)` is exact, for the
groups over a class of representations. -/
theorem exact_left_over (A : PointedGSpace.{u₂} G) {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y) :
    Function.Exact
    (mapHomOver (of (PointedGSpace.map (coneIncl f))) (HoMap.id A) :
      E.ClassesOver 𝒜 (cone f) A →+ E.ClassesOver 𝒜 Y A)
    (mapHomOver (of (PointedGSpace.map f)) (HoMap.id A) : _ →+ E.ClassesOver 𝒜 X A) := by
  intro z
  constructor
  · intro hz
    induction z using repOver_induction with | _ V hV c
    rw [mapHomOver_repOver, hoRight_id, id_comp] at hz
    obtain ⟨U, W, hW, e, h⟩ := exists_bond_eq_zero_of_repOver hz
    rw [bond_comp_hoRight] at h
    rw [← repOver_bond hW e]
    generalize bond e c = d at h
    induction d using Quotient.inductionOn with
    | h d =>
      obtain ⟨H, hH⟩ := MappingCone.exists_extension X.smul_pt f
        ((E.space W).smash A).smul_pt d (Quotient.exact h)
      refine ⟨repOver (V := W) hW (of (A := susp W (cone f)) H), ?_⟩
      rw [mapHomOver_repOver, hoRight_id, id_comp]
      exact congrArg (fun r : PointedEquivariantMap G (susp W Y) _ _ _ ↦ repOver hW (of r)) hH
  · rintro ⟨w, rfl⟩
    rw [mapHomOver_mapHomOver, StableBifunctor.coneIncl_comp, mapHomOver_zero_left]

/-! ### The stable bifunctor of a spectrum -/

variable (𝒜) in
/-- The suspension isomorphism `σ₁ : χ₀ᴳ(X; Y) ≅ χ₀ᴳ(S¹ ∧ X; S¹ ∧ Y)` over a class of
representations. -/
def suspendOneOver (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    E.ClassesOver 𝒜 X Y ≃+
      E.ClassesOver 𝒜 (susp (TrivialRep G 1) X) (susp (TrivialRep G 1) Y) :=
  AddEquiv.ofBijective (suspendOver (TrivialRep G 1))
    (bijective_suspendOver (TrivialRep G 1) (memReal_trivialRep 1) (hasBoundedOrbits_trivialRep 1))

variable (E 𝒜) in
/-- **The stable bifunctor of a spectrum over a class of representations**: the groups
`χ₀ᴳ(X; Y)` with the suspension isomorphisms `σ₁`. Its graded groups are the groups `χ_nᴳ(X; Y)`
of T. tom Dieck, *Transformation Groups*, p. 142. -/
def bifunctorOver : StableBifunctor.{v, u₁, u₂, max v u₁ u u₂} G where
  obj X Y := E.ClassesOver 𝒜 X Y
  map α β := mapHomOver α β
  map_id := mapHomOver_id
  map_map := mapHomOver_mapHomOver
  suspendOne := suspendOneOver 𝒜
  suspendOne_map := suspendOver_mapHomOver (TrivialRep G 1)
  exact_right := exact_right_over
  exact_left := exact_left_over

variable (E) in
/-- **The stable bifunctor of a spectrum**, for the class of all representations: the groups
`TopComb.HomotopySpectrum.Classes`. -/
def bifunctor : StableBifunctor.{v, u₁, u₂, max v u₁ u u₂} G where
  obj X Y := E.Classes X Y
  map α β := mapHom α β
  map_id := mapHom_id
  map_map := mapHom_mapHom
  suspendOne := suspendOneEquiv
  suspendOne_map := suspend_mapHom (TrivialRep G 1)
  exact_right _ _ _ := exact_right
  exact_left _ _ _ := exact_left

/-- The morphism of stable bifunctors of a morphism of homotopy spectra. -/
def changeBifunctor (φ : Hom E E') : StableBifunctor.Hom
    (E.bifunctorOver 𝒜 : StableBifunctor.{v, u₁, u₂, _} G) (E'.bifunctorOver 𝒜) where
  app _ _ := changeOver φ
  app_map := changeOver_mapHomOver φ
  app_suspendOne _ _ z := (suspendOver_changeOver (TrivialRep G 1) φ z).symm

/-- The morphism of stable bifunctors for classes `𝒜 ≤ ℬ` of representations. -/
def inclusionBifunctor (h : 𝒜 ≤ ℬ) : StableBifunctor.Hom
    (E.bifunctorOver 𝒜 : StableBifunctor.{v, u₁, u₂, _} G) (E.bifunctorOver ℬ) where
  app _ _ := inclusionOver h
  app_map := inclusionOver_mapHomOver h
  app_suspendOne _ _ z := inclusionOver_suspendOver (TrivialRep G 1) h z

variable (E 𝒜) in
/-- **The comparison of the groups over `𝒜` with the groups over all representations**, as a
morphism of stable bifunctors. -/
def toBifunctor : StableBifunctor.Hom
    (E.bifunctorOver 𝒜 : StableBifunctor.{v, u₁, u₂, _} G) E.bifunctor where
  app _ _ := topEquivOver.toAddMonoidHom.comp (inclusionOver fun V _ ↦ mem_top V)
  app_map α β z := (congrArg topEquivOver (inclusionOver_mapHomOver _ α β z)).trans
    (topEquivOver_mapHomOver α β _)
  app_suspendOne _ _ z :=
    (congrArg topEquivOver (inclusionOver_suspendOver (TrivialRep G 1) _ z)).trans
      (topEquivOver_suspendOver (TrivialRep G 1) _)

theorem toBifunctor_repOver {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G}
    {V : ComplexRep G} (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    (E.toBifunctor 𝒜).app X Y (repOver hV c : E.ClassesOver 𝒜 X Y) = rep c :=
  (congrArg topEquivOver (inclusionOver_repOver (fun V _ ↦ mem_top V) hV c)).trans
    (topEquivOver_repOver (mem_top V) c)

/-- For the class of all representations the comparison is an isomorphism. -/
theorem bijective_toBifunctor (h : 𝒜 = ⊤) (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    Function.Bijective ((E.toBifunctor 𝒜).app X Y) := by
  subst h
  have h1 : ∀ z : E.ClassesOver ⊤ X Y, (E.toBifunctor ⊤).app X Y z = topEquivOver z := fun z ↦ by
    induction z using repOver_induction with | _ V hV c
    rw [toBifunctor_repOver, topEquivOver_repOver]
  exact (funext h1 : ⇑((E.toBifunctor ⊤).app X Y) = topEquivOver) ▸ topEquivOver.bijective

/-- **The comparison for discrete groups**, in particular for finite groups: over the continuous
representations the groups `χ₀ᴳ(X; Y)` are the groups over all representations. -/
theorem bijective_toBifunctor_continuous [TopologicalSpace G] [DiscreteTopology G]
    (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    Function.Bijective ((E.toBifunctor (continuous G)).app X Y) :=
  bijective_toBifunctor continuous_eq_top X Y

/-- The graded groups of the stable bifunctor of a spectrum are the groups
`TopComb.HomotopySpectrum.Graded`. -/
def gradedBifunctorEquiv (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∀ n : ℤ, E.bifunctor.Graded X Y n ≃+ E.Graded X Y n
  | .ofNat 0 => AddEquiv.refl (E.Classes X Y)
  | .ofNat (n + 1) => AddEquiv.refl (E.Classes (susp (TrivialRep G (n + 1)) X) Y)
  | .negSucc n => AddEquiv.refl (E.Classes X (susp (TrivialRep G (n + 1)) Y))

theorem gradedBifunctorEquiv_gradedMap {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ) (z : E.bifunctor.Graded X Y n) :
    gradedBifunctorEquiv X' Y' n (E.bifunctor.gradedMap α β n z) =
      gradedMap α β n (gradedBifunctorEquiv X Y n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl

theorem gradedBifunctorEquiv_suspendRight {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G}
    (n : ℤ) (z : E.bifunctor.Graded X Y n) :
    gradedBifunctorEquiv X (susp (TrivialRep G 1) Y) (n + 1) (E.bifunctor.suspendRight X Y n z) =
      gradedSuspendRight X Y n (gradedBifunctorEquiv X Y n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc 0 => rfl
  | .negSucc (_ + 1) => rfl

theorem gradedBifunctorEquiv_suspendLeft {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G}
    (n : ℤ) (z : E.bifunctor.Graded X Y (n + 1)) :
    gradedBifunctorEquiv (susp (TrivialRep G 1) X) Y n (E.bifunctor.suspendLeft X Y n z) =
      gradedSuspendLeft X Y n (gradedBifunctorEquiv X Y (n + 1) z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc 0 => rfl
  | .negSucc (_ + 1) => rfl

end HomotopySpectrum

/-! ### Spectra indexed by a class of representations -/

namespace IndexedSpectrumOver

open HomotopySpectrum

variable {𝒜 : AdmissibleReps G} (E : IndexedSpectrumOver.{v, u} 𝒜)

/-- **The stable bifunctor of a spectrum indexed by a class of representations**: the groups
`χ₀ᴳ(X; Y)`, with graded groups `χ_nᴳ(X; Y)`. -/
abbrev bifunctor : StableBifunctor.{v, u₁, u₂, max v u₁ u u₂} G :=
  E.toHomotopySpectrum.bifunctorOver 𝒜

/-- The groups of the restriction of a spectrum `F` to the class `𝒜` as a stable bifunctor; compare
`TopComb.IndexedSpectrum.overEquiv`. -/
def _root_.TopComb.IndexedSpectrum.overBifunctor (F : IndexedSpectrum.{v, u} G)
    (𝒜 : AdmissibleReps G) : StableBifunctor.Hom
      (F.toHomotopySpectrum.bifunctorOver 𝒜 : StableBifunctor.{v, u₁, u₂, _} G)
        (F.over 𝒜).bifunctor :=
  changeBifunctor (F.toOver 𝒜)

theorem _root_.TopComb.IndexedSpectrum.bijective_overBifunctor (F : IndexedSpectrum.{v, u} G)
    (𝒜 : AdmissibleReps G) (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    Function.Bijective ((F.overBifunctor 𝒜).app X Y) := (F.overEquiv 𝒜 X Y).bijective

/-- **The comparison of the groups of a spectrum `F` with the groups of its restriction to `𝒜`**:
the homomorphisms from the group of the restriction to the group over all representations, as a
morphism of stable bifunctors. -/
def _root_.TopComb.IndexedSpectrum.overComparison (F : IndexedSpectrum.{v, u} G)
    (𝒜 : AdmissibleReps G) : StableBifunctor.Hom
      ((F.over 𝒜).bifunctor : StableBifunctor.{v, u₁, u₂, _} G) F.toHomotopySpectrum.bifunctor :=
  (F.toHomotopySpectrum.toBifunctor 𝒜).comp
    ((F.overBifunctor 𝒜).inverse (F.bijective_overBifunctor 𝒜))

theorem _root_.TopComb.IndexedSpectrum.overComparison_rep (F : IndexedSpectrum.{v, u} G)
    {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G} {V : ComplexRep G} (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((F.toHomotopySpectrum.space V).smash Y)) :
    (F.overComparison 𝒜).app X Y ((F.over 𝒜).rep hV c) = HomotopySpectrum.rep c := by
  rw [← F.overEquiv_repOver hV c]
  refine (congrArg ((F.toHomotopySpectrum.toBifunctor 𝒜).app X Y)
    ((F.overBifunctor 𝒜).inverse_app_app (F.bijective_overBifunctor 𝒜) (repOver hV c))).trans ?_
  exact toBifunctor_repOver hV c

/-- **The comparison for discrete groups**, in particular for finite groups: the groups of the
restriction of a spectrum to the continuous representations are the groups of the spectrum. -/
theorem _root_.TopComb.IndexedSpectrum.bijective_overComparison [TopologicalSpace G]
    [DiscreteTopology G] (F : IndexedSpectrum.{v, u} G) (X : PointedGSpace.{u₁} G)
    (Y : PointedGSpace.{u₂} G) : Function.Bijective ((F.overComparison (continuous G)).app X Y) :=
  (bijective_toBifunctor_continuous X Y).comp
    ((F.overBifunctor (continuous G)).bijective_inverse (F.bijective_overBifunctor _) X Y)

end IndexedSpectrumOver

end TopComb
