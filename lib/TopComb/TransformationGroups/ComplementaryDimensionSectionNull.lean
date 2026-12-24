module

public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TopComb.AdditiveInvariant.Over.DoubleCylinder

/-!
# Maps of acyclic spaces into simply connected spaces

Let `X` be a path connected space of the homotopy type of a CW complex with `Hₙ(X; ℤ) = 0` for
`n > 0`, and `Z` a simply connected space. Then every map `g : X → Z` is null-homotopic. This is the
obstruction theory used for Theorem V.2.1(d) of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 230.

## The argument

Let `C = Z ∪ (I × X) ∪ {pt}` be the mapping cone of `g`. It is the union of an open set `U`
equivalent to `Z` and a contractible open set `V` with `U ∩ V ≅ (1/3, 2/3) × X`. By van Kampen `C`
is simply connected, and by excision `H_*(C, U) = H_*(V, U ∩ V) = 0`. So `Z → C` is a weak homotopy
equivalence by the homological Whitehead theorem. The composite `X → Z → C` is null-homotopic, and
so is `g`, as `X` has the homotopy type of a CW complex.

## Main results

* `TopComb.isIso_singularHomology_of_acyclic_cover`: excision for a cover with acyclic parts.
* `TopComb.nullhomotopic_of_isZero_singularHomology`: maps of acyclic spaces into simply connected
  spaces are null-homotopic.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Topology TauCeti

namespace TopComb

/-- `Hₙ(X; ℤ)`. -/
abbrev intSingularHomology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- `Hₙ(f; ℤ)`. -/
abbrev intSingularHomologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : intSingularHomology n X ⟶ intSingularHomology n Y :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)

/-- A map between path connected spaces with vanishing homology in positive degrees is an
isomorphism in homology. -/
theorem isIso_intSingularHomologyMap_of_isZero {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (hX : ∀ n, 0 < n → IsZero (intSingularHomology n X))
    (hY : ∀ n, 0 < n → IsZero (intSingularHomology n Y)) (f : C(X, Y)) (n : ℕ) :
    IsIso (intSingularHomologyMap n f) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀⟩ : Nonempty X := inferInstance
    let R := ModuleCat.of ℤ ℤ
    let sX := singularHomology₀Section R (X := TopCat.of X) x₀
    let sY := singularHomology₀Section R (X := TopCat.of Y) (f x₀)
    have hsX : IsIso sX := ⟨(TopCat.of X).singularHomology₀ε R,
      singularHomology₀Section_singularHomology₀ε R (X := TopCat.of X) x₀,
      singularHomology₀ε_singularHomology₀Section R (X := TopCat.of X) x₀⟩
    have hsY : IsIso sY := ⟨(TopCat.of Y).singularHomology₀ε R,
      singularHomology₀Section_singularHomology₀ε R (X := TopCat.of Y) (f x₀),
      singularHomology₀ε_singularHomology₀Section R (X := TopCat.of Y) (f x₀)⟩
    have hnat : sX ≫ intSingularHomologyMap 0 f = sY :=
      singularHomology₀Section_naturality R (TopCat.ofHom f) x₀
    have : IsIso (sX ≫ intSingularHomologyMap 0 f) := hnat ▸ hsY
    exact IsIso.of_isIso_comp_left sX _
  · exact ⟨0, (hX n hn).eq_of_src _ _, (hY n hn).eq_of_src _ _⟩

theorem isZero_intSingularHomology_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ}
    (h : IsZero (intSingularHomology n X)) :
    IsZero (intSingularHomology n Y) := by
  have := (ConcreteCategory.isIso_iff_bijective (intSingularHomologyMap n e.toFun)).2
    (e.bijective_singularHomologyMap ℤ n)
  exact h.of_iso (asIso (intSingularHomologyMap n e.toFun)).symm

theorem isZero_intSingularHomology_of_contractibleSpace (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] {n : ℕ} (hn : 0 < n) : IsZero (intSingularHomology n X) := by
  have : ContractibleSpace (TopCat.of X) := ‹ContractibleSpace X›
  exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) (TopCat.of X)
    hn.ne'

/-- **Excision for a cover with acyclic parts.** If `Y = U ∪ V` with `U`, `V` open and the inclusion
`V ∩ U → V` is an isomorphism in integral homology, then so is `U → Y`. -/
theorem isIso_singularHomology_of_acyclic_cover {Y : Type} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : V ∪ U = univ)
    (h : ∀ n, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.interPair (X := TopCat.of Y)
      V U).map) (ModuleCat.of ℤ ℤ) n)) (n : ℕ) :
    IsIso (intSingularHomologyMap n (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y))) := by
  have h₁ : ∀ n, IsZero ((TopPair.interPair (X := TopCat.of Y) V U).singularHomology
      (ModuleCat.of ℤ ℤ) n) := fun n => by
    cases n with
    | zero =>
      have := h 0
      exact TopPair.isZero_singularHomology_zero_of_epi _ _ inferInstance
    | succ n =>
      have := h n
      have := h (n + 1)
      exact TopPair.isZero_singularHomology_of_epi_of_mono _ _ rfl inferInstance inferInstance
  have h₂ : ∀ n, IsZero ((TopPair.ofSubset (X := TopCat.of Y) U).singularHomology
      (ModuleCat.of ℤ ℤ) n) := fun n => by
    have := TopPair.isIso_singularHomologyMap_excisionMap (X := TopCat.of Y) (ModuleCat.of ℤ ℤ) V U
      (by rw [hV.interior_eq, hU.interior_eq]; exact hUV) n
    exact (h₁ n).of_iso (asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of Y) V U) (ModuleCat.of ℤ ℤ) n)).symm
  exact TopPair.isIso_homologyMap_map_of_isZero (TopPair.ofSubset (X := TopCat.of Y) U)
    (ModuleCat.of ℤ ℤ) (h₂ (n + 1)) (h₂ n)

/-! ### The mapping cone -/

section Cone

/-- A space with the action of the trivial group. -/
def trivialGSpace (X : Type) [TopologicalSpace X] : GSpaceCat.{0} PUnit :=
  letI : MulAction PUnit X :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  { carrier := X
    cont := ⟨continuous_snd⟩ }

/-- A continuous map as a map of spaces with the action of the trivial group. -/
def trivialGMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    trivialGSpace X ⟶ trivialGSpace Y where
  toFun := f
  map_smul _ _ := rfl

theorem exists_homotopyEquiv_of_isGHomotopyEquiv {X Y : GSpaceCat.{0} PUnit} {f : X ⟶ Y}
    (hf : GSpaceCat.IsGHomotopyEquiv f) : ∃ e : ContinuousMap.HomotopyEquiv X Y,
      e.toFun = f.toFun := by
  obtain ⟨k, ⟨H, -⟩, ⟨K, -⟩⟩ := hf
  exact ⟨⟨f.toFun, k.toFun, ⟨H⟩, ⟨K⟩⟩, rfl⟩

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (g : C(X, Z))

/-- **The mapping cone** `Z ∪ (I × X) ∪ {pt}` of `g : X → Z`. -/
abbrev mapCone : GSpaceCat.{0} PUnit :=
  GSpaceCat.doubleCylinder (trivialGMap g) (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))

/-- The part of the mapping cone of level in `S`. -/
def mapConePart (S : Set ℝ) : Set (mapCone g) :=
  {p | GSpaceCat.cylLevel (trivialGMap g) (trivialGMap (ContinuousMap.const X PUnit.unit.{1})) p
    ∈ S}

theorem isOpen_mapConePart {S : Set ℝ} (hS : IsOpen S) : IsOpen (mapConePart g S) :=
  hS.preimage (GSpaceCat.continuous_cylLevel _ _)

/-- The lower part of the mapping cone is equivalent to `Z`. -/
theorem exists_homotopyEquiv_lower : ∃ e : ContinuousMap.HomotopyEquiv Z
    (mapConePart g (Iio (2 / 3))), ∀ z, (e z : mapCone g) = (GSpaceCat.cylLeft (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))).toFun z := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isGHomotopyEquiv
    (GSpaceCat.isGHomotopyEquiv_cylLower (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})))
  exact ⟨e, fun z => congrArg Subtype.val (DFunLike.congr_fun he z)⟩

/-- The upper part of the mapping cone is contractible. -/
theorem contractibleSpace_upper : ContractibleSpace (mapConePart g (Ioi (1 / 3))) := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_of_isGHomotopyEquiv
    (GSpaceCat.isGHomotopyEquiv_cylUpper (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})))
  have : ContractibleSpace (trivialGSpace PUnit.{1}) :=
    inferInstanceAs (ContractibleSpace PUnit.{1})
  exact e.symm.contractibleSpace

/-- The middle part of the mapping cone is equivalent to `X`. -/
theorem nonempty_homotopyEquiv_middle : Nonempty (ContinuousMap.HomotopyEquiv X
    (mapConePart g (Ioi (1 / 3)) ∩ mapConePart g (Iio (2 / 3)) : Set (mapCone g))) := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_of_isGHomotopyEquiv
    (GSpaceCat.isGHomotopyEquiv_middleSection (Z₀ := trivialGSpace X))
  have h := GSpaceCat.isOpenEmbedding_cylMiddle (trivialGMap g)
    (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))
  have hr := GSpaceCat.range_cylMiddle (trivialGMap g)
    (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))
  have hr' : range (GSpaceCat.cylMiddle (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))).toFun =
      mapConePart g (Ioi (1 / 3)) ∩ mapConePart g (Iio (2 / 3)) :=
    hr.trans (Set.ext fun _ => and_comm)
  exact ⟨e.trans (h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')).toHomotopyEquiv⟩

/-- **Maps of acyclic spaces into simply connected spaces are null-homotopic.** Let `X` be a path
connected space of the homotopy type of a CW complex with `Hₙ(X; ℤ) = 0` for `n > 0`, and let `Z`
be simply connected. Then every map `g : X → Z` is homotopic to a constant map. -/
theorem nullhomotopic_of_isZero_singularHomology [CWType X] [PathConnectedSpace X]
    [SimplyConnectedSpace Z] (hX : ∀ n, 0 < n → IsZero (intSingularHomology n X)) :
    ∃ z : Z, g.Homotopic (ContinuousMap.const X z) := by
  let U := mapConePart g (Iio (2 / 3))
  let V := mapConePart g (Ioi (1 / 3))
  have hU : IsOpen U := isOpen_mapConePart g isOpen_Iio
  have hV : IsOpen V := isOpen_mapConePart g isOpen_Ioi
  have hVU : V ∪ U = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases lt_or_ge (GSpaceCat.cylLevel (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})) p) (2 / 3) with h | h
    · exact .inr h
    · exact .inl (lt_of_lt_of_le (by norm_num) h)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_lower g
  obtain ⟨e₀⟩ := nonempty_homotopyEquiv_middle g
  have : ContractibleSpace V := contractibleSpace_upper g
  have : SimplyConnectedSpace U := e.symm.simplyConnectedSpace
  have hpc : PathConnectedSpace (V ∩ U : Set (mapCone g)) := e₀.pathConnectedSpace
  have hsc : SimplyConnectedSpace (mapCone g) := simplyConnectedSpace_of_interior_union
    (A := V) (B := U) (by rw [hV.interior_eq, hU.interior_eq, hVU])
    (isPathConnected_iff_pathConnectedSpace.2 hpc)
  let j : C(Z, mapCone g) := (GSpaceCat.cylLeft (trivialGMap g)
    (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))).toFun
  have hj : j.IsWeakHomotopyEquivalence := by
    rw [ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_int]
    intro n
    let W : Set V := Subtype.val ⁻¹' U
    let w : (V ∩ U : Set (mapCone g)) ≃ₜ W :=
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : PathConnectedSpace W := (e₀.trans w.toHomotopyEquiv).pathConnectedSpace
    have hW : ∀ n, 0 < n → IsZero (intSingularHomology n W) := fun n hn =>
      isZero_intSingularHomology_of_homotopyEquiv (e₀.trans w.toHomotopyEquiv) (hX n hn)
    have hV' : ∀ n, 0 < n → IsZero (intSingularHomology n V) := fun n hn =>
      isZero_intSingularHomology_of_contractibleSpace V hn
    have h₁ : Function.Bijective (ContinuousMap.singularHomologyMap ℤ n
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, mapCone g))) :=
      (ConcreteCategory.isIso_iff_bijective _).1 (isIso_singularHomology_of_acyclic_cover hU hV hVU
        (fun n => isIso_intSingularHomologyMap_of_isZero hW hV'
          (⟨Subtype.val, continuous_subtype_val⟩ : C(W, V)) n) n)
    have hj : j = (⟨Subtype.val, continuous_subtype_val⟩ : C(U, mapCone g)).comp e.toFun :=
      ContinuousMap.ext fun z => (he z).symm
    rw [hj, ContinuousMap.singularHomologyMap_comp', LinearMap.coe_comp]
    exact h₁.comp (e.bijective_singularHomologyMap ℤ n)
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  refine ⟨z₀, (hj.comp_homotopic_comp_iff (K := X)).1 ?_⟩
  let p₀ : mapCone g := (GSpaceCat.cylRight (trivialGMap g)
    (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))).toFun PUnit.unit
  have h₁ : (j.comp g).Homotopic (ContinuousMap.const X p₀) := ⟨{
    toFun := fun p => GSpaceCat.cylPt (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})) p.1 p.2
    continuous_toFun := GSpaceCat.continuous_cylPt (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1}))
    map_zero_left := fun a => GSpaceCat.cylMid_zero (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})) a
    map_one_left := fun a => GSpaceCat.cylMid_one (trivialGMap g)
      (trivialGMap (ContinuousMap.const X PUnit.unit.{1})) a }⟩
  have h₂ : (ContinuousMap.const X p₀).Homotopic (ContinuousMap.const X (j z₀)) :=
    ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined p₀ (j z₀))
  exact h₁.trans h₂

end Cone

end TopComb
