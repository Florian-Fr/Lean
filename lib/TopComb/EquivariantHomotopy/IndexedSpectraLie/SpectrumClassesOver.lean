module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumSuspension
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.RestrictedSpectra

/-!
# The groups of a spectrum over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `E` be a spectrum in the homotopy
category. For pointed `G`-spaces `X` and `Y` the group

* `E.ClassesOver 𝒜 X Y` (`TopComb.HomotopySpectrum.ClassesOver`)

is the direct limit of the groups `[S^V ∧ X, E(V) ∧ Y]⁰_G` over the representations `V` of the class
`𝒜`. For `E` a spectrum indexed by `𝒜` this is the group `χ₀ᴳ(X; Y)` of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 142.

* `TopComb.HomotopySpectrum.repOver hV c` is the element represented by a class `c` over `V ∈ 𝒜`;
  two classes represent the same element if and only if they become equal over a representation in
  `𝒜` (`TopComb.HomotopySpectrum.repOver_eq_iff`).
* `TopComb.HomotopySpectrum.mapHomOver`: functoriality in `X` and `Y`.
* `TopComb.HomotopySpectrum.changeOver`: functoriality in the spectrum.
* `TopComb.HomotopySpectrum.inclusionOver`: the homomorphism for classes `𝒜 ≤ ℬ`.
* `TopComb.HomotopySpectrum.topEquivOver`: for the class of all representations the group is
  `E.Classes X Y`.
-/

@[expose] public section

noncomputable section

universe v u u' u'' u₁ u₂

namespace TopComb

open ComplexRep AdmissibleReps PointedGSpace StableSystem AdditiveSystem

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

namespace HomotopySpectrum

/-! ### Morphisms of the direct systems -/

section System

variable {B : HomotopySpectrum.{v, u} G} {B' : HomotopySpectrum.{v, u'} G}

/-- The morphism of the systems `[S^V ∧ X, B(V)]⁰_G → [S^V ∧ X', B'(V)]⁰_G` of a class `X' → X` and
a morphism `B → B'`. -/
def systemMap {X X' : PointedGSpace.{u₁} G} (α : HoMap X' X) (β : Hom B B') :
    AdditiveSystem.Hom (B.system X) (B'.system X') where
  app V (c : HoMap (susp V X) (B.space V)) := β.app V ⊚ c ⊚ hoRight (repSphere G V) α
  app_map {U V W} e (c : HoMap (susp V X) (B.space V)) := by
    change β.app W ⊚ (B.str e ⊚ stabHo e c) ⊚ _ = B'.str e ⊚ stabHo e (β.app V ⊚ c ⊚ _)
    rw [stabHo_comp, stabHo_comp_hoRight, comp_assoc, ← comp_assoc, β.comm, comp_assoc]
  app_add V (c d : HoMap (susp ((line G).prod V) X) (B.space _)) :=
    (congrArg (β.app _ ⊚ ·) (add_comp_hoRight α c d)).trans (comp_add _ _ _)

/-- The morphism `E ∧ Y → E' ∧ Y` of a morphism `E → E'` of homotopy spectra. -/
def Hom.smash (φ : Hom B B') (Y : PointedGSpace.{u₂} G) : Hom (B.smash Y) (B'.smash Y) where
  app V := hoLeft Y (φ.app V)
  comm {U V W} e := by
    change hoLeft Y (φ.app W) ⊚ hoLeft Y (B.str e) ⊚ assocHo _ _ _ =
      (hoLeft Y (B'.str e) ⊚ assocHo _ _ _) ⊚ hoRight _ (hoLeft Y (φ.app V))
    rw [← comp_assoc, ← hoLeft_comp, φ.comm, hoLeft_comp, comp_assoc, comp_assoc,
      assocHo_hoRight_hoLeft]

end System

/-! ### The groups `χ₀ᴳ(X; Y)` over a class of representations -/

variable (E : HomotopySpectrum.{v, u} G) (𝒜 : AdmissibleReps G)

/-- **The abelian group `χ₀ᴳ(X; Y)`** of a spectrum `χ = E` over a class `𝒜` of representations
(T. tom Dieck, *Transformation Groups*, p. 142): the direct limit of the groups
`[S^V ∧ X, E(V) ∧ Y]⁰_G`, `V ∈ 𝒜`. -/
abbrev ClassesOver (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    Type (max v u₁ u u₂) :=
  ((E.smash Y).system X).LimitOver 𝒜

variable {E 𝒜} {ℬ 𝒞 : AdmissibleReps G} {E' : HomotopySpectrum.{v, u'} G}
  {E'' : HomotopySpectrum.{v, u''} G} {X X' X'' : PointedGSpace.{u₁} G}
  {Y Y' Y'' : PointedGSpace.{u₂} G} {U V V' W : ComplexRep G}

/-- The element of `χ₀ᴳ(X; Y)` which is represented by a class in `[S^V ∧ X, E(V) ∧ Y]⁰_G`,
`V ∈ 𝒜`. -/
def repOver (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V).smash Y)) : E.ClassesOver 𝒜 X Y :=
  clsOver (T := ((E.smash Y).system X).toStableSystem) hV c

@[elab_as_elim]
theorem repOver_induction {p : E.ClassesOver 𝒜 X Y → Prop}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V).smash Y)),
      p (repOver hV c)) (z) : p z :=
  limitOver_induction (T := ((E.smash Y).system X).toStableSystem) h z

/-- **Equality in the direct limit**: two classes represent the same element of `χ₀ᴳ(X; Y)` if and
only if their images under maps `b_{W,V}` and `b_{W,V'}`, `W ∈ 𝒜`, agree. -/
theorem repOver_eq_iff {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c : HoMap (susp V X) ((E.space V).smash Y)}
    {d : HoMap (susp V' X) ((E.space V').smash Y)} :
    repOver hV c = repOver hV' d ↔ ∃ (U U' W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W)
      (e' : (U'.prod V').Iso W), bond e c = bond e' d := by
  refine (clsOver_eq_iff (T := ((E.smash Y).system X).toStableSystem)).trans ?_
  refine exists_congr fun U ↦ exists_congr fun U' ↦ exists_congr fun W ↦ exists_congr fun _ ↦
    exists_congr fun e ↦ exists_congr fun e' ↦ ?_
  rw [← str_comp_stabHo, ← str_comp_stabHo]
  rfl

@[simp]
theorem repOver_bond (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    repOver hW (bond e c) = repOver (right_mem e hW) c :=
  (congrArg (repOver hW) (str_comp_stabHo e c)).symm.trans
    (clsOver_map (T := ((E.smash Y).system X).toStableSystem) hW e c)

/-- Each two elements are represented over a common representation `ℂ ⊕ V`. -/
theorem exists_repOver_eq₂ (z z' : E.ClassesOver 𝒜 X Y) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜)
      (c c' : HoMap (susp ((line G).prod V) X) ((E.space ((line G).prod V)).smash Y)),
      repOver (line_prod_mem hV) c = z ∧ repOver (line_prod_mem hV) c' = z' :=
  exists_clsOver_eq₂ (T := ((E.smash Y).system X).toStableSystem) line_mem z z'

/-- **The map** `[S^{ℂ ⊕ V} ∧ X, E(ℂ ⊕ V) ∧ Y]⁰_G → χ₀ᴳ(X; Y)` **is additive.** -/
theorem repOver_add (hV : (line G).prod V ∈ 𝒜)
    (c d : HoMap (susp ((line G).prod V) X) ((E.space _).smash Y)) :
    repOver hV (c + d) = (repOver hV c + repOver hV d : E.ClassesOver 𝒜 X Y) :=
  clsOver_add (T := (E.smash Y).system X) hV c d

theorem repOver_zero (hV : V ∈ 𝒜) :
    repOver hV (zero (susp V X) ((E.space V).smash Y)) = (0 : E.ClassesOver 𝒜 X Y) := by
  let e : ((line G).prod V).Iso ((line G).prod V) := .refl _
  rw [← repOver_bond (line_prod_mem hV) e, bond_zero]
  exact clsOver_zero (T := (E.smash Y).system X) (line_prod_mem hV)

/-- A representative of the zero element becomes null-homotopic over a representation in `𝒜`. -/
theorem exists_bond_eq_zero_of_repOver {hV : V ∈ 𝒜} {c : HoMap (susp V X) ((E.space V).smash Y)}
    (h : (repOver hV c : E.ClassesOver 𝒜 X Y) = 0) :
    ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W), bond e c = zero _ _ := by
  rw [← repOver_zero hV] at h
  obtain ⟨U, W, hW, e, h⟩ :=
    exists_map_eq_of_clsOver_eq (T := ((E.smash Y).system X).toStableSystem) h
  exact ⟨U, W, hW, e, (str_comp_stabHo e c).symm.trans (h.trans ((str_comp_stabHo e _).trans
    (bond_zero e)))⟩

/-- Homomorphisms on `χ₀ᴳ(X; Y)` agree if they agree on representatives. -/
theorem classesOver_hom_ext {B : Type*} [AddCommGroup B] {f g : E.ClassesOver 𝒜 X Y →+ B}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V).smash Y)),
      f (repOver hV c) = g (repOver hV c)) : f = g :=
  limitOver_hom_ext (T := (E.smash Y).system X) h

/-! ### Functoriality in the spaces -/

/-- **The homomorphism** `χ₀ᴳ(X; Y) → χ₀ᴳ(X'; Y')` of homotopy classes `X' → X` and `Y → Y'`. -/
def mapHomOver (α : HoMap X' X) (β : HoMap Y Y') : E.ClassesOver 𝒜 X Y →+ E.ClassesOver 𝒜 X' Y' :=
  (systemMap α (E.smashHom β)).lim 𝒜

@[simp]
theorem mapHomOver_repOver (α : HoMap X' X) (β : HoMap Y Y') (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    mapHomOver α β (repOver hV c : E.ClassesOver 𝒜 X Y) =
      repOver hV (hoRight (E.space V) β ⊚ c ⊚ hoRight (repSphere G V) α) :=
  AdditiveSystem.Hom.lim_clsOver (systemMap α (E.smashHom β)) hV c

theorem mapHomOver_id (z : E.ClassesOver 𝒜 X Y) :
    mapHomOver (HoMap.id X) (HoMap.id Y) z = z := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, hoRight_id, hoRight_id, id_comp, comp_id]

theorem mapHomOver_mapHomOver (α : HoMap X' X) (α' : HoMap X'' X') (β : HoMap Y Y')
    (β' : HoMap Y' Y'') (z : E.ClassesOver 𝒜 X Y) :
    mapHomOver α' β' (mapHomOver α β z) = mapHomOver (α ⊚ α') (β' ⊚ β) z := by
  induction z using repOver_induction with | _ V hV c
  simp only [mapHomOver_repOver, hoRight_comp, comp_assoc]

theorem mapHomOver_zero_right (α : HoMap X' X) (z : E.ClassesOver 𝒜 X Y) :
    mapHomOver α (zero Y Y') z = 0 := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, hoRight_zero, zero_comp, repOver_zero]

theorem mapHomOver_zero_left (β : HoMap Y Y') (z : E.ClassesOver 𝒜 X Y) :
    mapHomOver (zero X' X) β z = 0 := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, hoRight_zero, comp_zero, comp_zero, repOver_zero]

/-! ### Functoriality in the spectrum -/

/-- **The homomorphism** `χ₀ᴳ(X; Y) → χ'₀ᴳ(X; Y)` of a morphism of homotopy spectra. -/
def changeOver (φ : Hom E E') : E.ClassesOver 𝒜 X Y →+ E'.ClassesOver 𝒜 X Y :=
  (systemMap (HoMap.id X) (φ.smash Y)).lim 𝒜

@[simp]
theorem changeOver_repOver (φ : Hom E E') (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    changeOver φ (repOver hV c : E.ClassesOver 𝒜 X Y) = repOver hV (hoLeft Y (φ.app V) ⊚ c) := by
  refine (AdditiveSystem.Hom.lim_clsOver (systemMap (HoMap.id X) (φ.smash Y)) hV c).trans
    (congrArg (repOver hV) ?_)
  change hoLeft Y (φ.app V) ⊚ c ⊚ hoRight (repSphere G V) (HoMap.id X) = _
  rw [hoRight_id, comp_id]

theorem changeOver_mapHomOver (φ : Hom E E') (α : HoMap X' X) (β : HoMap Y Y')
    (z : E.ClassesOver 𝒜 X Y) :
    changeOver φ (mapHomOver α β z) = mapHomOver α β (changeOver φ z) := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, changeOver_repOver, changeOver_repOver, mapHomOver_repOver,
    ← comp_assoc, hoLeft_hoRight]
  simp only [comp_assoc]

/-- A morphism of homotopy spectra which consists of homotopy equivalences `E(V) → E'(V)` for the
representations `V` of the class `𝒜` induces isomorphisms of the groups over `𝒜`. -/
theorem bijective_changeOver (φ : Hom E E')
    (h : ∀ V ∈ 𝒜, ∃ ψ : HoMap (E'.space V) (E.space V),
      ψ ⊚ φ.app V = HoMap.id _ ∧ φ.app V ⊚ ψ = HoMap.id _) :
    Function.Bijective (changeOver φ : E.ClassesOver 𝒜 X Y →+ E'.ClassesOver 𝒜 X Y) := by
  refine AdditiveSystem.Hom.bijective_lim _ fun V hV ↦ ?_
  obtain ⟨ψ, h1, h2⟩ := h V hV
  have h3 : ∀ c : HoMap (susp V X) ((E.space V).smash Y), hoLeft Y ψ ⊚ hoLeft Y (φ.app V) ⊚ c ⊚
      hoRight (repSphere G V) (HoMap.id X) = c := fun c ↦ by
    rw [hoRight_id, comp_id, ← comp_assoc, ← hoLeft_comp, h1, hoLeft_id, id_comp]
  have h4 : ∀ c : HoMap (susp V X) ((E'.space V).smash Y), hoLeft Y (φ.app V) ⊚ (hoLeft Y ψ ⊚ c) ⊚
      hoRight (repSphere G V) (HoMap.id X) = c := fun c ↦ by
    rw [hoRight_id, comp_id, ← comp_assoc, ← hoLeft_comp, h2, hoLeft_id, id_comp]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun c : HoMap (susp V X) ((E'.space V).smash Y) ↦ hoLeft Y ψ ⊚ c, h3, h4⟩

/-! ### Change of the class of representations -/

/-- **The homomorphism** from the group over `𝒜` to the group over a larger class `ℬ`. -/
def inclusionOver (h : 𝒜 ≤ ℬ) : E.ClassesOver 𝒜 X Y →+ E.ClassesOver ℬ X Y :=
  ((E.smash Y).system X).inclusion h

@[simp]
theorem inclusionOver_repOver (h : 𝒜 ≤ ℬ) (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    inclusionOver h (repOver hV c : E.ClassesOver 𝒜 X Y) = repOver (h hV) c :=
  inclusion_clsOver (T := (E.smash Y).system X) h hV c

theorem inclusionOver_mapHomOver (h : 𝒜 ≤ ℬ) (α : HoMap X' X) (β : HoMap Y Y')
    (z : E.ClassesOver 𝒜 X Y) :
    inclusionOver h (mapHomOver α β z) = mapHomOver α β (inclusionOver h z) :=
  inclusion_lim (systemMap α (E.smashHom β)) h z

/-- **The comparison**: over the class of all representations the group is
`TopComb.HomotopySpectrum.Classes`. -/
def topEquivOver : E.ClassesOver ⊤ X Y ≃+ E.Classes X Y := ((E.smash Y).system X).limitTopEquiv

@[simp]
theorem topEquivOver_repOver (hV : V ∈ (⊤ : AdmissibleReps G))
    (c : HoMap (susp V X) ((E.space V).smash Y)) : topEquivOver (repOver hV c) = rep c :=
  limitTopEquiv_clsOver (T := (E.smash Y).system X) hV c

theorem topEquivOver_mapHomOver (α : HoMap X' X) (β : HoMap Y Y') (z : E.ClassesOver ⊤ X Y) :
    topEquivOver (mapHomOver α β z) = mapHom α β (topEquivOver z) := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, topEquivOver_repOver, topEquivOver_repOver, mapHom_rep]

end HomotopySpectrum

/-! ### The groups of a spectrum over a class of representations -/

namespace IndexedSpectrumOver

open HomotopySpectrum

variable {𝒜 ℬ : AdmissibleReps G} (E : IndexedSpectrumOver.{v, u} 𝒜)

/-- **The homotopy spectrum of a spectrum over `𝒜`**, with one-point spaces for the
representations which do not belong to `𝒜`. -/
abbrev toHomotopySpectrum : HomotopySpectrum.{v, u} G := E.extend.toHomotopySpectrum

variable {E} {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G} {U V V' W : ComplexRep G}

variable (E X Y) in
/-- **The group `χ₀ᴳ(X; Y)` of a spectrum `χ = E` over a class of representations** (T. tom Dieck,
*Transformation Groups*, p. 142): the direct limit of the groups `[S^V ∧ X, E(V) ∧ Y]⁰_G`,
`V ∈ 𝒜`. -/
abbrev Classes : Type (max v u₁ u u₂) := E.toHomotopySpectrum.ClassesOver 𝒜 X Y

variable (E) in
/-- The class of the homeomorphism `E(V) → E'(V)`, `V ∈ 𝒜`, where `E'` is the extension of the
spectrum `E` to all representations. -/
def toExtend (hV : V ∈ 𝒜) : HoMap (E.space V hV) (E.toHomotopySpectrum.space V) :=
  of (toGuarded (X := E.space V) hV)

variable (E) in
/-- The class of the homeomorphism `E'(V) → E(V)`, `V ∈ 𝒜`, where `E'` is the extension of the
spectrum `E` to all representations. -/
def ofExtend (hV : V ∈ 𝒜) : HoMap (E.toHomotopySpectrum.space V) (E.space V hV) :=
  of (ofGuarded (X := E.space V) hV)

theorem ofExtend_comp_toExtend (hV : V ∈ 𝒜) : E.ofExtend hV ⊚ E.toExtend hV = HoMap.id _ := rfl

theorem toExtend_comp_ofExtend (hV : V ∈ 𝒜) : E.toExtend hV ⊚ E.ofExtend hV = HoMap.id _ := rfl

/-- The structure maps of the extension are the given structure maps. -/
theorem str_comp_toExtend (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) :
    E.toHomotopySpectrum.str e ⊚ hoRight (repSphere G U) (E.toExtend hV) =
      E.toExtend hW ⊚ of (E.str hV hW ⟨e⟩) :=
  of_eq_of (f₀ := (E.extend.str ⟨e⟩).comp (mapRight (repSphere G U) (toGuarded hV)))
    (f₁ := (toGuarded hW).comp (E.str hV hW ⟨e⟩)) fun _ _ ↦ rfl

/-- The bijection `[Z, E(V) ∧ Y]⁰_G ≅ [Z, E'(V) ∧ Y]⁰_G`, `V ∈ 𝒜`, where `E'` is the extension of
the spectrum `E` to all representations; it is induced by the homeomorphism `E(V) ≅ E'(V)`. -/
def extendClasses {Z : PointedGSpace.{u₁} G} (hV : V ∈ 𝒜) :
    HoMap Z ((E.space V hV).smash Y) ≃ HoMap Z ((E.toHomotopySpectrum.space V).smash Y) where
  toFun c := hoLeft Y (E.toExtend hV) ⊚ c
  invFun c := hoLeft Y (E.ofExtend hV) ⊚ c
  left_inv c := by
    change hoLeft Y (E.ofExtend hV) ⊚ hoLeft Y (E.toExtend hV) ⊚ c = c
    rw [← comp_assoc, ← hoLeft_comp, ofExtend_comp_toExtend, hoLeft_id, id_comp]
  right_inv c := by
    change hoLeft Y (E.toExtend hV) ⊚ hoLeft Y (E.ofExtend hV) ⊚ c = c
    rw [← comp_assoc, ← hoLeft_comp, toExtend_comp_ofExtend, hoLeft_id, id_comp]

theorem extendClasses_apply {Z : PointedGSpace.{u₁} G} (hV : V ∈ 𝒜)
    (c : HoMap Z ((E.space V hV).smash Y)) :
    extendClasses hV c = hoLeft Y (E.toExtend hV) ⊚ c := rfl

/-- **The map** `b_{W,V} : [S^V ∧ X, E(V) ∧ Y]⁰_G → [S^W ∧ X, E(W) ∧ Y]⁰_G` of an isomorphism
`U ⊕ V ≅ W`, `V, W ∈ 𝒜` (T. tom Dieck, *Transformation Groups*, p. 141–142): suspension with `S^U`
followed by the structure map `S^U ∧ E(V) → E(W)`. -/
def bond (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    (c : HoMap (susp V X) ((E.space V hV).smash Y)) :
    HoMap (susp W X) ((E.space W hW).smash Y) :=
  hoLeft Y (of (E.str hV hW ⟨e⟩)) ⊚ assocHo (repSphere G U) (E.space V hV) Y ⊚ stabHo e c

theorem bond_extendClasses (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    (c : HoMap (susp V X) ((E.space V hV).smash Y)) :
    HomotopySpectrum.bond e (extendClasses hV c) = extendClasses hW (E.bond hV hW e c) := by
  rw [extendClasses_apply, extendClasses_apply, bond, HomotopySpectrum.bond, stabHo_comp,
    ← comp_assoc (assocHo _ _ _), assocHo_hoRight_hoLeft, comp_assoc,
    ← comp_assoc (hoLeft Y (E.toHomotopySpectrum.str e)), ← hoLeft_comp, str_comp_toExtend hV hW,
    hoLeft_comp, comp_assoc]

/-- **The element of `χ₀ᴳ(X; Y)` represented by** a class in `[S^V ∧ X, E(V) ∧ Y]⁰_G`, `V ∈ 𝒜`. -/
def rep (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V hV).smash Y)) : E.Classes X Y :=
  repOver hV (extendClasses hV c)

@[elab_as_elim]
theorem rep_induction {p : E.Classes X Y → Prop}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V hV).smash Y)),
      p (E.rep hV c)) (z) : p z := by
  induction z using repOver_induction with | _ V hV c
  obtain ⟨c, rfl⟩ := (extendClasses hV).surjective c
  exact h V hV c

/-- A class and its images under the maps `b_{W,V}` represent the same element. -/
@[simp]
theorem rep_bond (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    (c : HoMap (susp V X) ((E.space V hV).smash Y)) :
    E.rep hW (E.bond hV hW e c) = E.rep hV c := by
  rw [rep, ← bond_extendClasses, repOver_bond]
  rfl

/-- **Equality in the direct limit**: two classes represent the same element if and only if their
images under maps `b_{W,V}` and `b_{W,V'}`, `W ∈ 𝒜`, agree. -/
theorem rep_eq_rep_iff {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c : HoMap (susp V X) ((E.space V hV).smash Y)}
    {d : HoMap (susp V' X) ((E.space V' hV').smash Y)} : E.rep hV c = E.rep hV' d ↔
      ∃ (U U' W : ComplexRep G) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (e' : (U'.prod V').Iso W),
        E.bond hV hW e c = E.bond hV' hW e' d := by
  refine repOver_eq_iff.trans ?_
  refine exists_congr fun U ↦ exists_congr fun U' ↦ exists_congr fun W ↦ exists_congr fun hW ↦
    exists_congr fun e ↦ exists_congr fun e' ↦ ?_
  rw [bond_extendClasses hV hW, bond_extendClasses hV' hW, (extendClasses hW).apply_eq_iff_eq]

theorem extendClasses_zero {Z : PointedGSpace.{u₁} G} (hV : V ∈ 𝒜) :
    extendClasses hV (zero Z ((E.space V hV).smash Y)) =
      zero Z ((E.toHomotopySpectrum.space V).smash Y) := by
  rw [extendClasses_apply, comp_zero]

/-- The class of the constant map represents zero. -/
theorem rep_zero (hV : V ∈ 𝒜) :
    E.rep hV (zero (susp V X) ((E.space V hV).smash Y)) = (0 : E.Classes X Y) := by
  rw [rep, extendClasses_zero, repOver_zero]

/-- A class represents zero if and only if some map `b_{W,V}`, `W ∈ 𝒜`, takes it to the class of the
constant map. -/
theorem rep_eq_zero_iff {hV : V ∈ 𝒜} {c : HoMap (susp V X) ((E.space V hV).smash Y)} :
    (E.rep hV c : E.Classes X Y) = 0 ↔ ∃ (U W : ComplexRep G) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W),
      E.bond hV hW e c = zero _ _ := by
  constructor
  · intro h
    obtain ⟨U, W, hW, e, h⟩ := exists_bond_eq_zero_of_repOver h
    refine ⟨U, W, hW, e, (extendClasses hW).injective ?_⟩
    rw [← bond_extendClasses, h, extendClasses_zero]
  · rintro ⟨U, W, hW, e, h⟩
    rw [← rep_bond hV hW e, h, rep_zero]

/-- **The map** `[S^{ℂ ⊕ V} ∧ X, E(ℂ ⊕ V) ∧ Y]⁰_G → χ₀ᴳ(X; Y)` **is additive.** -/
theorem rep_add (hV : (line G).prod V ∈ 𝒜)
    (c d : HoMap (susp ((line G).prod V) X) ((E.space _ hV).smash Y)) :
    E.rep hV (c + d) = (E.rep hV c + E.rep hV d : E.Classes X Y) := by
  rw [rep, rep, rep, extendClasses_apply, comp_add, repOver_add]
  rfl

/-- Each two elements are represented over a common representation `ℂ ⊕ V`. -/
theorem exists_rep_eq₂ (z z' : E.Classes X Y) : ∃ (V : ComplexRep G) (hV : (line G).prod V ∈ 𝒜)
    (c c' : HoMap (susp ((line G).prod V) X) ((E.space _ hV).smash Y)),
      E.rep hV c = z ∧ E.rep hV c' = z' := by
  obtain ⟨V, hV, c, c', rfl, rfl⟩ := exists_repOver_eq₂ z z'
  obtain ⟨c, rfl⟩ := (extendClasses (E := E) (Y := Y) (line_prod_mem hV)).surjective c
  obtain ⟨c', rfl⟩ := (extendClasses (E := E) (Y := Y) (line_prod_mem hV)).surjective c'
  exact ⟨V, _, c, c', rfl, rfl⟩

/-- The homomorphism of homotopy classes `X' → X` and `Y → Y'` on representatives. -/
theorem mapHomOver_rep (α : HoMap X' X) (β : HoMap Y Y') (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((E.space V hV).smash Y)) :
    mapHomOver α β (E.rep hV c) =
      E.rep hV (hoRight (E.space V hV) β ⊚ c ⊚ hoRight (repSphere G V) α) := by
  rw [rep, rep, mapHomOver_repOver, extendClasses_apply, extendClasses_apply, comp_assoc,
    ← comp_assoc, ← comp_assoc (hoLeft Y' _), hoLeft_hoRight]

/-! ### Restriction of spectra -/

/-- The morphism from a spectrum indexed by all representations to the extension of its restriction
to the class `𝒜`: the identity over the representations of `𝒜`. -/
def _root_.TopComb.IndexedSpectrum.toOver (F : IndexedSpectrum.{v, u} G) (𝒜 : AdmissibleReps G) :
    HomotopySpectrum.Hom F.toHomotopySpectrum (F.over 𝒜).toHomotopySpectrum where
  app V := of (guardedLift (X := fun _ : V ∈ 𝒜 ↦ F.space V) fun _ ↦ .id G (F.space V).pt)
  comm {U V W} e := of_eq_of
    (f₀ := (guardedLift (X := fun _ : W ∈ 𝒜 ↦ F.space W) fun _ ↦ .id G _).comp (F.str ⟨e⟩))
    (f₁ := ((F.over 𝒜).extend.str ⟨e⟩).comp (mapRight (repSphere G U)
      (guardedLift (X := fun _ : V ∈ 𝒜 ↦ F.space V) fun _ ↦ .id G _))) fun _ _ ↦ rfl

theorem _root_.TopComb.IndexedSpectrum.toOver_app (F : IndexedSpectrum.{v, u} G) (hV : V ∈ 𝒜) :
    (F.toOver 𝒜).app V = (F.over 𝒜).toExtend hV := rfl

/-- **The groups of a restricted spectrum**: for a spectrum `F` indexed by all representations the
group of its restriction to `𝒜` is the direct limit of the groups `[S^V ∧ X, F(V) ∧ Y]⁰_G`,
`V ∈ 𝒜`. -/
def _root_.TopComb.IndexedSpectrum.overEquiv (F : IndexedSpectrum.{v, u} G) (𝒜 : AdmissibleReps G)
    (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    F.toHomotopySpectrum.ClassesOver 𝒜 X Y ≃+ (F.over 𝒜).Classes X Y :=
  AddEquiv.ofBijective (changeOver (F.toOver 𝒜)) (bijective_changeOver _ fun V hV ↦
    ⟨(F.over 𝒜).ofExtend hV, by rw [F.toOver_app hV]; exact ofExtend_comp_toExtend hV,
      by rw [F.toOver_app hV]; exact toExtend_comp_ofExtend hV⟩)

theorem _root_.TopComb.IndexedSpectrum.overEquiv_repOver (F : IndexedSpectrum.{v, u} G)
    (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((F.toHomotopySpectrum.space V).smash Y)) :
    F.overEquiv 𝒜 X Y (repOver hV c) = (F.over 𝒜).rep hV c := by
  rw [IndexedSpectrum.overEquiv, AddEquiv.ofBijective_apply, changeOver_repOver, F.toOver_app hV]
  rfl

theorem _root_.TopComb.IndexedSpectrum.overEquiv_mapHomOver (F : IndexedSpectrum.{v, u} G)
    (α : HoMap X' X) (β : HoMap Y Y') (z : F.toHomotopySpectrum.ClassesOver 𝒜 X Y) :
    F.overEquiv 𝒜 X' Y' (mapHomOver α β z) = mapHomOver α β (F.overEquiv 𝒜 X Y z) :=
  changeOver_mapHomOver _ α β z

end IndexedSpectrumOver

end TopComb
