module

public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres

/-!
# Relations between the canonical maps of smash products

This file contains the homotopy classes of the canonical maps `S ∧ (A ∧ B) → (S ∧ A) ∧ B`
(`TopComb.PointedGSpace.assocHo`) and `S ∧ (A ∧ B) → A ∧ (S ∧ B)` (`TopComb.PointedGSpace.exchHo`),
for locally compact pointed `G`-spaces `S`, their naturality, and the relations between them and the
identifications `S^U ∧ S^V ∧ X ≅ S^W ∧ X` of an isomorphism `U ⊕ V ≅ W`.

For a complex representation `A` the exchange `S^A ∧ S^A ∧ X → S^A ∧ S^A ∧ X` is homotopic to the
identity (`TopComb.PointedGSpace.exchHo_self`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

universe v u u₁ u₂ u₃ u₄ u₅

namespace TopComb

namespace PointedGSpace

open ComplexRep

variable {G : Type v} [Group G]


open scoped HoMap

open HoMap

/-! ### The classes and their naturality -/

section Classes

variable (S : PointedGSpace.{u₁} G) [LocallyCompactSpace S] (S' : PointedGSpace.{u₄} G)
  [LocallyCompactSpace S']

/-- The class of `S ∧ (A ∧ B) → (S ∧ A) ∧ B`. -/
def assocHo (A : PointedGSpace.{u₂} G) (B : PointedGSpace.{u₃} G) :
    HoMap (S.smash (A.smash B)) ((S.smash A).smash B) := of (assocLeft S A B)

/-- The class of the exchange `S ∧ (A ∧ B) → A ∧ (S ∧ B)`. -/
def exchHo (A : PointedGSpace.{u₂} G) (B : PointedGSpace.{u₃} G) :
    HoMap (S.smash (A.smash B)) (A.smash (S.smash B)) := of (exchange S A B)

theorem of_eq_of₂ {S : PointedGSpace.{u₁} G} {A : PointedGSpace.{u₂} G} {B : PointedGSpace.{u₃} G}
    {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (S.smash (A.smash B)) T (S.smash (A.smash B)).pt T.pt}
    (h : ∀ s a b, f₀.1 (smk s (smk a b)) = f₁.1 (smk s (smk a b))) : of f₀ = of f₁ :=
  congrArg of (hom_ext₂ h)

theorem of_eq_of₃ {S : PointedGSpace.{u₁} G} {S' : PointedGSpace.{u₄} G}
    {A : PointedGSpace.{u₂} G} {B : PointedGSpace.{u₃} G} {T : PointedGSpace.{u} G}
    {f₀ f₁ : PointedEquivariantMap G (S.smash (S'.smash (A.smash B))) T
      (S.smash (S'.smash (A.smash B))).pt T.pt}
    (h : ∀ s s' a b, f₀.1 (smk s (smk s' (smk a b))) = f₁.1 (smk s (smk s' (smk a b)))) :
    of f₀ = of f₁ :=
  congrArg of (hom_ext₃ h)

variable {A : PointedGSpace.{u₂} G} {A' : PointedGSpace.{u₃} G} {B : PointedGSpace.{u₅} G}
  {B' : PointedGSpace.{u} G}

theorem assocHo_hoRight_hoRight (d : HoMap B B') : assocHo S A B' ⊚ hoRight S (hoRight A d) =
    hoRight (S.smash A) d ⊚ assocHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (assocLeft S A B').comp (mapRight S (mapRight A f)))
      (f₁ := (mapRight (S.smash A) f).comp (assocLeft S A B)) fun _ _ _ ↦ rfl

theorem assocHo_hoRight_hoLeft (d : HoMap A A') : assocHo S A' B ⊚ hoRight S (hoLeft B d) =
    hoLeft B (hoRight S d) ⊚ assocHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (assocLeft S A' B).comp (mapRight S (mapLeft B f)))
      (f₁ := (mapLeft B (mapRight S f)).comp (assocLeft S A B)) fun _ _ _ ↦ rfl

variable {S S'} in
theorem assocHo_hoLeft (d : HoMap S S') : assocHo S' A B ⊚ hoLeft (A.smash B) d =
    hoLeft B (hoLeft A d) ⊚ assocHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (assocLeft S' A B).comp (mapLeft (A.smash B) f))
      (f₁ := (mapLeft B (mapLeft A f)).comp (assocLeft S A B)) fun _ _ _ ↦ rfl

theorem exchHo_hoRight_hoRight (d : HoMap B B') : exchHo S A B' ⊚ hoRight S (hoRight A d) =
    hoRight A (hoRight S d) ⊚ exchHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (exchange S A B').comp (mapRight S (mapRight A f)))
      (f₁ := (mapRight A (mapRight S f)).comp (exchange S A B)) fun _ _ _ ↦ rfl

theorem exchHo_hoRight_hoLeft (d : HoMap A A') : exchHo S A' B ⊚ hoRight S (hoLeft B d) =
    hoLeft (S.smash B) d ⊚ exchHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (exchange S A' B).comp (mapRight S (mapLeft B f)))
      (f₁ := (mapLeft (S.smash B) f).comp (exchange S A B)) fun _ _ _ ↦ rfl

variable {S S'} in
theorem exchHo_hoLeft (d : HoMap S S') : exchHo S' A B ⊚ hoLeft (A.smash B) d =
    hoRight A (hoLeft B d) ⊚ exchHo S A B := by
  induction d using Quotient.inductionOn with
  | h f =>
    exact of_eq_of₂ (f₀ := (exchange S' A B).comp (mapLeft (A.smash B) f))
      (f₁ := (mapRight A (mapLeft B f)).comp (exchange S A B)) fun _ _ _ ↦ rfl

variable (B) in
/-- The exchange of two locally compact spaces is an involution. -/
@[simp]
theorem exchHo_exchHo : exchHo S' S B ⊚ exchHo S S' B = HoMap.id _ :=
  of_eq_of₂ (f₀ := (exchange S' S B).comp (exchange S S' B)) (f₁ := .id G _) fun _ _ _ ↦ rfl

variable (A B) in
/-- The exchange of `S` with `S' ∧ A` is the composite of the exchanges with `S'` and with `A`. -/
theorem exchHo_assocHo : exchHo S (S'.smash A) B ⊚ hoRight S (assocHo S' A B) ⊚
    exchHo S' S (A.smash B) = assocHo S' A (S.smash B) ⊚ hoRight S' (exchHo S A B) :=
  of_eq_of₃ (f₀ := (exchange S (S'.smash A) B).comp ((mapRight S (assocLeft S' A B)).comp
    (exchange S' S (A.smash B)))) (f₁ := (assocLeft S' A (S.smash B)).comp
      (mapRight S' (exchange S A B))) fun _ _ _ _ ↦ rfl

end Classes

/-! ### Relations with the sums of representations -/

section Sums

variable {U V W A : ComplexRep G} (e : (U.prod V).Iso W)

/-- The map `S^U ∧ S^V ∧ E ∧ Y → (S^U ∧ S^V ∧ E) ∧ Y` is compatible with the identification
`S^U ∧ S^V ≅ S^W`. -/
theorem assocHo_joinHo (E : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    assocHo (repSphere G W) E Y ⊚ joinHo e (E.smash Y) =
      hoLeft Y (joinHo e E) ⊚ assocHo (repSphere G U) (susp V E) Y ⊚
        hoRight (repSphere G U) (assocHo (repSphere G V) E Y) := by
  refine of_eq_of₃ (f₀ := (assocLeft (repSphere G W) E Y).comp
    (sumMap (U := U) (V := V) e.real e.map_smul (E.smash Y)))
    (f₁ := (mapLeft Y (sumMap (U := U) (V := V) e.real e.map_smul E)).comp
      ((assocLeft (repSphere G U) (susp V E) Y).comp
        (mapRight (repSphere G U) (assocLeft (repSphere G V) E Y)))) fun u v a y ↦ ?_
  refine (congrArg (assocLeft (repSphere G W) E Y).1
    (sumMap_smk (U := U) (V := V) e.real e.map_smul (E.smash Y) u v (smk a y))).trans ?_
  exact congrArg (fun z : susp W E ↦ smk z y)
    (sumMap_smk (U := U) (V := V) e.real e.map_smul E u v a).symm

/-- The exchange of a space with `S^W` is the composite of the exchanges with `S^V` and `S^U`. -/
theorem exchHo_joinHo (S : PointedGSpace.{u₁} G) (X : PointedGSpace.{u₂} G) :
    exchHo (repSphere G W) S X ⊚ joinHo e (S.smash X) =
      hoRight S (joinHo e X) ⊚ exchHo (repSphere G U) S (susp V X) ⊚
        hoRight (repSphere G U) (exchHo (repSphere G V) S X) := by
  refine of_eq_of₃ (f₀ := (exchange (repSphere G W) S X).comp
    (sumMap (U := U) (V := V) e.real e.map_smul (S.smash X)))
    (f₁ := (mapRight S (sumMap (U := U) (V := V) e.real e.map_smul X)).comp
      ((exchange (repSphere G U) S (susp V X)).comp
        (mapRight (repSphere G U) (exchange (repSphere G V) S X)))) fun u v s x ↦ ?_
  refine (congrArg (exchange (repSphere G W) S X).1
    (sumMap_smk (U := U) (V := V) e.real e.map_smul (S.smash X) u v (smk s x))).trans ?_
  exact congrArg (smk (B := susp W X) s)
    (sumMap_smk (U := U) (V := V) e.real e.map_smul X u v x).symm

theorem hoRight_splitHo_exchHo (S : PointedGSpace.{u₁} G) (X : PointedGSpace.{u₂} G) :
    hoRight S (splitHo e X) ⊚ exchHo (repSphere G W) S X =
      exchHo (repSphere G U) S (susp V X) ⊚
        hoRight (repSphere G U) (exchHo (repSphere G V) S X) ⊚ splitHo e (S.smash X) := by
  have h := congrArg (fun d ↦ hoRight S (splitHo e X) ⊚ d ⊚ splitHo e (S.smash X))
    (exchHo_joinHo e S X)
  simp only [comp_assoc, joinHo_splitHo, comp_id] at h
  rw [h, ← comp_assoc (hoRight S (splitHo e X)), ← hoRight_comp, splitHo_joinHo, hoRight_id,
    id_comp]

/-- **The exchange of `S^A ∧ S^A`**, for a complex representation `A`, is homotopic to the
identity. -/
theorem exchHo_self (X : PointedGSpace.{u} G) :
    exchHo (repSphere G A) (repSphere G A) X = HoMap.id _ := by
  let e : (A.prod A).Iso (A.prod A) := .refl _
  have h : joinHo e X ⊚ exchHo (repSphere G A) (repSphere G A) X = joinHo (.swap A A) X := by
    refine of_eq_of₂ (f₀ := (sumMap (U := A) (V := A) e.real e.map_smul X).comp
      (exchange (repSphere G A) (repSphere G A) X)) (f₁ := sumMap (U := A) (V := A)
        (Iso.swap A A).real (Iso.swap A A).map_smul X) fun a a' x ↦ ?_
    refine (sumMap_smk (U := A) (V := A) e.real e.map_smul X a' a x).trans
      (Eq.trans ?_ (sumMap_smk (U := A) (V := A) _ _ X a a' x).symm)
    refine congrArg (fun w : OnePoint (A.prod A) ↦ smk (A := repSphere G (A.prod A)) w x) ?_
    induction a using OnePoint.rec with
    | infty => induction a' using OnePoint.rec with
      | infty => rfl
      | coe a' => rfl
    | coe a => induction a' using OnePoint.rec with
      | infty => rfl
      | coe a' => rfl
  rw [← id_comp (exchHo _ _ X), ← splitHo_joinHo e X, comp_assoc, h, joinHo_eq _ e, splitHo_joinHo]

end Sums

end PointedGSpace

end TopComb
