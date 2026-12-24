module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SpaceRings
public import TopComb.EquivariantHomotopy.CohomotopyProducts.SuspendedDiagonals

/-!
# The diagonal maps of pairs of `G`-spaces

For a pair `(X, A)` of `G`-spaces the diagonal of `X` defines maps `C → X⁺ ∧ C`, where `C` is the
mapping cone `C(A⁺ → X⁺)` or the quotient `X/A`. They define the products
`h(X, A) × ω(X) → h(X, A)` of an equivariant theory with the stable cohomotopy of `X`. The maps
`X/(A ∪ B) → X/A ∧ X/B` define the relative products
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193).

* `GTopPair.coneDiagonal`, `GTopPair.quotDiagonal`: the maps for the mapping cone and the quotient.
* `GTopPair.subDiagonal`: the map `A⁺ → X⁺ ∧ A⁺`.
* `DiagonalMap.suspend`: the suspension of a diagonal map.
* `quotientDiagonal`: the map `X/(A ∪ B) → X/A ∧ X/B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G]

namespace DiagonalMap

variable {K K' Y : PointedGSpace.{u} G}

/-- **The suspension** `S^D ∧ Y → K ∧ (S^D ∧ Y)` of a diagonal map `Y → K ∧ Y`. -/
def suspend (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [DistribMulAction G D] (Δ : DiagonalMap K Y) : DiagonalMap K ((suspension D).obj Y) where
  toMap := suspendSmash D Y.smul_pt Δ.toMap
  exists_eq z := by
    induction z using Smash.mk_induction with
    | h d y =>
      rcases Δ.exists_eq y with rfl | ⟨k, hk, h⟩
      · exact .inl (Smash.mk_right d)
      · exact .inr ⟨k, hk, suspendSmash_mk Y.smul_pt h d⟩

/-- Two diagonal maps `Y → K ∧ Y` and `Y' → K ∧ Y'` are compatible with a map `β : Y → Y'` and a
map `α : K → K'`. -/
def Compatible (Δ : DiagonalMap K Y) {Y' : PointedGSpace.{u} G} (Δ' : DiagonalMap K' Y')
    (α : K ⟶ K') (β : Y ⟶ Y') : Prop :=
  ∀ y, ∃ k, Δ.toMap.1 y = Smash.mk k y ∧
    Δ'.toMap.1 ((map β).1 y) = Smash.mk ((map α).1 k) ((map β).1 y)

end DiagonalMap

section Pairs

variable [TopologicalSpace G]

namespace GTopPair

variable (P : GTopPair G) {Q : GTopPair G}

/-- The map `C(A⁺ → X⁺) → X⁺ ∧ C(A⁺ → X⁺)`, `x ↦ x ∧ x` and `[a, t] ↦ a ∧ [a, t]`. -/
def coneDiagonalMap : SmashMap (addBasepoint P.carrier) P.coneSpace P.coneSpace :=
  MappingCone.desc (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt (map P.plusIncl)
    (fun a t ↦ Smash.mk ((map P.plusIncl).1 a) (conePoint P.plusIncl a t))
    (fun x ↦ Smash.mk x ((map (coneIncl P.plusIncl)).1 x))
    (fun a ↦ (congrArg (Smash.mk _) (conePoint_zero _ a)).trans
      ((Smash.mk_right _).trans (Smash.mk_left _).symm))
    (fun _ ↦ (congrArg (fun x ↦ Smash.mk x _) (map P.plusIncl).2).trans
      ((Smash.mk_left _).trans (Smash.mk_left _).symm))
    (fun a ↦ congrArg (Smash.mk _) (conePoint_one _ a))
    (Collapse.continuous_mk.comp (((map P.plusIncl).1.continuous.comp continuous_fst).prodMk
      (continuous_conePoint _)))
    (Collapse.continuous_mk.comp (continuous_id.prodMk (map (coneIncl P.plusIncl)).1.continuous))
    (fun g a t ↦ congrArg (fun x ↦ Smash.mk x (conePoint P.plusIncl (g • a) t))
      ((map P.plusIncl).1.map_smul g a))
    (fun g x ↦ congrArg (Smash.mk (g • x)) ((map (coneIncl P.plusIncl)).1.map_smul g x))
    (Smash.mk_left _)

/-- **The diagonal map of the mapping cone** of a pair `(X, A)`: the map
`C(A⁺ → X⁺) → X⁺ ∧ C(A⁺ → X⁺)`, `x ↦ x ∧ x` and `[a, t] ↦ a ∧ [a, t]`. -/
def coneDiagonal : DiagonalMap (addBasepoint P.carrier) P.coneSpace where
  toMap := P.coneDiagonalMap
  exists_eq z := by
    refine MappingCone.induction (hx₀ := (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt)
      (f := map P.plusIncl) (p := fun z ↦ z = P.coneSpace.pt ∨ ∃ k,
        k ≠ (addBasepoint P.carrier : PointedGSpace.{u} G).pt ∧
          P.coneDiagonalMap.1 z = Smash.mk k z) ?_ ?_ z
    · rintro (a | a) t
      · exact .inr ⟨Sum.inl a.1, Sum.inl_ne_inr, rfl⟩
      · exact .inl (conePoint_pt P.plusIncl t)
    · rintro (x | x)
      · exact .inr ⟨Sum.inl x, Sum.inl_ne_inr, rfl⟩
      · exact .inl (map (coneIncl P.plusIncl)).2

theorem coneDiagonal_conePoint (a : AddBasepoint P.sub) (t : unitInterval) :
    P.coneDiagonal.toMap.1 (conePoint P.plusIncl a t) =
      Smash.mk ((map P.plusIncl).1 a) (conePoint P.plusIncl a t) := rfl

theorem coneDiagonal_coneIncl (x : AddBasepoint P.carrier) :
    P.coneDiagonal.toMap.1 ((map (coneIncl P.plusIncl)).1 x) =
      Smash.mk x ((map (coneIncl P.plusIncl)).1 x) := rfl

/-- **The diagonal map of the quotient** of a pair `(X, A)`: the map `X/A → X⁺ ∧ X/A`,
`[x] ↦ x ∧ [x]`. -/
def quotDiagonal : DiagonalMap (addBasepoint P.carrier) P.quotSpace where
  toMap := ⟨Collapse.descendEquivariant (E := P.sub) (y₀ := Smash.base)
    ⟨⟨fun x ↦ (Smash.mk (Sum.inl x) (Collapse.mk P.sub x) :
        Smash (addBasepoint P.carrier : PointedGSpace.{u} G).smul_pt P.quotSpace.smul_pt),
      Collapse.continuous_mk.comp (continuous_inl.prodMk Collapse.continuous_mk)⟩,
        fun _ _ ↦ rfl⟩ Smash.smul_base fun x hx ↦
          (congrArg (Smash.mk _) (Collapse.mk_of_mem hx)).trans (Smash.mk_right _), rfl⟩
  exists_eq z := by
    induction z using Collapse.induction with
    | hmk x => exact .inr ⟨Sum.inl x, Sum.inl_ne_inr, rfl⟩
    | hpt => exact .inl rfl

theorem quotDiagonal_mk (x : P.carrier) :
    P.quotDiagonal.toMap.1 (Collapse.mk P.sub x) = Smash.mk (Sum.inl x) (Collapse.mk P.sub x) := rfl

/-- **The map** `A⁺ → X⁺ ∧ A⁺`, `a ↦ a ∧ a`, of a pair `(X, A)`. -/
def subDiagonal : DiagonalMap (addBasepoint P.carrier)
    (addBasepoint P.sub : PointedGSpace.{u} G) :=
  .ofHom P.plusIncl fun a ha ↦ by
    rcases a with a | a
    exacts [(Sum.inl_ne_inr ha).elim, rfl]

variable {P}

theorem coneDiagonal_compatible (f : P ⟶ Q) :
    P.coneDiagonal.Compatible Q.coneDiagonal (plusHom f.toMap) (coneSpaceMap f) := fun z ↦ by
  refine MappingCone.induction (hx₀ := (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt)
    (f := map P.plusIncl) (p := fun z ↦ ∃ k, P.coneDiagonal.toMap.1 z = Smash.mk k z ∧
      Q.coneDiagonal.toMap.1 ((map (coneSpaceMap f)).1 z) =
        Smash.mk ((map (plusHom f.toMap)).1 k) ((map (coneSpaceMap f)).1 z)) ?_ ?_ z
  · exact fun a t ↦ ⟨_, rfl, by rcases a with a | a <;> rfl⟩
  · exact fun x ↦ ⟨x, rfl, rfl⟩

theorem quotDiagonal_compatible (f : P ⟶ Q) :
    P.quotDiagonal.Compatible Q.quotDiagonal (plusHom f.toMap) (quotSpaceMap f) := fun z ↦ by
  induction z using Collapse.induction with
  | hmk x => exact ⟨Sum.inl x, rfl, rfl⟩
  | hpt => exact ⟨Sum.inr (), (Smash.mk_left _).symm, (Smash.mk_left _).symm⟩

variable (P)

theorem coneToQuot_compatible :
    P.coneDiagonal.Compatible P.quotDiagonal (𝟙 _) P.coneToQuot := fun z ↦ by
  refine MappingCone.induction (hx₀ := (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt)
    (f := map P.plusIncl) (p := fun z ↦ ∃ k, P.coneDiagonal.toMap.1 z = Smash.mk k z ∧
      P.quotDiagonal.toMap.1 ((map P.coneToQuot).1 z) =
        Smash.mk ((map (𝟙 (addBasepoint P.carrier : PointedGSpace.{u} G))).1 k)
          ((map P.coneToQuot).1 z)) ?_ ?_ z
  · exact fun a t ↦ ⟨_, rfl, (Smash.mk_right _).symm⟩
  · rintro (x | x)
    · exact ⟨Sum.inl x, rfl, rfl⟩
    · exact ⟨Sum.inr x, rfl, (Smash.mk_left _).symm⟩

/-- The inclusion `X⁺ → C(A⁺ → X⁺)` is compatible with the diagonal maps. -/
theorem coneIncl_compatible :
    (DiagonalMap.self (addBasepoint P.carrier)).Compatible P.coneDiagonal (𝟙 _)
      (coneIncl P.plusIncl) := fun x ↦ ⟨x, rfl, rfl⟩

/-- The inclusion `A⁺ → X⁺` is compatible with the diagonal maps. -/
theorem plusIncl_compatible :
    P.subDiagonal.Compatible (DiagonalMap.self (addBasepoint P.carrier)) (𝟙 _) P.plusIncl :=
  fun a ↦ ⟨(map P.plusIncl).1 a, rfl, rfl⟩

/-- The diagonal of `A⁺` and the map `A⁺ → X⁺ ∧ A⁺`. -/
theorem subDiagonal_compatible :
    (DiagonalMap.self (addBasepoint P.sub)).Compatible P.subDiagonal P.plusIncl (𝟙 _) :=
  fun a ↦ ⟨a, rfl, rfl⟩

/-- The map `C(A⁺ → X⁺) → S¹ ∧ A⁺` is compatible with the diagonal maps. -/
theorem coneToLine_compatible : P.coneDiagonal.Compatible (P.subDiagonal.suspend (TrivialRep G 1))
    (𝟙 _) (coneToLine P.plusIncl) := fun z ↦ by
  refine MappingCone.induction (hx₀ := (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt)
    (f := map P.plusIncl) (p := fun z ↦ ∃ k, P.coneDiagonal.toMap.1 z = Smash.mk k z ∧
      (P.subDiagonal.suspend (TrivialRep G 1)).toMap.1 ((map (coneToLine P.plusIncl)).1 z) =
        Smash.mk ((map (𝟙 (addBasepoint P.carrier : PointedGSpace.{u} G))).1 k)
          ((map (coneToLine P.plusIncl)).1 z)) ?_ ?_ z
  · exact fun a t ↦ ⟨_, rfl, suspendSmash_mk (θ := P.subDiagonal.toMap) _ (y := a) rfl _⟩
  · exact fun x ↦ ⟨x, rfl, (P.subDiagonal.suspend (TrivialRep G 1)).toMap.2.trans
      (Smash.mk_right _).symm⟩

end GTopPair

/-! ### Relative products -/

section Quotients

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (A B E : SubMulAction G X)

/-- The quotient `X/A` as a pointed `G`-space. -/
abbrev quotientSpace : PointedGSpace.{u} G := (⟨X, A⟩ : GTopPair G).quotSpace

variable {A B E}

/-- **The map** `X/E → X/A ∧ X/B`, `[x] ↦ [x] ∧ [x]`, for `G`-subspaces with `E ⊆ A ∪ B`. For
`E = A ∪ B` it defines the relative products. -/
def quotientDiagonal (h : (E : Set X) ⊆ A ∪ B) :
    SmashMap (quotientSpace A) (quotientSpace E) (quotientSpace B) :=
  ⟨Collapse.descendEquivariant (E := E) (y₀ := Smash.base)
    ⟨⟨fun x ↦ (Smash.mk (Collapse.mk A x) (Collapse.mk B x) :
        Smash (quotientSpace A).smul_pt (quotientSpace B).smul_pt),
      Collapse.continuous_mk.comp (Collapse.continuous_mk.prodMk Collapse.continuous_mk)⟩,
        fun _ _ ↦ rfl⟩ Smash.smul_base fun x hx ↦ by
          rcases h hx with hx | hx
          · exact (congrArg (fun z ↦ Smash.mk z _) (Collapse.mk_of_mem hx)).trans (Smash.mk_left _)
          · exact (congrArg (Smash.mk _) (Collapse.mk_of_mem hx)).trans (Smash.mk_right _), rfl⟩

theorem quotientDiagonal_mk (h : (E : Set X) ⊆ A ∪ B) (x : X) :
    (quotientDiagonal h).1 (Collapse.mk E x) = Smash.mk (Collapse.mk A x) (Collapse.mk B x) := rfl

end Quotients

end Pairs

end TopComb
