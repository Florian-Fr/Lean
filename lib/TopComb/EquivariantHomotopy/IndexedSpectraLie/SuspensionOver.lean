module

public import TopComb.EquivariantHomotopy.AdmissibleStable.SuspensionMaps
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.SpectrumClassesOver

/-!
# The suspension isomorphisms of a spectrum over a class of representations

Let `𝒜` be a class of complex representations of a group `G` and `E` a spectrum. For a real
representation `A` the suspension homomorphism
`σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 143, is defined for the groups over `𝒜` (`TopComb.HomotopySpectrum.suspendOver`). It is
natural in `X`, `Y` and in the spectrum.

Proposition (6.4) states that `σ_A` is an isomorphism:

* `TopComb.HomotopySpectrum.bijective_suspendOver_of_complex`: for the complex representations `A`
  in `𝒜` with bounded orbits; compare Remark (i), p. 143.
* `TopComb.HomotopySpectrum.bijective_suspendOver`: for the real representations `A` with bounded
  orbits such that `A ⊕ A` belongs to `𝒜` (`TopComb.AdmissibleReps.MemReal`).
* `TopComb.HomotopySpectrum.bijective_suspendOver_continuous`: for a compact group `G`, for example
  a compact Lie group, the class of the continuous representations, and each continuous real
  representation `A`.

The bounded orbits are used for the homotopy inverse of the exchange
`S^A ∧ (E(V) ∧ Y) → E(V) ∧ (S^A ∧ Y)`. They are bounded if `G` is compact and acts continuously
(`TopComb.hasBoundedOrbits_of_compactSpace`).
-/

@[expose] public section

noncomputable section

open Set Topology

universe v u u' u₁ u₂

namespace TopComb

open ComplexRep AdmissibleReps PointedGSpace

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

namespace HomotopySpectrum

variable {E : HomotopySpectrum.{v, u} G} {E' : HomotopySpectrum.{v, u'} G} {𝒜 ℬ : AdmissibleReps G}
  {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G} {U V W : ComplexRep G}

/-! ### The suspension maps on representatives -/

section Rep

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction G B] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [DistribMulAction G C]

/-- Suspension with `S^A` and `S^B` is suspension with `S^C` for an isomorphism `A ⊕ B ≅ C`, on
representatives. -/
theorem suspendRep_suspendRep_eq (φ : (A × B) ≃ₗ[ℝ] C) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    hoRight (E.space V) (of (sumMap φ hφ Y)) ⊚ suspendRep A (suspendRep B c) ⊚
      hoRight (repSphere G V) (of (sumInv φ hφ X)) = suspendRep C c := by
  have h1 := exchHo_sumMap φ hφ (E.space V) Y
  have h2 := exchHo_sumMap' φ hφ (repSphere G V) X
  have h3 := of_sumMap_naturality φ hφ c
  have h4 : hoRight (repSphere G V) (of (sumMap φ hφ X)) ⊚
      hoRight (repSphere G V) (of (sumInv φ hφ X)) = HoMap.id _ := by
    rw [← hoRight_comp, of_sumMap_comp_of_sumInv, hoRight_id]
  have h5 : suspendRep C c ⊚ hoRight (repSphere G V) (of (sumMap φ hφ X)) =
      hoRight (E.space V) (of (sumMap φ hφ Y)) ⊚ suspendRep A (suspendRep B c) := by
    simp only [suspendRep, hoRight_comp, comp_assoc]
    rw [h2, ← comp_eq_comp_left h3, comp_eq_comp_left h1]
    simp only [comp_assoc]
  rw [← comp_assoc, ← h5, comp_assoc, h4, comp_id]

/-- The suspension maps are natural, on representatives. -/
theorem suspendRep_natural (α : HoMap X' X) (β : HoMap Y Y')
    (c : HoMap (susp V X) ((E.space V).smash Y)) :
    suspendRep A (hoRight (E.space V) β ⊚ c ⊚ hoRight (repSphere G V) α) =
      hoRight (E.space V) (hoRight (repSphere G A) β) ⊚ suspendRep A c ⊚
        hoRight (repSphere G V) (hoRight (repSphere G A) α) := by
  have h1 := (exchHo_hoRight_hoRight (repSphere G V) (A := repSphere G A) α).symm
  have h2 := exchHo_hoRight_hoRight (repSphere G A) (A := E.space V) β
  simp only [suspendRep, hoRight_comp, comp_assoc]
  rw [h1, comp_eq_comp_left h2]

end Rep

/-- **The inverse of the suspension map on representatives** for a complex representation `A` with
bounded orbits: a map `D` from `[S^V ∧ S^A ∧ X, E(V) ∧ S^A ∧ Y]⁰_G` to
`[S^{A ⊕ V} ∧ X, E(A ⊕ V) ∧ Y]⁰_G` such that `D σ_A` and `σ_A D` are the maps `b_{A ⊕ V, V}`. It is
induced by the structure map `S^A ∧ E(V) → E(A ⊕ V)`. -/
theorem exists_inverse_suspendRep (A : ComplexRep G) (hA : HasBoundedOrbits G A)
    (V : ComplexRep G) (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∃ D : HoMap (susp V (susp A X)) ((E.space V).smash (susp A Y)) →
        HoMap (susp (A.prod V) X) ((E.space (A.prod V)).smash Y),
      (∀ c, D (suspendRep A c) = bond (.refl _) c) ∧ (∀ c, suspendRep A (D c) = bond (.refl _) c) ∧
        D (zero _ _) = zero _ _ := by
  have : SMulCommClass G ℝ A := ⟨fun g x a ↦ smul_comm g (x : ℂ) a⟩
  obtain ⟨r, hr, hr'⟩ := exists_exchHo_inverse (G := G) A hA (E.space V) Y
  refine ⟨fun c ↦ hoLeft Y (E.str (.refl _)) ⊚ assocHo (repSphere G A) (E.space V) Y ⊚ r ⊚ c ⊚
    exchHo (repSphere G A) (repSphere G V) X ⊚ splitHo (.refl _) X, fun c ↦ ?_, fun c ↦ ?_, ?_⟩
  · rw [bond_eq]
    simp only [suspendRep, comp_assoc]
    rw [← comp_assoc (exchHo _ _ X) (exchHo _ _ X), exchHo_exchHo, id_comp, ← comp_assoc r, hr',
      id_comp]
  · have k1 := hoRight_splitHo_exchHo (.refl (A.prod V)) (repSphere G A) X
    have k2 : hoRight (repSphere G A) (exchHo (repSphere G A) (repSphere G V) X) ⊚
        hoRight (repSphere G A) (exchHo (repSphere G V) (repSphere G A) X) = HoMap.id _ := by
      rw [← hoRight_comp, exchHo_exchHo, hoRight_id]
    have k3 := exchHo_hoRight_hoLeft (repSphere G A) (B := Y) (E.str (.refl (A.prod V)))
    have k4 := exchHo_assocHo (repSphere G A) (repSphere G A) (E.space V) Y
    have k5 : hoRight (repSphere G A) (exchHo (repSphere G A) (E.space V) Y) ⊚
        hoRight (repSphere G A) r = HoMap.id _ := by
      rw [← hoRight_comp, hr, hoRight_id]
    rw [exchHo_self, comp_id] at k4
    rw [exchHo_self, id_comp] at k1
    rw [bond_eq]
    simp only [suspendRep, hoRight_comp, comp_assoc]
    rw [k1, ← comp_assoc (hoRight _ (exchHo _ _ X)), k2, id_comp, comp_eq_comp_left k3,
      comp_eq_comp_left k4, ← comp_assoc (hoRight _ (exchHo _ _ Y)), k5, id_comp]
  · simp only [zero_comp, comp_zero]

/-! ### The suspension homomorphisms -/

section Suspend

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

variable (E X Y) in
/-- The morphism of systems given by the suspension maps
`[S^V ∧ X, E(V) ∧ Y] → [S^V ∧ S^A ∧ X, E(V) ∧ S^A ∧ Y]`. -/
def suspendSystem :
    AdditiveSystem.Hom ((E.smash Y).system X) ((E.smash (susp A Y)).system (susp A X)) where
  app V (c : HoMap (susp V X) ((E.space V).smash Y)) := suspendRep A c
  app_map {_ V _} e (c : HoMap (susp V X) ((E.space V).smash Y)) :=
    ((congrArg (suspendRep A) (str_comp_stabHo e c)).trans (suspendRep_bond A e c)).trans
      (str_comp_stabHo e (suspendRep A c)).symm
  app_add V (c d : HoMap (susp ((line G).prod V) X) ((E.space _).smash Y)) :=
    (congrArg (exchHo _ _ _ ⊚ ·) (hoRight_add_comp_exchHo A c d)).trans (comp_add _ _ _)

/-- **The suspension homomorphism** `σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` over a class of
representations (T. tom Dieck, *Transformation Groups*, p. 143). -/
def suspendOver : E.ClassesOver 𝒜 X Y →+ E.ClassesOver 𝒜 (susp A X) (susp A Y) :=
  (suspendSystem E X Y A).lim 𝒜

@[simp]
theorem suspendOver_repOver (hV : V ∈ 𝒜) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    suspendOver A (repOver hV c : E.ClassesOver 𝒜 X Y) = repOver hV (suspendRep A c) :=
  AdditiveSystem.Hom.lim_clsOver (suspendSystem E X Y A) hV c

/-- **Naturality of the suspension homomorphisms.** -/
theorem suspendOver_mapHomOver (α : HoMap X' X) (β : HoMap Y Y') (z : E.ClassesOver 𝒜 X Y) :
    suspendOver A (mapHomOver α β z) =
      mapHomOver (hoRight (repSphere G A) α) (hoRight (repSphere G A) β) (suspendOver A z) := by
  induction z using repOver_induction with | _ V hV c
  rw [mapHomOver_repOver, suspendOver_repOver, suspendOver_repOver, mapHomOver_repOver,
    suspendRep_natural]

/-- The suspension homomorphisms are natural in the spectrum. -/
theorem suspendOver_changeOver (φ : Hom E E') (z : E.ClassesOver 𝒜 X Y) :
    suspendOver A (changeOver φ z) = changeOver φ (suspendOver A z) := by
  induction z using repOver_induction with | _ V hV c
  have h := exchHo_hoRight_hoLeft (repSphere G A) (B := Y) (φ.app V)
  rw [changeOver_repOver, suspendOver_repOver, suspendOver_repOver, changeOver_repOver, suspendRep,
    suspendRep, hoRight_comp]
  simp only [comp_assoc]
  rw [comp_eq_comp_left h]

theorem inclusionOver_suspendOver (h : 𝒜 ≤ ℬ) (z : E.ClassesOver 𝒜 X Y) :
    inclusionOver h (suspendOver A z) = suspendOver A (inclusionOver h z) :=
  AdditiveSystem.inclusion_lim (suspendSystem E X Y A) h z

theorem topEquivOver_suspendOver (z : E.ClassesOver ⊤ X Y) :
    topEquivOver (suspendOver A z) = suspend A (topEquivOver z) := by
  induction z using repOver_induction with | _ V hV c
  rw [suspendOver_repOver, topEquivOver_repOver, topEquivOver_repOver, suspend_rep]

variable {A}

/-- The suspension homomorphism of a sum of representations. -/
theorem suspendOver_suspendOver {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction G B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] [DistribMulAction G C] (φ : (A × B) ≃ₗ[ℝ] C)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (z : E.ClassesOver 𝒜 X Y) :
    mapHomOver (of (sumInv φ hφ X)) (of (sumMap φ hφ Y)) (suspendOver A (suspendOver B z)) =
      suspendOver C z := by
  induction z using repOver_induction with | _ V hV c
  rw [suspendOver_repOver, suspendOver_repOver, suspendOver_repOver, mapHomOver_repOver,
    suspendRep_suspendRep_eq]

end Suspend

/-! ### The suspension isomorphisms -/

/-- **Proposition (6.4) for complex representations** of T. tom Dieck, *Transformation Groups*,
p. 143, over a class `𝒜`: for a representation `A ∈ 𝒜` with bounded orbits the suspension
homomorphism is bijective. -/
theorem bijective_suspendOver_of_complex {A : ComplexRep G} (hA : A ∈ 𝒜)
    (hb : HasBoundedOrbits G A) : Function.Bijective
      (suspendOver A : E.ClassesOver 𝒜 X Y →+ E.ClassesOver 𝒜 (susp A X) (susp A Y)) := by
  choose D h1 h2 h0 using fun V ↦ exists_inverse_suspendRep (E := E) A hb V X Y
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    induction z using repOver_induction with | _ V hV c
    rw [suspendOver_repOver] at hz
    obtain ⟨U, W, hW, e, h⟩ := exists_bond_eq_zero_of_repOver hz
    rw [← suspendRep_bond] at h
    rw [← repOver_bond hW e c, ← repOver_bond (prod_mem hA hW) (.refl (A.prod W)) (bond e c), ← h1,
      h, h0, repOver_zero]
  · intro z
    induction z using repOver_induction with | _ V hV c
    exact ⟨repOver (prod_mem hA hV) (D V c), by rw [suspendOver_repOver, h2, repOver_bond]⟩

section Real

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

/-- **Proposition (6.4)** of T. tom Dieck, *Transformation Groups*, p. 143, over a class `𝒜`: let
`A` be a real representation with bounded orbits such that `A ⊕ A` is as a real representation
isomorphic to a complex representation in `𝒜`. Then the suspension homomorphism `σ_A` is an
isomorphism. As in the book, the composite `σ_A σ_A` is identified with `σ_{A ⊕ A}`. -/
theorem bijective_suspendOver (hA : MemReal 𝒜 A) (hb : HasBoundedOrbits G A) : Function.Bijective
    (suspendOver A : E.ClassesOver 𝒜 X Y →+ E.ClassesOver 𝒜 (susp A X) (susp A Y)) := by
  obtain ⟨B, hB, k, hk⟩ := hA
  have hB' : HasBoundedOrbits G B := fun b ↦ by
    obtain ⟨p, rfl⟩ := k.surjective b
    obtain ⟨C, hC⟩ := hb.prod hb p
    refine ⟨‖(k.toContinuousLinearEquiv : (A × A) →L[ℝ] B)‖ * C, ?_⟩
    rintro _ ⟨g, rfl⟩
    change ‖g • k p‖ ≤ _
    rw [← hk]
    exact ((k.toContinuousLinearEquiv : (A × A) →L[ℝ] B).le_opNorm (g • p)).trans
      (mul_le_mul_of_nonneg_left (hC ⟨g, rfl⟩) (norm_nonneg _))
  have h : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G), Function.Bijective
      fun z : E.ClassesOver 𝒜 X Y ↦ suspendOver A (suspendOver A z) := fun X Y ↦ by
    have h1 : ((mapHomOver (of (sumInv k hk X)) (of (sumMap k hk Y)) :
        E.ClassesOver 𝒜 (susp A (susp A X)) (susp A (susp A Y)) →+ _) ∘
          fun z : E.ClassesOver 𝒜 X Y ↦ suspendOver A (suspendOver A z)) = suspendOver B :=
      funext fun z ↦ suspendOver_suspendOver k hk z
    refine (Function.Bijective.of_comp_iff' (Function.bijective_iff_has_inverse.2
      ⟨mapHomOver (of (sumMap k hk X)) (of (sumInv k hk Y)), fun z ↦ ?_, fun z ↦ ?_⟩) _).1
        (h1 ▸ bijective_suspendOver_of_complex hB hB')
    · rw [mapHomOver_mapHomOver, of_sumInv_comp_of_sumMap, of_sumInv_comp_of_sumMap, mapHomOver_id]
    · rw [mapHomOver_mapHomOver, of_sumMap_comp_of_sumInv, of_sumMap_comp_of_sumInv, mapHomOver_id]
  have hi : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G), Function.Injective
      (suspendOver A : E.ClassesOver 𝒜 X Y →+ E.ClassesOver 𝒜 (susp A X) (susp A Y)) :=
    fun X Y z z' hz ↦ (h X Y).1 (congrArg (suspendOver A) hz)
  refine ⟨hi X Y, fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := (h X Y).2 (suspendOver A z)
  exact ⟨w, hi _ _ hw⟩

/-- **Proposition (6.4) for compact groups**, for example for compact Lie groups: over the
continuous representations the suspension homomorphism `σ_A` is an isomorphism for each continuous
real representation `A`. -/
theorem bijective_suspendOver_continuous [TopologicalSpace G] [CompactSpace G]
    [SMulCommClass G ℝ A] [ContinuousSMul G A] : Function.Bijective (suspendOver A :
      E.ClassesOver (continuous G) X Y →+ E.ClassesOver (continuous G) (susp A X) (susp A Y)) :=
  bijective_suspendOver A memReal_continuous (hasBoundedOrbits_of_compactSpace G A)

end Real

end HomotopySpectrum

namespace IndexedSpectrumOver

open HomotopySpectrum

variable {𝒜 : AdmissibleReps G} {E : IndexedSpectrumOver.{v, u} 𝒜} {X : PointedGSpace.{u₁} G}
  {Y : PointedGSpace.{u₂} G} {V : ComplexRep G}

/-- **The suspension homomorphism on representatives** (T. tom Dieck, *Transformation Groups*,
p. 143): the class `c` in `[S^V ∧ X, E(V) ∧ Y]⁰_G` is sent to the class of the composite of
`S^A ∧ c` with the exchanges `S^V ∧ S^A ∧ X → S^A ∧ S^V ∧ X` and
`S^A ∧ E(V) ∧ Y → E(V) ∧ S^A ∧ Y`. -/
theorem suspendOver_rep (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (hV : V ∈ 𝒜)
    (c : HoMap (susp V X) ((E.space V hV).smash Y)) :
    suspendOver A (E.rep hV c) = E.rep hV (exchHo (repSphere G A) (E.space V hV) Y ⊚
      hoRight (repSphere G A) c ⊚ exchHo (repSphere G V) (repSphere G A) X) := by
  have h := exchHo_hoRight_hoLeft (repSphere G A) (B := Y) (E.toExtend hV)
  rw [rep, rep, suspendOver_repOver, HomotopySpectrum.suspendRep, extendClasses_apply,
    extendClasses_apply, hoRight_comp]
  simp only [comp_assoc]
  rw [comp_eq_comp_left h]

end IndexedSpectrumOver

end TopComb
