module

public import TopComb.EquivariantHomotopy.TorusRigidity
public import TopComb.GroupTheory.ExteriorContinuous
import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# The dimension homomorphism on the real representation ring

For tom Dieck II(5.16), II(10.9) and III(5.15)–(5.16). Haar integration over
closed subgroups proves additivity. Over a compact connected abelian group,
the dimension homomorphism is injective. The target here consists of integer
functions on the closed subgroups.
-/

@[expose] public section

noncomputable section

namespace TopComb.ContinuousDimensions

open TauCeti Module MeasureTheory CategoryTheory Limits

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Rank of the subspace of invariant vectors in a continuous representation. -/
def rank (V : ContFDRep ℝ G) (H : Subgroup G) : ℕ :=
  finrank ℝ (Representation.invariants (V.obj.ρ.comp H.subtype))

/-- Put the matrix coefficient representation on a normed vector space
without changing its character or its fixed dimensions. -/
theorem exists_model (V : ContFDRep ℝ G) :
    ∃ π : ContRepresentation ℝ G (Fin (finrank ℝ V.obj.V) → ℝ), Continuous π ∧
      π.toRepresentation.character = V.obj.character ∧
      ∀ H, TorusWeights.fixedDim π H = rank V H := by
  let b := Module.finBasis ℝ V.obj.V
  let e := b.equivFun
  let π : ContRepresentation ℝ G (Fin (finrank ℝ V.obj.V) → ℝ) := .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (e.conj (V.obj.ρ g))
      map_one' := by ext; simp
      map_mul' g j := by ext; simp }
  have he (g : G) (v : V.obj.V) : π g (e v) = e (V.obj.ρ g v) :=
    congrArg (fun w => e (V.obj.ρ g w)) (e.symm_apply_apply v)
  refine ⟨π, continuous_clm_apply.mpr (fun v => continuous_pi fun i =>
    FDRep.isContinuous_iff.mp V.property (b.coord i) (e.symm v)), ?_, ?_⟩
  · exact funext fun g => LinearMap.trace_conj' (V.obj.ρ g) e
  · intro H
    symm
    refine (e.ofSubmodules (Representation.invariants (V.obj.ρ.comp H.subtype))
      (π.restrict H.subtype).invariants ?_).finrank_eq
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩ g
      exact (he g v).trans (congrArg e (hv g))
    · intro hx
      obtain ⟨v, rfl⟩ := e.surjective x
      exact ⟨v, fun g => e.injective ((he g v).symm.trans (hx g)), rfl⟩

theorem continuous_character (V : ContFDRep ℝ G) : Continuous V.obj.character := by
  obtain ⟨π, hc, he, -⟩ := exists_model V
  rw [← he, ← ContRepresentation.coe_character π hc]
  exact (π.character hc).continuous

variable [IsTopologicalGroup G]

/-- The Haar integral over a compact subgroup gives the rank of its invariant space. -/
theorem integral_character (V : ContFDRep ℝ G) (H : Subgroup G)
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    (∫ g : H, V.obj.character g ∂haarProb H) = (rank V H : ℝ) := by
  obtain ⟨π, hc, he, hd⟩ := exists_model V
  rw [← he, ← hd]
  have hc' : Continuous (π.restrict H.subtype) := hc.comp continuous_subtype_val
  have h := ContRepresentation.integral_character_eq_finrank_invariants (π.restrict H.subtype) hc'
  rw [ContRepresentation.coe_character] at h
  exact h

variable [CompactSpace G]

/-- The additive fixed-space invariant on a closed subgroup. -/
def invariant (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    SplitK0.AdditiveInvariant (ContFDRep ℝ G)
      ({H : Subgroup G // IsClosed (H : Set G)} → ℤ) where
  obj V H := rank V H.val
  map_iso V W e := by
    funext H
    let : CompactSpace H.val := isCompact_iff_compactSpace.mp H.property.isCompact
    let : MeasurableSpace H.val := borel H.val
    have : BorelSpace H.val := ⟨rfl⟩
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_natCast, Int.cast_natCast, ← integral_character, ← integral_character,
      ← ExteriorCharacters.character_of, ← ExteriorCharacters.character_of, SplitK0.of_congr e]
  map_biprod V W := by
    funext H
    let : CompactSpace H.val := isCompact_iff_compactSpace.mp H.property.isCompact
    let : MeasurableSpace H.val := borel H.val
    have : BorelSpace H.val := ⟨rfl⟩
    apply Int.cast_injective (α := ℝ)
    rw [Pi.add_apply, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ← integral_character, ← integral_character, ← integral_character,
      ExteriorCharacters.character_biprod]
    exact integral_add
      (((continuous_character V).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_character W).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

/-- Fixed dimensions of virtual real representations on closed subgroups. -/
def dim (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    contRepRing ℝ G →+ ({H : Subgroup G // IsClosed (H : Set G)} → ℤ) :=
  SplitK0.lift (invariant G)

theorem dim_of (V : ContFDRep ℝ G) (H : {H : Subgroup G // IsClosed (H : Set G)}) :
    dim G (SplitK0.of V) H = rank V H.val := by
  rw [dim, SplitK0.lift_of]
  rfl

end TopComb.ContinuousDimensions

namespace TopComb.ContinuousDimensions

open TauCeti CategoryTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [PreconnectedSpace G]

/-- Equal fixed ranks imply isomorphism in the category of continuous
finite-dimensional real representations. -/
theorem iso_of_rank {V W : ContFDRep ℝ G} (h : ∀ H : Subgroup G,
    IsClosed (H : Set G) → rank V H = rank W H) : Nonempty (V ≅ W) := by
  obtain ⟨π, hπ, he, hd⟩ := exists_model V
  obtain ⟨ρ, hρ, he', hd'⟩ := exists_model W
  apply ExteriorCharacters.iso_of_character
  rw [← he, ← he']
  apply TorusWeights.character_eq_of_fixedDim π ρ hπ hρ
  intro χ
  rw [hd, hd', h _ χ.isClosed_ker]

/-- **The dimension homomorphism on RO(T) is injective.** -/
theorem dim_injective : Function.Injective (dim G) := by
  intro x y h
  apply sub_eq_zero.mp
  obtain ⟨V, W, he⟩ := ExteriorCharacters.exists_difference (x - y)
  have hd : dim G (x - y) = 0 := by rw [map_sub, h, sub_self]
  rw [he, map_sub, sub_eq_zero] at hd
  have hr (H : Subgroup G) (hc : IsClosed (H : Set G)) : rank V H = rank W H := by
    have hH := congrFun hd ⟨H, hc⟩
    rw [dim_of, dim_of] at hH
    exact Int.ofNat_inj.mp hH
  obtain ⟨e⟩ := iso_of_rank hr
  rw [he, SplitK0.of_congr e, sub_self]

end TopComb.ContinuousDimensions
