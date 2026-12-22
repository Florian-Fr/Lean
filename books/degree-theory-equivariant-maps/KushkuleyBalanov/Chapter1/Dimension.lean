module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.ShrinkingLemma
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TopComb.Dimension.FiniteOrbit
public import TopComb.Dimension.RelativeExtension
public import TopComb.TransformationGroups.OrthogonalAction

/-!
# Retracts, connectivity and covering dimension

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Chapter 1, §§1.1.2–1.1.3, pp. 15–17. The absolute retract conditions use the extension
formulation for metric spaces. The neighborhood retractions are defined on the neighborhood
itself, so the empty neighborhood is allowed for the empty space.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace TopComb

namespace KushkuleyBalanov

universe u v

section Retracts

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map onto a subspace which fixes that subspace pointwise (p. 15). -/
def IsRetraction (A : Set X) (r : C(X, A)) : Prop :=
  ∀ a : A, r a = a

/-- A retract of the ambient space (p. 15). -/
def IsRetract (A : Set X) : Prop :=
  ∃ r : C(X, A), IsRetraction A r

/-- A neighborhood retract of the ambient space (p. 15). -/
def IsNeighborhoodRetract (A : Set X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (h : A ⊆ U) (r : C(U, A)),
    ∀ a : A, r (Set.inclusion h a) = a

/-- Absolute retract for metric spaces (p. 15), by extension over every metrizable
source of universe `u`. -/
def IsAR (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] (A : Set X), IsClosed A →
    ∀ f : C(A, Y), ∃ F : C(X, Y), ∀ a : A, F a = f a

/-- Absolute neighborhood retract for metric spaces (p. 15), by extension to an
open neighborhood of the closed domain in each metrizable source of universe `u`. -/
def IsANR (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] (A : Set X), IsClosed A →
    ∀ f : C(A, Y), ∃ (U : Set X) (_ : IsOpen U) (h : A ⊆ U) (F : C(U, Y)),
      ∀ a : A, F (Set.inclusion h a) = f a

/-- An absolute retract is an absolute neighborhood retract. -/
theorem IsAR.isANR (h : IsAR.{u} Y) : IsANR.{u} Y := by
  intro Z _ _ A hA f
  obtain ⟨F, hF⟩ := h Z A hA f
  exact ⟨univ, isOpen_univ, subset_univ _, F.restrict _, hF⟩

/-- Apply the absolute retract condition to the identity. -/
theorem IsAR.isRetract [MetrizableSpace X] {A : Set X}
    (h : IsAR.{u} A) (hA : IsClosed A) : IsRetract A :=
  h X A hA (ContinuousMap.id A)

/-- Apply the absolute neighborhood retract condition to the identity. -/
theorem IsANR.isNeighborhoodRetract [MetrizableSpace X] {A : Set X}
    (h : IsANR.{u} A) (hA : IsClosed A) : IsNeighborhoodRetract A :=
  h X A hA (ContinuousMap.id A)

/-- Euclidean neighborhood retract (p. 16). The range of an embedding in a Euclidean
space is a retract of an open neighborhood. -/
def IsENR (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ (n : ℕ) (e : Y → EuclideanSpace ℝ (Fin n)), IsEmbedding e ∧
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen U) (h : range e ⊆ U) (r : C(U, Y)),
      ∀ y, r ⟨e y, h (mem_range_self y)⟩ = y

/-- On nonempty spaces the retraction can also be specified by a function on the ambient
Euclidean space continuous on a neighborhood, as in the extension theorems of TopComb. -/
theorem isENR_iff [Nonempty Y] : IsENR Y ↔ IsEuclideanNeighborhoodRetract Y := by
  constructor
  · rintro ⟨n, e, he, U, ho, h, r, hr⟩
    classical
    let R (z : EuclideanSpace ℝ (Fin n)) := if hz : z ∈ U then r ⟨z, hz⟩ else Classical.arbitrary Y
    refine ⟨n, e, U, R, he, ho, h, ?_, fun y => ?_⟩
    · apply continuousOn_iff_continuous_domRestrict.mpr
      exact r.continuous.congr (fun z => by simp [R, Set.domRestrict, z.property])
    · simp only [R, dite_eq_left (h (mem_range_self y)), hr]
  · rintro ⟨n, e, U, R, he, ho, h, hc, hr⟩
    exact ⟨n, e, he, U, ho, h, ⟨_, hc.domRestrict⟩, hr⟩

/-- A Euclidean neighborhood retract is an absolute neighborhood retract. Extend the
Euclidean coordinates, then retract on the inverse image of the given neighborhood. -/
theorem IsENR.isANR (h : IsENR Y) : IsANR.{u} Y := by
  obtain ⟨n, e, he, U, ho, h, r, hr⟩ := h
  intro Z _ _ A hA f
  let _ := metrizableSpaceMetric Z
  exact exists_extension_neighborhood_of_retract he.continuous ho h r hr hA f

/-- Every Euclidean neighborhood retract is locally contractible. The inclusion
of the smaller neighborhood factors through a ball inside the domain of retraction. -/
theorem IsENR.locallyContractibleSpace (h : IsENR Y) : LocallyContractibleSpace Y := by
  intro y U hU
  have : Nonempty Y := ⟨y⟩
  obtain ⟨n, e, N, R, he, hN, heN, hR, hre⟩ := isENR_iff.mp h
  have hN' := hN.mem_nhds (heN (mem_range_self y))
  have hU' : R ⁻¹' U ∈ 𝓝 (e y) :=
    (hR.continuousAt hN').preimage_mem_nhds (by rw [hre]; exact hU)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' hU')
  let B := Metric.ball (e y) ε
  have hBN : B ⊆ N := hB.trans inter_subset_left
  have hBU : B ⊆ R ⁻¹' U := hB.trans inter_subset_right
  have hw : e ⁻¹' B ⊆ U := fun z hz => by
    rw [← hre z]
    exact hBU hz
  refine ⟨e ⁻¹' B, hw, he.continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hε), ?_⟩
  let g : C(e ⁻¹' B, B) := ⟨fun t => ⟨e t, t.2⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let r : C(B, U) := ⟨fun t => ⟨R t, hBU t.2⟩, (hR.mono hBN).domRestrict.subtype_mk _⟩
  have : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨e y, Metric.mem_ball_self hε⟩
  have hh : ContinuousMap.inclusion hw = r.comp ((ContinuousMap.id B).comp g) :=
    ContinuousMap.ext fun z => Subtype.ext (hre z).symm
  rw [hh]
  exact ((id_nullhomotopic B).comp_left g).comp_right r

variable (G : Type*) [Group G]

/-- Equivariant retraction onto an invariant subspace (p. 16). -/
def IsGRetract [MulAction G X] (A : SubMulAction G X) : Prop :=
  ∃ r : C(X, A), (∀ a : A, r a = a) ∧ ∀ g : G, ∀ x, r (g • x) = g • r x

/-- A Euclidean neighborhood retract for the action of `G` (p. 16). Both the embedding
and the neighborhood retraction are equivariant, and the open neighborhood is invariant. -/
def IsGENR [TopologicalSpace G] (Y : Type*) [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (n : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (e : Y → EuclideanSpace ℝ (Fin n)),
    Continuous ρ ∧ IsEmbedding e ∧ (∀ g : G, ∀ y, e (g • y) = orthogonalOp ρ g (e y)) ∧
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen U) (h : range e ⊆ U)
      (hinv : ∀ g : G, ∀ z ∈ U, orthogonalOp ρ g z ∈ U) (r : C(U, Y)),
      (∀ y, r ⟨e y, h (mem_range_self y)⟩ = y) ∧
      ∀ g : G, ∀ z : U, r ⟨orthogonalOp ρ g z, hinv g z z.2⟩ = g • r z

/-- Forgetting equivariance gives an ordinary Euclidean neighborhood retract. -/
theorem IsGENR.isENR {G : Type*} [Group G] [TopologicalSpace G] [MulAction G Y]
    (h : IsGENR G Y) : IsENR Y := by
  obtain ⟨n, _, e, -, he, -, U, ho, h, -, r, hr, -⟩ := h
  exact ⟨n, e, he, U, ho, h, r, hr⟩

end Retracts

section Connectivity

/-- Contractibility (p. 15), applied to a set with its subspace topology. -/
abbrev IsContractible {X : Type*} [TopologicalSpace X] (A : Set X) := ContractibleSpace A

/-- Local contractibility (p. 15). Small neighborhoods contract in the prescribed one. -/
abbrev IsLocallyContractible {X : Type*} [TopologicalSpace X] (A : Set X) :=
  LocallyContractibleSpace A

/-- Connectivity through dimension `k` (p. 16), including path connectedness. -/
abbrev IsKConnected (k : ℕ) (X : Type*) [TopologicalSpace X] := IsConnBelow (k + 1) X

/-- Local connectivity through dimension `k` (p. 16). Maps of each sphere of dimension
at most `k` into a smaller neighborhood are nullhomotopic in the original neighborhood. -/
def IsLocallyKConnected (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
    ∃ (W : Set X) (h : W ⊆ U), W ∈ 𝓝 x ∧ ∀ j ≤ k,
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1, W),
        ((ContinuousMap.inclusion h).comp f).Nullhomotopic

/-- Local contractibility implies local connectivity through every finite dimension. -/
theorem isLocallyKConnected_of_locallyContractibleSpace {X : Type*} [TopologicalSpace X]
    (h : LocallyContractibleSpace X) (k : ℕ) : IsLocallyKConnected k X := by
  intro x U hU
  obtain ⟨W, h, hW, hc⟩ := h x U hU
  exact ⟨W, h, hW, fun _ _ f => hc.comp_left f⟩

end Connectivity

section Dimension

variable {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}

/-- **Lemma 1.4** (p. 16). The dimension of a locally finite closed union is the
supremum of the dimensions of the members. -/
theorem lemma_1_4 (hl : LocallyFinite F) (hc : ∀ i, IsClosed (F i)) (h : ⋃ i, F i = univ) :
    coveringDim X = ⨆ i, coveringDim (F i) :=
  hl.coveringDim_eq_iSup_of_isClosed_cover hc h

/-- **Lemma 1.5** (p. 16), finite-group case. A finite group has dimension zero, so
the dimension of the orbit space equals the dimension of the original space. This
conclusion also holds in the presence of stabilizers. -/
theorem lemma_1_5_finite (G : Type*) [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] [MetrizableSpace X] :
    coveringDim (MulAction.orbitRel.Quotient G X) = coveringDim X := by
  let _ := metrizableSpaceMetric X
  exact coveringDim_orbitRel_quotient_eq_of_finite

/-- **Lemma 1.7** (p. 17). A locally finite open cover of a normal space admits a
locally finite open shrinking whose closures refine the original cover. -/
theorem lemma_1_7 [NormalSpace X] (hl : LocallyFinite F) (ho : ∀ i, IsOpen (F i))
    (h : ⋃ i, F i = univ) :
    ∃ U : ι → Set X, LocallyFinite U ∧ (∀ i, IsOpen (U i)) ∧
      ⋃ i, U i = univ ∧ ∀ i, closure (U i) ⊆ F i := by
  obtain ⟨U, hU, hUo, hUF⟩ := exists_iUnion_eq_closure_subset ho hl.point_finite h
  exact ⟨U, hl.subset (fun i => subset_closure.trans (hUF i)), hUo, hU, hUF⟩

/-- **Lemma 1.8** (p. 17). Closure commutes with a locally finite union. -/
theorem lemma_1_8 (hl : LocallyFinite F) :
    closure (⋃ i, F i) = ⋃ i, closure (F i) := hl.closure_iUnion

end Dimension

end KushkuleyBalanov
