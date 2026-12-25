module

public import TopComb.Index.EquivHopf.ConeIndex
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.Index.OrbitDegree.NormalModelExists
public import TopComb.Index.OrbitDegreeCorollaries.Collapse

/-!
# Degrees on fixed sets for maps between manifolds

Let a group `G` act on closed manifolds `M` and `N`, let `y` be a point of `N` which is fixed by
`G`, and let `T` be the representation of a linear chart at `y`. An equivariant map `Φ : M → N` and
its composition with the equivariant collapse `N → S(ℝ ⊕ T)` have the same degrees on the fixed sets
`M^H`, for the orientation of the unit sphere of `(ℝ ⊕ T)^H` for which the collapse has degree one.
The fixed sets `N^K` and `S(ℝ ⊕ T)^K` have the same dimension if `N^K` is connected. This is the
reduction of Corollary 3.6 in Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (pp. 51 and 72).

* `TopComb.OrbitDegree.DegreeRow`: the orientations for the degree of a map `M^H → N^H`;
* `TopComb.OrbitDegree.DegreeRow.toFixedRow`: the orientations for the composition with the
  collapse, `DegreeRow.deg_toFixedRow`: the equality of the degrees;
* `TopComb.OrbitDegree.coveringDim_fixedSphere_collapseRep`: the equality of the dimensions.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [MulAction G M] [MulAction G N]

/-- The restriction of an equivariant map to the `H`-fixed points. -/
def mapFixed (H : Subgroup G) (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    C(fixedSubMulAction H M, fixedSubMulAction H N) where
  toFun x := ⟨Φ x, fun h hh => by rw [← hΦ, x.2 h hh]⟩
  continuous_toFun := by fun_prop

/-- At a point which is fixed by `G` a locally linear action has a linear chart for `G`. -/
theorem IsLocallyLinear.exists_linearTube_top (hN : IsLocallyLinear G N) {y : N}
    (hy : y ∈ fixedPoints G N) : ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T)
      (_ : FiniteDimensional ℝ T), Nonempty (LinearTube N T (⊤ : Subgroup G) y) := by
  obtain ⟨T, i₁, i₂, i₃, τ, -⟩ := hN y
  exact ⟨T, i₁, i₂, i₃, ⟨τ.restrict fun g _ => hy g⟩⟩

section Row

variable [T2Space M] [T2Space N]

variable (M N) in
/-- **The data for the degree of a map `M^H → N^H`**: the fixed sets are connected oriented
manifolds of the same positive dimension. -/
structure DegreeRow (H : Subgroup G) where
  /-- The model space of the fixed set of the source. -/
  E : Type
  /-- The model space of the fixed set of the target. -/
  F : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  [chartedSpace : ChartedSpace E (fixedSubMulAction H M)]
  [normedAddCommGroup' : NormedAddCommGroup F]
  [normedSpace' : NormedSpace ℝ F]
  [finiteDimensional' : FiniteDimensional ℝ F]
  [chartedSpace' : ChartedSpace F (fixedSubMulAction H N)]
  connectedSpace : ConnectedSpace (fixedSubMulAction H M)
  connectedSpace' : ConnectedSpace (fixedSubMulAction H N)
  /-- One less than the dimension of the fixed sets. -/
  m : ℕ
  finrank_eq : finrank ℝ E = m + 1
  finrank_eq' : finrank ℝ F = m + 1
  /-- The orientation of the fixed set of the source. -/
  o : HomologicalOrientation (fixedSubMulAction H M) E (m + 1)
  /-- The orientation of the fixed set of the target. -/
  o' : HomologicalOrientation (fixedSubMulAction H N) F (m + 1)

attribute [instance] DegreeRow.normedAddCommGroup DegreeRow.normedSpace DegreeRow.finiteDimensional
  DegreeRow.chartedSpace DegreeRow.normedAddCommGroup' DegreeRow.normedSpace'
  DegreeRow.finiteDimensional' DegreeRow.chartedSpace'

namespace DegreeRow

variable {H : Subgroup G} (r : DegreeRow M N H)

/-- The degree of an equivariant map on the `H`-fixed points. -/
def deg (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) : ℤ :=
  r.o.degree r.o' r.finrank_eq (mapFixed H Φ hΦ)

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N}
  (τ : LinearTube N T (⊤ : Subgroup G) y)

/-- The dimension of the fixed vectors of `ℝ ⊕ T`. -/
theorem finrank_fixedVec_collapseRep : finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1 := by
  have h := finrank_eq_of_isOpenEmbedding (E := r.F)
    (τ.restrict (le_top : H ≤ ⊤)).isOpenEmbedding_fix
  rw [LinearTube.collapseRep, finrank_fixedVec_suspensionRep, τ.fixedVec_fullRep, h, r.finrank_eq']

variable [CompactSpace N] [ContinuousConstSMul G N]

/-- There is an orientation of the unit sphere of `(ℝ ⊕ T)^H` for which the collapse has degree one
on `N^H`. -/
theorem exists_orientation :
    letI : Fact (finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1) :=
      ⟨r.finrank_fixedVec_collapseRep τ⟩
    ∃ oS : HomologicalOrientation (sphere (0 : fixedVec τ.collapseRep H) 1)
      (EuclideanSpace ℝ (Fin (r.m + 1))) (r.m + 1),
      r.o'.degree oS r.finrank_eq' (fixedMap H τ.collapse τ.isEquiv_collapse) = 1 := by
  let _ : Fact (finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1) :=
    ⟨r.finrank_fixedVec_collapseRep τ⟩
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := fixedVec τ.collapseRep H) (r.finrank_fixedVec_collapseRep τ)
  let oS := EquivHopf.sphereBoundaryOrientation (m := r.m) oV
  rcases τ.degree_collapse r.finrank_eq' r.o' oS with h | h
  · exact ⟨oS, h⟩
  · exact ⟨-oS, by rw [r.o'.degree_neg_right oS r.finrank_eq' finrank_euclideanSpace_fin, h,
      neg_neg]⟩

/-- **The data for the composition with the collapse.** The unit sphere of `(ℝ ⊕ T)^H` has the
orientation for which the collapse has degree one on `N^H`. -/
def toFixedRow : FixedRow τ.collapseRep M H :=
  letI : Fact (finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1) :=
    ⟨r.finrank_fixedVec_collapseRep τ⟩
  { E := r.E
    connectedSpace := r.connectedSpace
    m := r.m
    finrank_eq := r.finrank_eq
    o := r.o
    oS := (r.exists_orientation τ).choose }

omit [CompactSpace N] [ContinuousConstSMul G N] [T2Space M] in
/-- The composition of an equivariant map with the collapse is equivariant. -/
theorem _root_.TopComb.OrbitDegree.LinearTube.isEquiv_collapse_comp {Φ : C(M, N)}
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) : IsEquiv τ.collapseRep (τ.collapse.comp Φ) :=
  fun g x => (congrArg (fun z => (τ.collapse z : WithLp 2 (ℝ × T))) (hΦ g x)).trans
    (τ.isEquiv_collapse g (Φ x))

/-- **The composition with the collapse has the same degrees on the fixed sets.** -/
theorem deg_toFixedRow [CompactSpace M] [ContinuousConstSMul G M] {Φ : C(M, N)}
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    (r.toFixedRow τ).deg (τ.collapse.comp Φ) (τ.isEquiv_collapse_comp hΦ) = r.deg Φ hΦ := by
  let _ : Fact (finrank ℝ (fixedVec τ.collapseRep H) = r.m + 1 + 1) :=
    ⟨r.finrank_fixedVec_collapseRep τ⟩
  have := r.connectedSpace'
  have h := r.o.degree_comp r.o' (r.exists_orientation τ).choose r.finrank_eq r.finrank_eq'
    finrank_euclideanSpace_fin (g := fixedMap H τ.collapse τ.isEquiv_collapse)
    (f := mapFixed H Φ hΦ) (ContinuousMap.continuous _).isProperMap
    (ContinuousMap.continuous _).isProperMap
  rw [(r.exists_orientation τ).choose_spec, one_mul] at h
  exact h

end DegreeRow

end Row

/-- **The dimensions of the fixed sets.** If `N^K` is connected, it has the dimension of the
`K`-fixed points in the unit sphere of `ℝ ⊕ T`. -/
theorem coveringDim_fixedSphere_collapseRep [MetrizableSpace N] {T : Type} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N} (τ : LinearTube N T (⊤ : Subgroup G) y)
    (hN : IsLocallyLinear G N) {K : Subgroup G}
    (hK : IsPreconnected (fixedSubMulAction K N : Set N)) :
    letI := sphereAction τ.collapseRep
    coveringDim (fixedSubMulAction K (sphere (0 : WithLp 2 (ℝ × T)) 1)) =
      coveringDim (fixedSubMulAction K N) := by
  let _ := sphereAction τ.collapseRep
  rw [coveringDim_fixed_eq hN hK (τ.restrict (le_top : K ≤ ⊤)), ← τ.fixedVec_fullRep]
  exact coveringDim_fixedSphere (ρ := τ.collapseRep) (fun _ _ => rfl)
    (finrank_fixedVec_suspensionRep _ _)

end TopComb.OrbitDegree
