module

public import TopComb.TransformationGroups.Representation
public import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.RepresentationTheory.Continuous.Transport
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Orthogonal representations of compact groups

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter 0, Section 4, on homomorphisms of a compact group into the orthogonal group
`O(n) = Matrix.orthogonalGroup (Fin n) ℝ` (with the subspace topology of the matrices):

* `O(n)` is compact: it is the unitary group over `ℝ`, so TauCeti's
  `TauCeti.Matrix.isCompact_unitaryGroup` and its `CompactSpace` instance apply;
* `exists_orthogonalHom_of_contRepresentation`: a continuous representation of a compact group on
  a finite-dimensional real normed space, made orthogonal by Theorem 0.3.5, as a continuous
  homomorphism into `O(n)` together with the change of coordinates;
* `exists_orthogonalHom_ker_subset`: for a neighbourhood `U` of `1` there is a continuous
  homomorphism into some `O(n)` with kernel in `U` (Corollary 0.4.4), from the Peter–Weyl
  separation of points by representations (TauCeti's `exists_contRepresentation_apply_ne`);
* `exists_orthogonalHom_injective`: a compact group without small subgroups has a faithful
  orthogonal representation;
* `exists_isClosed_orthogonal_of_hasNoSmallSubgroups`: a compact group without small subgroups is
  isomorphic to a closed subgroup of some `O(n)` (the first half of Corollary 0.4.5), the image
  of a faithful representation, through TauCeti's corestriction
  `ContinuousMonoidHom.equivRangeOfIsEmbedding`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace TopComb

/-! ### Orthogonal representations as homomorphisms into `O(n)` -/

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Matrices of a unitary representation**: a representation of `G` on `ℝⁿ` preserving the
standard inner product, as a homomorphism into `O(n)`; `g` acts by the matrix of `π g` in the
standard basis. -/
noncomputable def orthogonalHomOfIsUnitary {n : ℕ}
    (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))) (hπ : π.IsUnitary) :
    G →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun g := ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (π g),
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
    (IsUnit.mem_unitary_of_star_mul_self ((Group.isUnit g).map π)
      ((π g).norm_map_iff_adjoint_comp_self.mp (hπ.norm_map g)))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

omit [TopologicalSpace G] in
/-- **Action of `orthogonalHomOfIsUnitary`**: the matrix of `g` acts on `ℝⁿ` as `π g`. -/
theorem toEuclideanLin_orthogonalHomOfIsUnitary {n : ℕ}
    (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))) (hπ : π.IsUnitary) (g : G)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (orthogonalHomOfIsUnitary π hπ g : Matrix (Fin n) (Fin n) ℝ) v =
      π g v := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (π g)) v = π g v
  rw [StarAlgEquiv.apply_symm_apply]

/-- **Continuity of `orthogonalHomOfIsUnitary`**: the homomorphism into `O(n)` is continuous when
`π` is. -/
theorem continuous_orthogonalHomOfIsUnitary {n : ℕ}
    (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))) (hπ : π.IsUnitary)
    (hc : Continuous π) : Continuous (orthogonalHomOfIsUnitary π hπ) := by
  have hL : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap
  exact (hL.comp hc).subtype_mk fun g => (orthogonalHomOfIsUnitary π hπ g).2

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Theorem 0.3.5 as a homomorphism into `O(n)`**: a continuous representation `π` of a compact
group on a finite-dimensional real normed space `V` is equivalent, through a linear isomorphism
`e : V ≃ ℝⁿ`, to a continuous homomorphism `ψ : G →* O(n)`: `ψ g (e v) = e (π g v)`. See Bredon,
*Introduction to Compact Transformation Groups*, Theorem 0.3.5 (p. 12). -/
theorem exists_orthogonalHom_of_contRepresentation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
      (ψ : G →* Matrix.orthogonalGroup (Fin (Module.finrank ℝ V)) ℝ), Continuous ψ ∧
      ∀ (g : G) (v : V),
        Matrix.toEuclideanLin (ψ g : Matrix (Fin _) (Fin _) ℝ) (e v) = e (π g v) := by
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  refine ⟨e, orthogonalHomOfIsUnitary _ he,
    continuous_orthogonalHomOfIsUnitary _ he (ContinuousLinearEquiv.continuous_congr e hπ),
    fun g v => ?_⟩
  rw [toEuclideanLin_orthogonalHomOfIsUnitary, ContinuousLinearEquiv.congr_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-! ### Corollary 0.4.4 -/

/-- **Corollary 0.4.4**: for a neighbourhood `U` of `1` in a compact group `G` there is a continuous
homomorphism `ψ : G →* O(n)`, for some `n`, whose kernel lies in `U`. For each `g` outside an open
`W ⊆ U` some continuous representation moves `g` (Peter–Weyl, TauCeti's
`exists_contRepresentation_apply_ne`); finitely many cover the compact `G \ W`, and their direct
sum, made orthogonal by Theorem 0.3.5, is `ψ`. See Bredon, *Introduction to Compact
Transformation Groups*, Corollary 0.4.4 (p. 21). -/
theorem exists_orthogonalHom_ker_subset [T2Space G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (n : ℕ) (ψ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ψ ∧ (ψ.ker : Set G) ⊆ U := by
  classical
  obtain ⟨W, hWU, hWo, h1W⟩ := mem_nhds_iff.mp hU
  have hcov : ∀ g ∈ Wᶜ, ∃ (n : ℕ) (π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin n))),
      Continuous π ∧ π g ≠ 1 := fun g hg => by
    obtain ⟨n, π, hπ, hne⟩ :=
      TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℝ) g 1 (fun h => hg (h ▸ h1W))
    exact ⟨n, π, hπ, by simpa using hne⟩
  choose dim rep hrep_cont hrep_ne using hcov
  obtain ⟨s, hs⟩ := hWo.isClosed_compl.isCompact.elim_finite_subcover
    (fun g : (Wᶜ : Set G) => {x : G | rep g.1 g.2 x ≠ 1})
    (fun g => isClosed_singleton.isOpen_compl.preimage (hrep_cont g.1 g.2))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hrep_ne x hx⟩)
  let V := ∀ i : s, EuclideanSpace ℝ (Fin (dim i.1.1 i.1.2))
  let T : ContRepresentation ℝ G V := .ofMonoidHom
    { toFun := fun g => ContinuousLinearMap.pi fun i =>
        (rep i.1.1 i.1.2 g).comp (ContinuousLinearMap.proj i)
      map_one' := ContinuousLinearMap.ext fun v => funext fun i => by
        simp; rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => funext fun i => by
        simp; rfl }
  have hTapp : ∀ g v i, T g v i = rep i.1.1 i.1.2 g (v i) := fun _ _ _ => rfl
  have hT : Continuous T := by
    refine continuous_clm_apply.mpr fun v => continuous_pi fun i => ?_
    simp only [hTapp]
    exact continuous_clm_apply.mp (hrep_cont i.1.1 i.1.2) (v i)
  obtain ⟨e, ψ, hψ, hψT⟩ := exists_orthogonalHom_of_contRepresentation T hT
  refine ⟨_, ψ, hψ, fun g hg => hWU (by_contra fun hgW => ?_)⟩
  obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (hs hgW)
  have hTg : ∀ v, T g v = v := fun v => by
    have h := hψT g v
    rw [(MonoidHom.mem_ker.mp hg : ψ g = 1)] at h
    exact e.injective (by simpa using h.symm)
  refine hgi (ContinuousLinearMap.ext fun w => ?_)
  have h := congrFun (hTg (Pi.single ⟨i, hi⟩ w)) ⟨i, hi⟩
  rwa [hTapp, Pi.single_eq_same] at h

/-- **Faithful orthogonal representation without small subgroups**: a compact group with a
neighbourhood of `1` containing no subgroup other than `{1}` has a continuous injective
homomorphism into some `O(n)` (the first half of Corollary 0.4.5 of Bredon, *Introduction to
Compact Transformation Groups*, p. 21). -/
theorem exists_orthogonalHom_injective [T2Space G]
    (hG : TopologicalGroup.HasNoSmallSubgroups G) :
    ∃ (n : ℕ) (ψ : G →* Matrix.orthogonalGroup (Fin n) ℝ), Continuous ψ ∧
      Function.Injective ψ := by
  obtain ⟨U, hU, htriv⟩ := hG
  obtain ⟨n, ψ, hψ, hker⟩ := exists_orthogonalHom_ker_subset hU
  exact ⟨n, ψ, hψ, (MonoidHom.ker_eq_bot_iff ψ).mp (htriv _ hker)⟩

/-- **A compact group without small subgroups is a closed subgroup of `O(n)`**: it is isomorphic,
as a topological group, to a closed subgroup of some `O(n)` (the first half of Corollary 0.4.5 of
Bredon, *Introduction to Compact Transformation Groups*, p. 21). -/
theorem exists_isClosed_orthogonal_of_hasNoSmallSubgroups [T2Space G]
    (hG : TopologicalGroup.HasNoSmallSubgroups G) :
    ∃ (n : ℕ) (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) ∧ Nonempty (G ≃ₜ* K) := by
  obtain ⟨n, ψ, hψ, hinj⟩ := exists_orthogonalHom_injective hG
  refine ⟨n, ψ.range, ?_, ⟨ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩
    (hψ.isClosedEmbedding hinj).isEmbedding⟩⟩
  rw [MonoidHom.coe_range]
  exact (isCompact_range hψ).isClosed

end TopComb
