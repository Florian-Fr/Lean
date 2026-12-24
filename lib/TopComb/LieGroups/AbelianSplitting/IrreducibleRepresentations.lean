module

public import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
public import TauCeti.RepresentationTheory.Compact.Semisimple
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Irreducible representations of compact groups, abelian and non-abelian

T. tom Dieck, *Transformation Groups*, I(2.7) and I(2.8); T. Bröcker, T. tom Dieck,
*Representations of Compact Lie Groups*, Chapter II.

* `TopComb.exists_isInternal_isIrreducible`: a continuous representation of a compact group on a
  finite-dimensional space over `ℝ` or `ℂ` is the direct sum of irreducible subrepresentations.
* `TopComb.exists_isIrreducible_one_lt_finrank`: a compact Hausdorff group that is not abelian has
  an irreducible representation of dimension greater than one (over `ℝ` and over `ℂ`). Two elements
  `x y ≠ y x` are separated by a finite-dimensional representation (Peter–Weyl), and on
  one-dimensional representations they act in the same way.
* `TopComb.exists_real_sign_or_circle_character`: an irreducible real representation of a compact
  abelian group is one-dimensional and given by a homomorphism to `{1, -1}`, or it is
  two-dimensional and isomorphic to `ℂ` with `G` acting through a homomorphism to the circle group.
  The proof identifies the representation with a field that is finite over `ℝ`.
-/

@[expose] public section

open scoped MonoidAlgebra

namespace TopComb

section Decomposition

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Complete reducibility.** A continuous representation of a compact group on a
finite-dimensional real or complex vector space is the direct sum of finitely many irreducible
subrepresentations. -/
theorem exists_isInternal_isIrreducible (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ (n : ℕ) (U : Fin n → Subrepresentation π.toRepresentation),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
        DirectSum.IsInternal fun i => (U i).toSubmodule := by
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  obtain ⟨n, U, hirr, -, hint, -⟩ := he.exists_orthogonal_irreducible_decomposition
  have hsymm : ∀ (g : G) (w : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))),
      e.symm (e.congr π g w) = π g (e.symm w) := fun g w => by simp
  let U' : Fin n → Subrepresentation π.toRepresentation := fun i =>
    { toSubmodule := (U i).toSubmodule.map e.symm.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨e.congr π g w, (U i).apply_mem_toSubmodule g hw, hsymm g w⟩ }
  refine ⟨n, U', fun i => ?_, ?_⟩
  · refine Representation.isIrreducible_of_linearEquiv
      (e.symm.toLinearEquiv.submoduleMap (U i).toSubmodule) (fun g w => ?_) (hirr i)
    exact Subtype.ext (hsymm g w)
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨hint.1.map_orderIso (Submodule.orderIsoMapComap e.symm.toLinearEquiv), ?_⟩
    change ⨆ i, (U i).toSubmodule.map e.symm.toLinearEquiv.toLinearMap = ⊤
    rw [← Submodule.map_iSup, hint.2, Submodule.map_top, LinearEquiv.range]

end Decomposition

section NonAbelian

variable (𝕜 : Type*) {G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T1Space G]

/-- Two linear operators of a representation of dimension at most one commute. -/
theorem apply_mul_eq_of_finrank_le_one {k H V : Type*} [Field k] [Group H] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k H V) (h : Module.finrank k V ≤ 1)
    (x y : H) (v : V) : ρ (x * y) v = ρ (y * x) v := by
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h
  obtain ⟨a, ha⟩ := hw (ρ x w)
  obtain ⟨b, hb⟩ := hw (ρ y w)
  obtain ⟨c, rfl⟩ := hw v
  simp only [map_mul, mul_apply_eq_comp, map_smul, ← ha, ← hb]
  rw [smul_comm a b]

/-- **Irreducible representations of non-abelian groups** (tom Dieck, *Transformation Groups*,
I(2.8)): a compact Hausdorff group in which two elements `x`, `y` do not commute has a continuous
irreducible representation on some `𝕜ⁿ` with `n > 1`, `𝕜 = ℝ` or `ℂ`. -/
theorem exists_isIrreducible_one_lt_finrank {x y : G} (hxy : x * y ≠ y * x) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))),
      Continuous π ∧ π.toRepresentation.IsIrreducible ∧ 1 < n := by
  obtain ⟨m, π, hπ, hne⟩ := TauCeti.exists_contRepresentation_apply_ne (𝕜 := 𝕜) _ _ hxy
  obtain ⟨n, U, hirr, hint⟩ := exists_isInternal_isIrreducible π hπ
  obtain ⟨i, hi⟩ : ∃ i, 1 < Module.finrank 𝕜 (U i).toSubmodule := by
    by_contra! hcon
    refine hne (ContinuousLinearMap.coe_injective ?_)
    rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← hint.submodule_iSup_eq_top]
    refine iSup_le fun i v hv => ?_
    exact congrArg Subtype.val
      (apply_mul_eq_of_finrank_le_one (U i).toRepresentation (hcon i) x y ⟨v, hv⟩)
  let σ := π.subrepresentation (U i).toSubmodule fun g _ hv => (U i).apply_mem_toSubmodule g hv
  have hσ : Continuous σ := ContRepresentation.continuous_subrepresentation hπ
  have hσi : σ.toRepresentation.IsIrreducible := by
    rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
    exact hirr i
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace σ hσ
  refine ⟨_, e.congr σ, ?_, ?_, hi⟩
  · exact ContinuousLinearEquiv.continuous_congr e hσ
  · exact ContinuousLinearEquiv.isIrreducible_congr e hσi

end NonAbelian

section Abelian

/-- An irreducible representation of an abelian group over a field `k` is a field extension `F` of
`k`, a residue field of the group algebra, in which the group acts by multiplication through a
homomorphism `χ : G → F`. -/
theorem exists_field_linearEquiv {k G V : Type*} [Field k] [CommGroup G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (hρ : ρ.IsIrreducible) :
    ∃ (I : Ideal k[G]) (_ : I.IsMaximal) (e : V ≃ₗ[k] k[G] ⧸ I) (χ : G →* k[G] ⧸ I),
      ∀ g v, e (ρ g v) = χ g * e v := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).1 hρ
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  refine ⟨I, hI, ρ.asModuleEquiv.symm.trans (e.restrictScalars k),
    (Ideal.Quotient.mk I : k[G] →* k[G] ⧸ I).comp (MonoidAlgebra.of k G), fun g v => ?_⟩
  change e (ρ.asModuleEquiv.symm (ρ g v)) = _
  rw [ρ.asModuleEquiv_symm_map_rho, map_smul]
  change _ = Ideal.Quotient.mk I (MonoidAlgebra.of k G g) * e (ρ.asModuleEquiv.symm v)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e (ρ.asModuleEquiv.symm v))
  rw [← hw]
  rfl

/-- A continuous homomorphism from a compact group to the multiplicative monoid of a normed
division ring takes values of norm one. -/
theorem norm_eq_one_of_continuous_of_compactSpace {G K : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [NormedDivisionRing K] (χ : G →* K) (hχ : Continuous χ) (g : G) :
    ‖χ g‖ = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range hχ.norm).bddAbove
  have key : ∀ g, ‖χ g‖ ≤ 1 := fun g => by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    refine (hM ⟨g ^ n, rfl⟩).not_gt ?_
    simpa [norm_pow] using hn
  refine le_antisymm (key g) ?_
  have h1 : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
  calc 1 = ‖χ g‖ * ‖χ g⁻¹‖ := h1.symm
    _ ≤ ‖χ g‖ * 1 := mul_le_mul_of_nonneg_left (key _) (norm_nonneg _)
    _ = ‖χ g‖ := mul_one _

variable {G V : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Irreducible real representations of compact abelian groups** (tom Dieck, *Transformation
Groups*, I(2.7)). An irreducible continuous real representation `V` of a compact abelian group `G`
is one- or two-dimensional. If `dim V = 1`, then `G` acts through a continuous homomorphism
`ε : G → {1, -1}`. If `dim V = 2`, then `V` is isomorphic to `ℂ`, where `g ∈ G` acts as the
multiplication by `χ(g)` for a continuous homomorphism `χ` from `G` to the circle group. -/
theorem exists_real_sign_or_circle_character (π : ContRepresentation ℝ G V) (hπ : Continuous π)
    (hirr : π.toRepresentation.IsIrreducible) :
    (Module.finrank ℝ V = 1 ∧ ∃ (e : V ≃L[ℝ] ℝ) (ε : G →ₜ* ℤˣ),
        ∀ g v, e (π g v) = ((ε g : ℤ) : ℝ) * e v) ∨
      (Module.finrank ℝ V = 2 ∧ ∃ (e : V ≃L[ℝ] ℂ) (χ : G →ₜ* Circle),
        ∀ g v, e (π g v) = (χ g : ℂ) * e v) := by
  obtain ⟨I, hI, e, χ, he⟩ := exists_field_linearEquiv _ hirr
  let : Field (ℝ[G] ⧸ I) := Ideal.Quotient.field I
  have : FiniteDimensional ℝ (ℝ[G] ⧸ I) := e.finiteDimensional
  -- the character in the coordinates of a field isomorphism `α` is continuous
  have key : ∀ {K : Type} [NormedField K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
      (α : (ℝ[G] ⧸ I) ≃ₐ[ℝ] K), ∃ (e' : V ≃L[ℝ] K) (χ' : G →* K), Continuous χ' ∧
        ∀ g v, e' (π g v) = χ' g * e' v := by
    intro K _ _ _ α
    let e' : V ≃L[ℝ] K := (e.trans α.toLinearEquiv).toContinuousLinearEquiv
    have h : ∀ g v, e' (π g v) = α (χ g) * e' v := fun g v =>
      (congrArg α (he g v)).trans (map_mul α _ _)
    refine ⟨e', (α : (ℝ[G] ⧸ I) →* K).comp χ, ?_, h⟩
    refine (e'.continuous.comp ((ContinuousLinearMap.apply ℝ V (e'.symm 1)).continuous.comp
      hπ)).congr fun g => ?_
    exact (h g _).trans (by rw [e'.apply_symm_apply, mul_one]; rfl)
  rcases Real.nonempty_algEquiv_or (ℝ[G] ⧸ I) with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
  · obtain ⟨e', χ', hc, h⟩ := key α
    refine Or.inl ⟨by rw [e'.toLinearEquiv.finrank_eq, Module.finrank_self], e', ?_⟩
    have hsign : ∀ g, χ' g = 1 ∨ χ' g = -1 := fun g =>
      eq_or_eq_neg_of_abs_eq (norm_eq_one_of_continuous_of_compactSpace χ' hc g)
    choose ε hε using fun g => show ∃ u : ℤˣ, ((u : ℤ) : ℝ) = χ' g from
      (hsign g).elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨-1, by simp [h]⟩
    have hinj : Function.Injective fun u : ℤˣ => ((u : ℤ) : ℝ) :=
      Int.cast_injective.comp Units.val_injective
    refine ⟨⟨⟨⟨ε, hinj (by simp [hε])⟩, fun a b => hinj (by simp [hε])⟩, ?_⟩, fun g v => ?_⟩
    · have hemb := (continuous_of_discreteTopology
        (f := fun u : ℤˣ => ((u : ℤ) : ℝ))).isClosedEmbedding hinj
      exact hemb.isInducing.continuous_iff.2 (hc.congr fun g => (hε g).symm)
    · rw [h, ← hε]
      rfl
  · obtain ⟨e', χ', hc, h⟩ := key α
    refine Or.inr ⟨by rw [e'.toLinearEquiv.finrank_eq, Complex.finrank_real_complex], e', ?_⟩
    have hn := norm_eq_one_of_continuous_of_compactSpace χ' hc
    exact ⟨⟨⟨⟨fun g => ⟨χ' g, mem_sphere_zero_iff_norm.2 (hn g)⟩, Circle.ext (map_one χ')⟩,
      fun a b => Circle.ext (map_mul χ' a b)⟩, hc.subtype_mk _⟩, h⟩

end Abelian

end TopComb
