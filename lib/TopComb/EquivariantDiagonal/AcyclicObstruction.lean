module

public import TopComb.EquivariantDiagonal.ChainHomotopy
public import TopComb.EquivariantDiagonal.ManifoldCollar
public import TopComb.EquivariantDiagonal.ManifoldSquare

/-!
# Almost embeddings of acyclic complexes and the deleted product

Let `K` be a simplicial complex with the homology of a point, with coefficients in the field with
two elements; for example, `K` can be contractible. Let `t ∈ H¹(K_Δ/G)` be the class of the double
cover of the quotient of the deleted product `K_Δ` by the exchange of the factors, and let `d ≥ 1`.
If `t^d ≠ 0` in `H^d(K_Δ/G)`, then `K` has no homological almost embedding in a manifold of
dimension `d` (`TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero`, and
with boundary
`TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero_of_boundary`). The
manifold need not be compact or connected.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

section Algebra

variable {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)

/-- A simplicial complex has the homology of a point modulo two: it has a vertex, every chain of
degree zero with an even number of vertices is a boundary, and every cycle of positive degree is a
boundary. -/
structure IsAcyclicComplex : Prop where
  nonempty : ∃ v, {v} ∈ K.faces
  zero : ∀ x ∈ (simplicialChains K).gr 0, simplicialAug K x = 0 → ∃ y, (simplicialChains K).d y = x
  pos : ∀ q, ∀ x ∈ (simplicialChains K).gr (q + 1), (simplicialChains K).d x = 0 →
    ∃ y, (simplicialChains K).d y = x

variable {B : Type*} [AddCommGroup B] [Module 𝔽₂ B] {E : GradedComplex B}

/-- The chain map that sends every vertex to the same chain `e` of degree zero and all faces of
positive dimension to zero. -/
def constHom (e : B) (he : e ∈ E.gr 0) : GradedComplex.Hom (simplicialChains K) E where
  toLin := (simplicialAug K).smulRight e
  mem q x hx := by
    rw [LinearMap.smulRight_apply]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Submodule.smul_mem _ _ he
    · rw [simplicialAug_pos K hq x hx, zero_smul]
      exact Submodule.zero_mem _
  comm x := by
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, simplicialAug_d, zero_smul, map_smul,
      E.d_zero e he, smul_zero]

theorem constHom_apply (e : B) (he : e ∈ E.gr 0) (x : K.faces →₀ 𝔽₂) :
    (constHom K e he).toLin x = simplicialAug K x • e := rfl

/-- The identity. -/
def GradedComplex.Hom.id {A : Type*} [AddCommGroup A] [Module 𝔽₂ A] (C : GradedComplex A) :
    GradedComplex.Hom C C := ⟨LinearMap.id, fun _ _ h ↦ h, fun _ ↦ rfl⟩

variable {K} in
theorem cell_vertex_mem {v : V} : cell K {v} ∈ (simplicialChains K).gr 0 :=
  cell_mem_degPart K fun _ ↦ Finset.card_singleton v

variable {K} in
/-- The identity of an acyclic complex is chain homotopic to the constant map to a vertex. -/
theorem IsAcyclicComplex.exists_homotopy (hK : IsAcyclicComplex K) {v : V} (hv : {v} ∈ K.faces) :
    Nonempty (GradedComplex.Homotopy (GradedComplex.Hom.id (simplicialChains K))
      (constHom K (cell K {v}) cell_vertex_mem)) := by
  let c := constHom K (E := simplicialChains K) (cell K {v}) cell_vertex_mem
  have hc : ∀ x, c.toLin x = simplicialAug K x • cell K {v} := fun _ ↦ rfl
  have hv1 : simplicialAug K (cell K {v}) = 1 := by
    rw [simplicialAug_cell hv, ite_eq_left (Finset.card_singleton v)]
  obtain ⟨h, h1, h2⟩ := GradedComplex.exists_nullHomotopy (C := simplicialChains K)
    (E := simplicialChains K) (φ := LinearMap.id + c.toLin)
    (fun q x hx ↦ Submodule.add_mem _ hx (c.mem q x hx)) (fun x ↦ by
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, c.comm]
      rfl)
  refine ⟨⟨h, h1, GradedComplex.hom_ext (C := simplicialChains K)
    (f := (simplicialChains K).d ∘ₗ h + h ∘ₗ (simplicialChains K).d)
    (g := LinearMap.id + c.toLin) fun q x hx ↦ h2 q (fun y hy hd ↦ ?_) x hx⟩⟩
  change ∃ z, _ = y + c.toLin y
  cases q with
  | zero =>
    refine hK.zero _ (Submodule.add_mem _ hy (c.mem 0 y hy)) ?_
    rw [map_add, hc, map_smul, hv1, smul_eq_mul, mul_one, add_self_zero]
  | succ q =>
    rw [hc, simplicialAug_pos K (Nat.succ_pos q) y hy, zero_smul, add_zero]
    exact hK.pos q y hy hd

end Algebra

variable {M V : Type} [TopologicalSpace M] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {a : ∀ q, Finset V → Chain M q} {f : ∀ q, Cochain (M × M) q} {m d : ℕ}

/-- An equivariant cocycle of the diagonal, regarded as an equivariant cocycle on `M × M`. -/
theorem IsEquivCocycle.absolute_mem (hf : IsEquivCocycle (swapMap M) (offDiag M) m f) :
    familyFunctional f m ∈ (squareComplex M).cocycles ⊥ m := by
  have h := hf.familyFunctional_mem (ht := fun z ↦ Prod.swap_swap z)
  exact ⟨⟨fun x hx ↦ by rw [(Submodule.mem_bot _).1 hx, map_zero], h.1.2⟩, h.2⟩

/-- If an acyclic complex `K` has a homological almost embedding in a space with an equivariant
diagonal cocycle of degree `m`, then the class `t^m` of the deleted product is zero. -/
theorem tPow_eq_zero_of_almostEmbedding (hK : IsAcyclicComplex K) (hf : IsEquivDiagonal m f)
    (ha : IsHomologicalAlmostEmbedding K a) :
    InvolutiveComplex.tPow (isAugmentation_deletedAug K) m = 0 := by
  obtain ⟨v, hv⟩ := hK.nonempty
  obtain ⟨h⟩ := hK.exists_homotopy hv
  let c := constHom K (E := simplicialChains K) (cell K {v}) cell_vertex_mem
  let α := chainMapHom ha.bd_eq
  let μ := (shuffleHom M).comp α.square
  let u : (squareComplex M).cocycles ⊥ m := ⟨familyFunctional f m, hf.equiv.absolute_mem⟩
  have h1 := pullback_eq_of_square μ h m ((squareComplex M).cls ⊥ m u)
  rw [InvolutiveComplex.Hom.pullback_cls, InvolutiveComplex.Hom.pullback_cls,
    InvolutiveComplex.cls_eq_cls] at h1
  obtain ⟨w, hw, hd⟩ := h1
  have h2 : ∀ z, familyFunctional f m (μ.toLin (c.square.toLin z)) = squareAug K z := by
    refine LinearMap.congr_fun (f := familyFunctional f m ∘ₗ μ.toLin ∘ₗ c.square.toLin)
      (g := squareAug K) (TensorProduct.ext' fun x y ↦ ?_)
    change familyFunctional f m (shuffleLin M (chainMapLin K a (simplicialAug K x • cell K {v}) ⊗ₜ
      chainMapLin K a (simplicialAug K y • cell K {v}))) = simplicialAug K x * simplicialAug K y
    rw [map_smul, map_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul,
      familyFunctional_pairCell hv hv, ite_eq_left (by rw [Finset.card_singleton]; omega),
      pairValue_vertex hf (ha.isHomologicalEmbedding 0) hv, smul_eq_mul, mul_one]
  refine (InvolutiveComplex.cls_eq_zero _).2 ⟨w ∘ₗ (deletedInclusion K).toLin,
    (deletedInclusion K).comp_mem_cochains bot_le hw, LinearMap.ext (cells_ext fun p ↦ ?_)⟩
  rw [(deletedInclusion K).coboundary_comp, hd]
  have h3 := LinearMap.congr_fun (diagonalFunctional_deleted hf.equiv ha) (Finsupp.single p 1)
  rw [LinearMap.comp_apply, deletedSquare_single] at h3
  change familyFunctional f m (μ.toLin ((GradedComplex.Hom.id (simplicialChains K)).square.toLin
    ((deletedInclusion K).toLin (Finsupp.single p 1)))) +
      familyFunctional f m (μ.toLin (c.square.toLin
        ((deletedInclusion K).toLin (Finsupp.single p 1)))) = _
  rw [h2, deletedInclusion_single]
  refine (congrArg (· + _) h3).trans ((zero_add _).trans ?_)
  rw [← deletedInclusion_single]
  rfl

/-- **Acyclic complexes that are forbidden homological minors.** Let `K` be a simplicial complex
with the homology of a point modulo two, and let `d ≥ 1`. If `t^d ≠ 0` in `H^d(K_Δ/G)`, then `K` has
no homological almost embedding in a manifold of dimension `d` without boundary. -/
theorem not_isHomologicalAlmostEmbedding_of_tPow_ne_zero [T2Space M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (hE : Module.finrank ℝ E = d) (hd : 1 ≤ d) (hK : IsAcyclicComplex K)
    (ht : InvolutiveComplex.tPow (isAugmentation_deletedAug K) d ≠ 0)
    (a : ∀ q, Finset V → Chain M q) : ¬ IsHomologicalAlmostEmbedding K a := by
  intro ha
  obtain ⟨f, h1, h2, h3⟩ := (isDiagonalCocycle_diagonalCocycle
    (exists_isDiagonalCocycle (M := M) (E := E) hE hd)).exists_isEquivCocycle hE hd
  exact ht (tPow_eq_zero_of_almostEmbedding hK ⟨h1, h2, h3⟩ ha)

/-- The version for manifolds of dimension `d + 1` with boundary. -/
theorem not_isHomologicalAlmostEmbedding_of_tPow_ne_zero_of_boundary [T2Space M]
    (hM : IsManifoldWithBoundaryOfDim M d) (hK : IsAcyclicComplex K)
    (ht : InvolutiveComplex.tPow (isAugmentation_deletedAug K) (d + 1) ≠ 0)
    (a : ∀ q, Finset V → Chain M q) : ¬ IsHomologicalAlmostEmbedding K a := by
  intro ha
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar hM
  exact not_isHomologicalAlmostEmbedding_of_tPow_ne_zero (E := EuclideanSpace ℝ (Fin (d + 1)))
    finrank_euclideanSpace_fin (by omega) hK ht _
    (ha.push (collarIncl M d) isClosedEmbedding_collarIncl.injective)

end TopComb.EquivariantDiagonal
