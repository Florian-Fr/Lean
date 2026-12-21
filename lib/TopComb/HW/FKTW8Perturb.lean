module

public import TopComb.HW.FKTW8Rel
public import TopComb.HW.ReapproxLin

@[expose] public section

/-!
# Step B of Weber's theorem: the perturbation restoring general position (W8.2)

After a move of
Lemma 6, the values of `f` at the vertices of a subdivision that lie in the open face `σ` are moved
by a small amount, generically relative to the fixed values. This restores general position
on every pair involving `σ` and keeps what is injective or disjoint on pairs of
simplices of the subdivision.

* `IsSubdiv.refine`, `exists_subdiv_affOn_full`: a subdivision on which `f` is affine and in which
  the boundary of every face of `K` is full (the cells `minCone σ i` of `face σ` where the `i`-th
  coordinate is the smallest one are subdivided).
* `dense_relGeneric`: values at the points off `V₀` generic relative to the fixed values on `V₀`
  are dense (a relative form of `dense_generic`); `dense_relGeneric_vertexGeneric`: also vertex
  generic among themselves.
* `eventually_injPair`, `eventually_disjoint_image`: injectivity of an affine map on two simplices
  of a complex, and disjointness of their images, survive small moves of the vertex values (the
  lower bound `exists_lowerBound_sub`, injectivity is open).

The perturbation itself, `exists_genPos_perturb`, is assembled in `HW/FKTW8PerturbMain.lean`.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Subdivisions in which the boundaries of the faces are full -/

/-- The part of `face σ` where the `i`-th coordinate is the smallest one on `σ`. -/
def minCone (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) : Set (Fin (N + 1) → ℝ) :=
  face σ ∩ {x | ∀ j : σ, x i - x j ≤ 0}

theorem isConvexPolyhedron_minCone (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    TauCeti.IsConvexPolyhedron (minCone σ i) := by
  let g : σ → ((Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) j.1).toContinuousAffineMap
  have h : {x : Fin (N + 1) → ℝ | ∀ j : σ, x i - x j ≤ 0} = {x | ∀ j, g j x ≤ 0} := by
    ext x
    simp [g]
  exact (isConvexPolyhedron_face σ).inter (h ▸ TauCeti.isConvexPolyhedron_setOf_forall g)

/-- Every point of `face σ` lies in a cell `minCone σ i`. -/
theorem exists_minCone {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) : ∃ i ∈ σ, x ∈ minCone σ i := by
  obtain ⟨i, hi, hmin⟩ := σ.exists_min_image (fun j => x j) hσ
  exact ⟨i, hi, hx, fun j => sub_nonpos.2 (hmin j j.2)⟩

/-- A point of `minCone σ i` on a facet of `σ` lies on the facet opposite to `i`. -/
theorem mem_facet_of_minCone {σ : Finset (Fin (N + 1))} {i j : Fin (N + 1)} (hj : j ∈ σ)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ minCone σ i) (hxj : x ∈ face (σ.erase j)) :
    x ∈ face (σ.erase i) := by
  have hxj0 : x j = 0 := by
    by_contra h
    have := hxj.2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
    exact Finset.notMem_erase j σ this
  have hxi : x i = 0 :=
    le_antisymm (by linarith [hx.2 ⟨j, hj⟩]) (hx.1.1.1 i)
  refine ⟨hx.1.1, fun k hk => ?_⟩
  have hk0 : x k ≠ 0 := (Finset.mem_filter.1 hk).2
  exact Finset.mem_erase.2 ⟨fun h => hk0 (h ▸ hxi), hx.1.2 hk⟩

/-- **Fullness from the cells.** If `L` subdivides the cells `minCone σ i`, a simplex of `L` in
`face σ` with its vertices on the boundary of `σ` lies in a facet of `σ`. -/
theorem exists_facet_of_isSubOf_minCone {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    {σ : Finset (Fin (N + 1))} (hL : ∀ i ∈ σ, PLGen.IsSubOf L (minCone σ i))
    {α : Finset (Fin (N + 1) → ℝ)} (hα : α ∈ L.faces)
    (hαv : ∀ v ∈ α, ∃ j ∈ σ, v ∈ face (σ.erase j))
    (hασ : convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ) :
    ∃ i ∈ σ, convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face (σ.erase i) := by
  obtain ⟨x, hx⟩ : (intrinsicInterior ℝ (convexHull ℝ (α : Set (Fin (N + 1) → ℝ)))).Nonempty :=
    Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ((Finset.coe_nonempty.2 (L.nonempty_of_mem_faces hα)).convexHull)
  have hxσ := hασ (intrinsicInterior_subset hx)
  have hσne : σ.Nonempty := by
    rcases σ.eq_empty_or_nonempty with h | h
    · rw [h, face_empty_eq] at hxσ
      exact absurd hxσ (Set.notMem_empty x)
    · exact h
  obtain ⟨i, hi, hxi⟩ := exists_minCone hσne hxσ
  have hsub := hL i hi α hα ⟨x, hx, hxi⟩
  refine ⟨i, hi, (isConvexPolyhedron_face _).convex.convexHull_subset_iff.2 fun v hv => ?_⟩
  obtain ⟨j, hj, hvj⟩ := hαv v hv
  exact mem_facet_of_minCone hj (hsub (subset_convexHull ℝ _ hv)) hvj

/-- **Refining a subdivision** so that it also subdivides finitely many convex polyhedra. -/
theorem IsSubdiv.refine {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {κ : Type*} [Finite κ] (D : κ → Set (Fin (N + 1) → ℝ))
    (hD : ∀ k, TauCeti.IsConvexPolyhedron (D k)) :
    ∃ L' : SimplicialComplex ℝ (Fin (N + 1) → ℝ), IsSubdiv K L' ∧
      (∀ s ∈ L'.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆
        convexHull ℝ (t : Set (Fin (N + 1) → ℝ))) ∧ ∀ k, PLGen.IsSubOf L' (D k) := by
  classical
  have : Finite L.faces := hL.finite.to_subtype
  let C : L.faces → Set (Fin (N + 1) → ℝ) := fun t => convexHull ℝ (t.1 : Set _)
  let κK := {σ : Finset (Fin (N + 1)) // σ ∈ K.faces}
  let D' : κK ⊕ κ → Set (Fin (N + 1) → ℝ) := Sum.elim (fun σ => face σ.1) D
  obtain ⟨L', hL'f, hL's, hL'C, hL'D⟩ := PLGen.exists_triangulation_cells C
    (fun t => Set.Finite.isCompact_convexHull (𝕜 := ℝ) t.1.finite_toSet)
    (fun t => (L.indep t.2).isConvexPolyhedron_convexHull) D'
    (by rintro (σ | k); exacts [isConvexPolyhedron_face σ.1, hD k])
  have hU : (⋃ t, C t) = L.space := by
    ext x
    simp [C, SimplicialComplex.mem_space_iff]
  refine ⟨L', ⟨hL'f, hL's.trans (hU.trans hL.space_eq), fun σ hσ => hL'D (Sum.inl ⟨σ, hσ⟩)⟩,
    fun s hs => ?_, fun k => hL'D (Sum.inr k)⟩
  obtain ⟨x, hx⟩ : (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (N + 1) → ℝ)))).Nonempty :=
    Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ((Finset.coe_nonempty.2 (L'.nonempty_of_mem_faces hs)).convexHull)
  have hxL : x ∈ ⋃ t, C t := by
    rw [← hL's]
    exact L'.convexHull_subset_space hs (intrinsicInterior_subset hx)
  obtain ⟨t, hxt⟩ := mem_iUnion.1 hxL
  exact ⟨t.1, t.2, hL'C t s hs ⟨x, hx, hxt⟩⟩

/-- An affine map on the simplices of `L` is affine on the simplices of a refinement. -/
theorem AffOn.of_refine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L L' : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    (h : ∀ s ∈ L'.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    AffOn L' f := fun s hs => by
  obtain ⟨t, ht, hst⟩ := h s hs
  obtain ⟨A, hA⟩ := hf t ht
  exact ⟨A, hA.mono hst⟩

/-- **B1 with full boundaries.** A PL map on `|K|` is affine on the simplices of a subdivision in
which, for every face `σ` of `K`, a simplex in `face σ` with its vertices on the boundary of `σ`
lies in a facet of `σ`. -/
theorem exists_subdiv_affOn_full {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) :
    ∃ L : SimplicialComplex ℝ (Fin (N + 1) → ℝ), IsSubdiv K L ∧ AffOn L f ∧
      ∀ σ ∈ K.faces, ∀ α ∈ L.faces, (∀ v ∈ α, ∃ j ∈ σ, v ∈ face (σ.erase j)) →
        convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ →
        ∃ i ∈ σ, convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face (σ.erase i) := by
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf
  let κ := {σ : Finset (Fin (N + 1)) // σ ∈ K.faces} × Fin (N + 1)
  obtain ⟨L', hL', href, hsub⟩ := hL.refine (κ := κ) (fun p => minCone p.1.1 p.2)
    fun p => isConvexPolyhedron_minCone _ _
  exact ⟨L', hL', hfL.of_refine href, fun σ hσ α hα hαv hασ =>
    exists_facet_of_isSubOf_minCone (fun i _ => hsub (⟨σ, hσ⟩, i)) hα hαv hασ⟩

/-- **B1 with full boundaries, along given convex polyhedra** (`exists_subdiv_affOn_full`, and
each `D k` a union of closed simplices of the subdivision). -/
theorem exists_subdiv_affOn_full_cells {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) {κ : Type*} [Finite κ] (D : κ → Set (Fin (N + 1) → ℝ))
    (hD : ∀ k, TauCeti.IsConvexPolyhedron (D k)) :
    ∃ L : SimplicialComplex ℝ (Fin (N + 1) → ℝ), IsSubdiv K L ∧ AffOn L f ∧
      (∀ σ ∈ K.faces, ∀ α ∈ L.faces, (∀ v ∈ α, ∃ j ∈ σ, v ∈ face (σ.erase j)) →
        convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face σ →
        ∃ i ∈ σ, convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ face (σ.erase i)) ∧
      ∀ k, PLGen.IsSubOf L (D k) := by
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf
  let κ' := {σ : Finset (Fin (N + 1)) // σ ∈ K.faces} × Fin (N + 1)
  obtain ⟨L', hL', href, hsub⟩ := hL.refine (κ := κ' ⊕ κ)
    (Sum.elim (fun p => minCone p.1.1 p.2) D)
    (by rintro (p | k); exacts [isConvexPolyhedron_minCone _ _, hD k])
  exact ⟨L', hL', hfL.of_refine href, fun σ hσ α hα hαv hασ =>
    exists_facet_of_isSubOf_minCone (fun i _ => hsub (.inl (⟨σ, hσ⟩, i))) hα hαv hασ,
    fun k => hsub (.inr k)⟩

/-! ### Relatively generic values are dense -/

section Dense

open Matrix in
/-- **Independence modulo a subspace is generic.** If the vectors `v z i` depend affinely and
continuously on `z` and are linearly independent modulo `U` for one `z₁`, they are so for a dense
open set of `z`. -/
theorem exists_open_dense_linIndep_mod {Z : Type*} [TopologicalSpace Z] [AddCommGroup Z]
    [Module ℝ Z] [ContinuousAdd Z] [ContinuousSMul ℝ Z] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℝ (Fin d → ℝ)) (v : Z → ι → Fin d → ℝ) (hv : ∀ i, Continuous fun z => v z i)
    (haff : ∀ z₀ z₁ : Z, ∀ τ : ℝ, ∀ i,
      v (z₀ + τ • (z₁ - z₀)) i = v z₀ i + τ • (v z₁ i - v z₀ i))
    {z₁ : Z} (h₁ : ∀ c : ι → ℝ, ∑ i, c i • v z₁ i ∈ U → c = 0) :
    ∃ O : Set Z, IsOpen O ∧ Dense O ∧ ∀ z ∈ O, ∀ c : ι → ℝ, ∑ i, c i • v z i ∈ U → c = 0 := by
  classical
  let Q := (Fin d → ℝ) ⧸ U
  let b := Module.finBasis ℝ Q
  let π : (Fin d → ℝ) →ₗ[ℝ] (Fin (finrank ℝ Q) → ℝ) := b.equivFun.toLinearMap ∘ₗ U.mkQ
  have hπ : ∀ x, π x = 0 ↔ x ∈ U := fun x => by
    rw [show π x = b.equivFun (U.mkQ x) from rfl, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hπc : Continuous π := LinearMap.continuous_of_finiteDimensional π
  let M : Z → Matrix (Fin (finrank ℝ Q)) ι ℝ := fun z => Matrix.of fun r i => π (v z i) r
  let A : Z → Matrix ι ι ℝ := fun z => (M z₁).transpose * M z
  have hMc : ∀ z c, M z *ᵥ c = π (∑ i, c i • v z i) := fun z c => by
    funext r
    simp [M, Matrix.mulVec, dotProduct, map_sum, mul_comm]
  have hkey : ∀ z, (A z).det ≠ 0 → ∀ c : ι → ℝ, ∑ i, c i • v z i ∈ U → c = 0 := by
    intro z hz c hc
    have h0 : M z *ᵥ c = 0 := by rw [hMc, (hπ _).2 hc]
    have h1 : A z *ᵥ c = 0 := by
      simp only [A, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    by_contra hne
    exact hz (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hne, h1⟩)
  have hA1 : (A z₁).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hM : M z₁ *ᵥ c = 0 := by
      have : c ⬝ᵥ (A z₁ *ᵥ c) = 0 := by rw [hAc, dotProduct_zero]
      simp only [A] at this
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
      exact dotProduct_self_eq_zero.1 this
    rw [hMc] at hM
    exact hc (h₁ c ((hπ _).1 hM))
  have hAc : Continuous A := by
    refine continuous_const.matrix_mul ?_
    refine continuous_pi fun r => continuous_pi fun i => ?_
    exact (continuous_apply r).comp (hπc.comp (hv i))
  refine ⟨{z | (A z).det ≠ 0}, isOpen_ne_fun hAc.matrix_det continuous_const,
    PLApprox.dense_det_ne_zero A (fun y₀ y₂ τ i j => ?_) hA1, fun z hz => hkey z hz⟩
  simp only [A, M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, haff, map_add,
    map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

/-- **A witness**: `m` vectors linearly independent modulo `U`, if `dim U + m ≤ d`. -/
theorem exists_linIndep_mod {ι : Type*} [Fintype ι] (U : Submodule ℝ (Fin d → ℝ))
    (h : finrank ℝ U + Fintype.card ι ≤ d) :
    ∃ w : ι → Fin d → ℝ, ∀ c : ι → ℝ, ∑ i, c i • w i ∈ U → c = 0 := by
  classical
  obtain ⟨W, hW⟩ := U.exists_isCompl
  have hfin := Submodule.finrank_add_eq_of_isCompl hW
  rw [Module.finrank_fin_fun] at hfin
  let b := Module.finBasis ℝ W
  obtain ⟨j⟩ : Nonempty (ι ↪ Fin (finrank ℝ W)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨fun i => (b (j i) : Fin d → ℝ), fun c hc => ?_⟩
  have hW' : ∑ i, c i • (b (j i) : Fin d → ℝ) ∈ W :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b (j i)).2
  have h0 : ∑ i, c i • (b (j i) : Fin d → ℝ) = 0 :=
    (Submodule.disjoint_def.1 hW.disjoint) _ hc hW'
  have hli := b.linearIndependent.comp j j.injective
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  refine hli c (Subtype.ext ?_) i
  simpa [Submodule.coe_sum] using h0

open Classical in
/-- The values with those on `V₀` fixed to `f` and the others given by `Z`. -/
def relVals {E : Type*} (Vf : Finset E) (V₀ : Set E) (f : E → Fin d → ℝ) (Z : Vf → Fin d → ℝ)
    (e : E) :
    Fin d → ℝ :=
  if e ∈ V₀ then f e else extV Vf Z e

theorem relVals_affine {E : Type*} (Vf : Finset E) (V₀ : Set E) (f : E → Fin d → ℝ)
    (z₀ z₁ : Vf → Fin d → ℝ) (τ : ℝ) (e : E) :
    relVals Vf V₀ f (z₀ + τ • (z₁ - z₀)) e =
      relVals Vf V₀ f z₀ e + τ • (relVals Vf V₀ f z₁ e - relVals Vf V₀ f z₀ e) := by
  classical
  unfold relVals extV
  split_ifs <;> simp

theorem continuous_relVals {E : Type*} (Vf : Finset E) (V₀ : Set E) (f : E → Fin d → ℝ) (e : E) :
    Continuous fun Z : Vf → Fin d → ℝ => relVals Vf V₀ f Z e := by
  classical
  unfold relVals extV
  split_ifs
  exacts [continuous_const, continuous_apply _, continuous_const]

/-- **Relatively generic values, generic among themselves, are dense.** For finite `Vf`, the
`Z` for which the values `relVals` at points of `Vf` off `V₀` are generic relative to those at
points of `Vf ∩ V₀` and vertex generic among themselves form a dense set. -/
theorem dense_relGeneric_vertexGeneric {E : Type*} [DecidableEq E] (Vf : Finset E) (V₀ : Set E)
    (f : E → Fin d → ℝ) :
    Dense {Z : Vf → Fin d → ℝ |
      RelGeneric (↑Vf ∩ V₀) (↑Vf \ V₀) (relVals Vf V₀ f Z) ∧
        VertexGeneric (↑Vf \ V₀) (relVals Vf V₀ f Z)} := by
  classical
  -- the conditions, indexed by pairs `(S₀, S₁)` of subsets of `Vf`
  let Pairs : Finset (Finset E × Finset E) := Vf.powerset ×ˢ Vf.powerset
  have hO : ∀ p ∈ Pairs, ∃ O : Set (Vf → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ Z ∈ O,
      ((p.1 : Set E) ⊆ V₀ → (p.2 : Set E) ⊆ (V₀ᶜ) →
        (finrank ℝ (vectorSpan ℝ (f '' (p.1 : Set E))) + #p.2 ≤ d ∨ (p.1 = ∅ ∧ #p.2 ≤ d + 1)) →
        ∀ w : E → ℝ, ∑ e ∈ p.1 ∪ p.2, w e = 0 →
        ∑ e ∈ p.1 ∪ p.2, w e • relVals Vf V₀ f Z e = 0 → ∀ e ∈ p.2, w e = 0) := by
    rintro ⟨S₀, S₁⟩ hp
    obtain ⟨hS₀, hS₁⟩ := Finset.mem_product.1 hp
    simp only [Finset.mem_powerset] at hS₀ hS₁
    dsimp only
    by_cases hc : (S₀ : Set E) ⊆ V₀ ∧ (S₁ : Set E) ⊆ V₀ᶜ ∧
      (finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ ≤ d ∨ (S₀ = ∅ ∧ #S₁ ≤ d + 1))
    swap
    · exact ⟨univ, isOpen_univ, dense_univ, fun Z _ h0 h1 h2 => absurd ⟨h0, h1, h2⟩ hc⟩
    obtain ⟨h0, h1, h2⟩ := hc
    have hdis : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun e he he' => h1 he' (h0 he)
    have hval₁ : ∀ Z, ∀ e (he : e ∈ S₁), relVals Vf V₀ f Z e = Z ⟨e, hS₁ he⟩ := fun Z e he => by
      have h1e : e ∉ V₀ := h1 he
      simp [relVals, extV, h1e, hS₁ he]
    have hval₀ : ∀ Z, ∀ e ∈ S₀, relVals Vf V₀ f Z e = f e := fun Z e he => by
      simp [relVals, h0 he]
    rcases S₀.eq_empty_or_nonempty with hS₀e | ⟨e₀, he₀⟩
    · -- `S₀ = ∅`: the values on `S₁` are affinely independent
      subst hS₀e
      rcases S₁.eq_empty_or_nonempty with hS₁e | ⟨e₁, he₁⟩
      · exact ⟨univ, isOpen_univ, dense_univ, fun Z _ _ _ _ w _ _ e he => by simp [hS₁e] at he⟩
      let ι := {e // e ∈ S₁.erase e₁}
      let v : (Vf → Fin d → ℝ) → ι → Fin d → ℝ := fun Z i =>
        relVals Vf V₀ f Z i.1 - relVals Vf V₀ f Z e₁
      have hcard : finrank ℝ (⊥ : Submodule ℝ (Fin d → ℝ)) + Fintype.card ι ≤ d := by
        have hι : Fintype.card ι = #S₁ - 1 := by simp [ι, Finset.card_erase_of_mem he₁]
        have h2' : finrank ℝ (vectorSpan ℝ (f '' ((∅ : Finset E) : Set E))) = 0 := by simp
        have hS₁le : #S₁ ≤ d + 1 := by
          rcases h2 with h2 | h2
          · rw [h2'] at h2; omega
          · exact h2.2
        rw [finrank_bot, hι]
        omega
      obtain ⟨w₁, hw₁⟩ := exists_linIndep_mod (⊥ : Submodule ℝ (Fin d → ℝ)) hcard
      let Z₁ : Vf → Fin d → ℝ := fun x => if h : x.1 ∈ S₁.erase e₁ then w₁ ⟨x.1, h⟩ else 0
      obtain ⟨O, hOo, hOd, hOk⟩ := exists_open_dense_linIndep_mod ⊥ v
        (fun i => (continuous_relVals _ _ _ _).sub (continuous_relVals _ _ _ _))
        (fun z₀ z₂ τ i => by
          simp only [v, relVals_affine]
          module)
        (z₁ := Z₁) (fun c hc => by
          refine hw₁ c ?_
          convert hc using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hi1 := Finset.mem_erase.1 i.2
          show w₁ i = relVals Vf V₀ f Z₁ i.1 - relVals Vf V₀ f Z₁ e₁
          rw [hval₁ Z₁ _ hi1.2, hval₁ Z₁ _ he₁]
          simp only [Z₁, i.2, ↓reduceDIte, Finset.notMem_erase e₁ S₁, sub_zero, Subtype.coe_eta])
      refine ⟨O, hOo, hOd, fun Z hZ _ _ _ w hw0 hw e he => ?_⟩
      simp only [Finset.empty_union] at hw0 hw
      have hsum : ∑ i : ι, w i.1 • v Z i = 0 := by
        rw [Finset.sum_coe_sort (S₁.erase e₁) (fun e => w e • (relVals Vf V₀ f Z e -
          relVals Vf V₀ f Z e₁))]
        rw [Finset.sum_erase _ (by simp), Finset.sum_congr rfl fun e _ => smul_sub _ _ _,
          Finset.sum_sub_distrib, ← Finset.sum_smul, hw0, zero_smul, sub_zero, hw]
      have hc := hOk Z hZ (fun i => w i.1) (by rw [hsum]; exact Submodule.zero_mem _)
      have hrest : ∀ e ∈ S₁.erase e₁, w e = 0 := fun e he' => congrFun hc ⟨e, he'⟩
      by_cases hee : e = e₁
      · subst hee
        rw [← Finset.add_sum_erase _ _ he₁, Finset.sum_eq_zero hrest, add_zero] at hw0
        exact hw0
      · exact hrest e (Finset.mem_erase.2 ⟨hee, he⟩)
    · -- `S₀ ≠ ∅`: the differences to `f e₀` are independent modulo `vectorSpan f(S₀)`
      set U := vectorSpan ℝ (f '' (S₀ : Set E)) with hU
      let ι := {e // e ∈ S₁}
      let v : (Vf → Fin d → ℝ) → ι → Fin d → ℝ := fun Z i => relVals Vf V₀ f Z i.1 - f e₀
      have h2 : finrank ℝ (vectorSpan ℝ (f '' (S₀ : Set E))) + #S₁ ≤ d := by
        rcases h2 with h2 | h2
        · exact h2
        · rw [h2.1] at he₀; simp at he₀
      have hcard : finrank ℝ U + Fintype.card ι ≤ d := by simpa [ι] using h2
      obtain ⟨w₁, hw₁⟩ := exists_linIndep_mod U hcard
      let Z₁ : Vf → Fin d → ℝ := fun x => if h : x.1 ∈ S₁ then f e₀ + w₁ ⟨x.1, h⟩ else 0
      obtain ⟨O, hOo, hOd, hOk⟩ := exists_open_dense_linIndep_mod U v
        (fun i => (continuous_relVals _ _ _ _).sub continuous_const)
        (fun z₀ z₂ τ i => by
          simp only [v, relVals_affine]
          module)
        (z₁ := Z₁) (fun c hc => by
          refine hw₁ c ?_
          convert hc using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          show w₁ i = relVals Vf V₀ f Z₁ i.1 - f e₀
          rw [hval₁ Z₁ _ i.2]
          simp [Z₁, i.2])
      refine ⟨O, hOo, hOd, fun Z hZ _ _ _ w hw0 hw e he => ?_⟩
      rw [Finset.sum_union hdis] at hw0 hw
      have hmem : ∑ i : ι, w i.1 • v Z i ∈ U := by
        have e1 : ∑ i : ι, w i.1 • v Z i =
            -∑ e ∈ S₀, w e • (f e - f e₀) := by
          rw [Finset.sum_coe_sort S₁ (fun e => w e • (relVals Vf V₀ f Z e - f e₀))]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          rw [Finset.sum_congr rfl fun e he => by rw [hval₀ Z e he]] at hw
          have hw0' : ∑ e ∈ S₁, w e = -∑ e ∈ S₀, w e := by linear_combination hw0
          have hw' : ∑ e ∈ S₁, w e • relVals Vf V₀ f Z e = -∑ e ∈ S₀, w e • f e := by
            rw [eq_neg_iff_add_eq_zero, add_comm]; exact hw
          rw [hw', hw0', neg_smul]
          abel
        rw [e1]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_)
        rw [← vsub_eq_sub]
        exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem f he) (Set.mem_image_of_mem f he₀)
      exact congrFun (hOk Z hZ (fun i => w i.1) hmem) ⟨e, he⟩
  choose! O hOo hOd hOk using hO
  refine (PLApprox.dense_biInter_finset Pairs hOo hOd).mono fun Z hZ => ⟨?_, ?_⟩
  · intro S₀ S₁ h0 h1 hdis hc
    have hp : (S₀, S₁) ∈ Pairs := Finset.mem_product.2
      ⟨Finset.mem_powerset.2 fun e he => (h0 he).1, Finset.mem_powerset.2 fun e he => (h1 he).1⟩
    have hval₀ : ∀ e ∈ S₀, relVals Vf V₀ f Z e = f e := fun e he => by
      simp [relVals, (h0 he).2]
    have hS : f '' (S₀ : Set E) = relVals Vf V₀ f Z '' (S₀ : Set E) :=
      Set.image_congr fun e he => (hval₀ e he).symm
    exact hOk _ hp Z (mem_iInter₂.1 hZ _ hp) (fun e he => (h0 he).2) (fun e he => (h1 he).2)
      (Or.inl (by rw [hS]; exact hc))
  · intro S hS hc w hw0 hw e he
    have hp : ((∅ : Finset E), S) ∈ Pairs := Finset.mem_product.2
      ⟨Finset.mem_powerset.2 (Finset.empty_subset _),
        Finset.mem_powerset.2 fun e he => (hS he).1⟩
    exact hOk _ hp Z (mem_iInter₂.1 hZ _ hp) (by simp) (fun e he => (hS he).2)
      (Or.inr ⟨rfl, hc⟩) w (by simpa using hw0) (by simpa using hw) e he

/-- **Relatively generic values are dense.** For finite `Vf`, the `Z` for which the values
`relVals` at points of `Vf` off `V₀` are generic relative to those at points of `Vf ∩ V₀` form a
dense set. -/
theorem dense_relGeneric {E : Type*} [DecidableEq E] (Vf : Finset E) (V₀ : Set E)
    (f : E → Fin d → ℝ) :
    Dense {Z : Vf → Fin d → ℝ |
      RelGeneric (↑Vf ∩ V₀) (↑Vf \ V₀) (relVals Vf V₀ f Z)} :=
  (dense_relGeneric_vertexGeneric Vf V₀ f).mono fun _ hZ => by exact hZ.1

end Dense

/-! ### Injectivity and disjointness survive small moves of the vertex values -/

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weights of a point of a simplex of `L` are unique. -/
theorem weights_eq_of_sum_eq {L : SimplicialComplex ℝ E} {α : Finset E} (hα : α ∈ L.faces)
    {a c : E → ℝ} (ha1 : ∑ e ∈ α, a e = 1) (hc1 : ∑ e ∈ α, c e = 1)
    (h : ∑ e ∈ α, a e • e = ∑ e ∈ α, c e • e) : ∀ e ∈ α, a e = c e := by
  intro e he
  refine sub_eq_zero.1 ((L.indep hα).eq_zero_of_sum_eq_zero_subtype
    (w := fun e => a e - c e) ?_ ?_ e he)
  · simp [Finset.sum_sub_distrib, ha1, hc1]
  · simp [sub_smul, Finset.sum_sub_distrib, h]

/-- A coincidence of points of two simplices of `L` has the same weights. -/
theorem weights_eq_of_eq [DecidableEq E] {L : SimplicialComplex ℝ E} {α β : Finset E}
    (hα : α ∈ L.faces) (hβ : β ∈ L.faces) {a b : E → ℝ} (ha0 : ∀ e, 0 ≤ a e)
    (haα : ∀ e ∉ α, a e = 0) (ha1 : ∑ e ∈ α, a e = 1) (hb0 : ∀ e, 0 ≤ b e)
    (hbβ : ∀ e ∉ β, b e = 0) (hb1 : ∑ e ∈ β, b e = 1)
    (h : ∑ e ∈ α, a e • e = ∑ e ∈ β, b e • e) : ∀ e, a e = b e := by
  have hxα : ∑ e ∈ α, a e • e ∈ convexHull ℝ (α : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun e _ => ha0 e) ha1 fun e he => subset_convexHull ℝ _ he
  have hxβ : ∑ e ∈ β, b e • e ∈ convexHull ℝ (β : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun e _ => hb0 e) hb1 fun e he => subset_convexHull ℝ _ he
  have hx : ∑ e ∈ α, a e • e ∈ convexHull ℝ ((α ∩ β : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← L.convexHull_inter_convexHull hα hβ]
    exact ⟨hxα, h ▸ hxβ⟩
  obtain ⟨c, -, hcγ, hc1, hcx⟩ := exists_weights hx
  have hcα : ∀ e ∉ α, c e = 0 := fun e he => hcγ e fun h' => he (Finset.mem_inter.1 h').1
  have hcβ : ∀ e ∉ β, c e = 0 := fun e he => hcγ e fun h' => he (Finset.mem_inter.1 h').2
  have hγα : α ∩ β ⊆ α := Finset.inter_subset_left
  have hγβ : α ∩ β ⊆ β := Finset.inter_subset_right
  have hcαx : ∑ e ∈ α, c e • e = ∑ e ∈ α, a e • e := by
    rw [← sum_eq_of_subset hγα (g := fun e => c e • e) (fun e he => by
      rw [hcγ e he, zero_smul]), hcx]
  have hcβx : ∑ e ∈ β, c e • e = ∑ e ∈ α, a e • e := by
    rw [← sum_eq_of_subset hγβ (g := fun e => c e • e) (fun e he => by
      rw [hcγ e he, zero_smul]), hcx]
  have hac := weights_eq_of_sum_eq hα ha1 (c := c)
    (by rw [← sum_eq_of_subset hγα hcγ]; exact hc1) hcαx.symm
  have hbc := weights_eq_of_sum_eq hβ hb1 (c := c)
    (by rw [← sum_eq_of_subset hγβ hcγ]; exact hc1) (hcβx.trans h).symm
  intro e
  by_cases heα : e ∈ α
  · by_cases heβ : e ∈ β
    · rw [hac e heα, hbc e heβ]
    · rw [hac e heα, hcβ e heβ, hbβ e heβ]
  · rw [haα e heα]
    by_cases heβ : e ∈ β
    · rw [hbc e heβ, hcα e heα]
    · rw [hbβ e heβ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Sums over a finset as sums over an enumeration. -/
theorem sum_comp_equiv {V : Finset E} {n : ℕ} (eqv : Fin n ≃ V) {Mo : Type*} [AddCommMonoid Mo]
    (F : E → Mo) : ∑ k, F (eqv k) = ∑ e ∈ V, F e := by
  rw [← Finset.sum_coe_sort V F]
  exact Fintype.sum_equiv eqv _ _ fun _ => rfl

/-- **Small vertex moves move the points of a simplex little.** -/
theorem norm_sub_le_of_affOn {L : SimplicialComplex ℝ E} {f g : E → Fin d → ℝ}
    (hf : AffOn L f) (hg : AffOn L g) {α : Finset E} (hα : α ∈ L.faces) {δ : ℝ}
    (hδ : ∀ v ∈ α, ‖g v - f v‖ ≤ δ) {x : E} (hx : x ∈ convexHull ℝ (α : Set E)) :
    ‖g x - f x‖ ≤ δ := by
  obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hx
  rw [eq_sum_of_affOn hg hα ha0 ha1, eq_sum_of_affOn hf hα ha0 ha1, ← Finset.sum_sub_distrib]
  calc ‖∑ e ∈ α, (a e • g e - a e • f e)‖ ≤ ∑ e ∈ α, a e * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ha0 e)]
        exact mul_le_mul_of_nonneg_left (hδ e he) (ha0 e)
    _ = δ := by rw [← Finset.sum_mul, ha1, one_mul]

/-- **Injectivity on two simplices survives small vertex moves** (injectivity is open; the lower
bound `exists_lowerBound_sub` in barycentric coordinates of `α ∪ β`). -/
theorem eventually_injPair [DecidableEq E] {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) {α β : Finset E} (hα : α ∈ L.faces) (hβ : β ∈ L.faces)
    (hinj : ∀ x ∈ convexHull ℝ (α : Set E), ∀ y ∈ convexHull ℝ (β : Set E), f x = f y → x = y) :
    ∃ δ > 0, ∀ g : E → Fin d → ℝ, AffOn L g → (∀ v ∈ α ∪ β, ‖g v - f v‖ ≤ δ) →
      ∀ x ∈ convexHull ℝ (α : Set E), ∀ y ∈ convexHull ℝ (β : Set E), g x = g y → x = y := by
  classical
  set V := α ∪ β with hVdef
  have hVne : V.Nonempty := (L.nonempty_of_mem_faces hα).mono Finset.subset_union_left
  set M := #V - 1 with hMdef
  have hM : #V = M + 1 := by have := hVne.card_pos; omega
  let eqv : Fin (M + 1) ≃ V := (V.equivFin.trans (finCongr hM)).symm
  let vv : Fin (M + 1) → E := fun k => eqv k
  have hvvV : ∀ k, vv k ∈ V := fun k => (eqv k).2
  let s : Finset (Fin (M + 1)) := univ.filter fun k => vv k ∈ α
  let t : Finset (Fin (M + 1)) := univ.filter fun k => vv k ∈ β
  have hsum : ∀ F : E → ℝ, ∑ k, F (vv k) = ∑ e ∈ V, F e := fun F => sum_comp_equiv eqv F
  have hsumD : ∀ F : E → Fin d → ℝ, ∑ k, F (vv k) = ∑ e ∈ V, F e := fun F =>
    sum_comp_equiv eqv F
  -- weights give coordinates
  have hcoord : ∀ {γ : Finset E} {r : Finset (Fin (M + 1))}, γ ⊆ V →
      (∀ k, k ∈ r ↔ vv k ∈ γ) → ∀ {a : E → ℝ}, (∀ e, 0 ≤ a e) → (∀ e ∉ γ, a e = 0) →
      ∑ e ∈ γ, a e = 1 → (fun k => a (vv k)) ∈ face r := by
    intro γ r hγV hr a ha0 haγ ha1
    refine ⟨⟨fun k => ha0 _, ?_⟩, fun k hk => ?_⟩
    · show ∑ k, a (vv k) = 1
      rw [hsum a, ← sum_eq_of_subset hγV haγ, ha1]
    · have hk0 : a (vv k) ≠ 0 := (Finset.mem_filter.1 hk).2
      exact (hr k).2 (by by_contra h; exact hk0 (haγ _ h))
  -- coordinates give weights
  have hweights : ∀ {γ : Finset E} {r : Finset (Fin (M + 1))}, γ ⊆ V →
      (∀ k, k ∈ r ↔ vv k ∈ γ) → ∀ u ∈ face r, ∃ a : E → ℝ, (∀ e, 0 ≤ a e) ∧
        (∀ e ∉ γ, a e = 0) ∧ ∑ e ∈ γ, a e = 1 ∧ ∀ k, a (vv k) = u k := by
    intro γ r hγV hr u hu
    let a : E → ℝ := fun e => if h : e ∈ V then u (eqv.symm ⟨e, h⟩) else 0
    have hav : ∀ k, a (vv k) = u k := fun k => by simp [a, vv, hvvV k]
    have haγ : ∀ e ∉ γ, a e = 0 := fun e he => by
      by_cases h : e ∈ V
      · have hk : vv (eqv.symm ⟨e, h⟩) = e := by simp [vv]
        simp only [a, h, ↓reduceDIte]
        by_contra h0
        have := hu.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
        exact he (hk ▸ (hr _).1 this)
      · simp [a, h]
    refine ⟨a, fun e => ?_, haγ, ?_, hav⟩
    · by_cases h : e ∈ V
      · simp only [a, h, ↓reduceDIte]; exact hu.1.1 _
      · simp [a, h]
    · rw [sum_eq_of_subset hγV haγ, ← hsum a]
      simp only [hav]
      exact hu.1.2
  have hs : ∀ k, k ∈ s ↔ vv k ∈ α := fun k => by simp [s]
  have ht : ∀ k, k ∈ t ↔ vv k ∈ β := fun k => by simp [t]
  have hαV : α ⊆ V := Finset.subset_union_left
  have hβV : β ⊆ V := Finset.subset_union_right
  -- the values of an affine map through coordinates
  have hval : ∀ {γ : Finset E}, γ ∈ L.faces → γ ⊆ V → ∀ {h : E → Fin d → ℝ}, AffOn L h →
      ∀ {a : E → ℝ}, (∀ e, 0 ≤ a e) → (∀ e ∉ γ, a e = 0) → ∑ e ∈ γ, a e = 1 →
      h (∑ e ∈ γ, a e • e) = affMap (fun k => h (vv k)) (fun k => a (vv k)) := by
    intro γ hγ hγV h hh a ha0 haγ ha1
    rw [eq_sum_of_affOn hh hγ ha0 ha1, sum_eq_of_subset hγV (fun e he => by simp [haγ e he]),
      ← hsumD (fun e => a e • h e)]
    rfl
  set q : Fin (M + 1) → Fin d → ℝ := fun k => f (vv k) with hq
  have hinjF : ∀ u ∈ face s, ∀ u' ∈ face t, affMapLinear q u = affMapLinear q u' → u = u' := by
    intro u hu u' hu' he
    obtain ⟨a, ha0, haα, ha1, hau⟩ := hweights hαV hs u hu
    obtain ⟨b, hb0, hbβ, hb1, hbu⟩ := hweights hβV ht u' hu'
    have hfx := hval hα hαV hf ha0 haα ha1
    have hfy := hval hβ hβV hf hb0 hbβ hb1
    have hxy := hinj _ ((convex_convexHull ℝ _).sum_mem (fun e _ => ha0 e) ha1
      fun e he => subset_convexHull ℝ _ he) _ ((convex_convexHull ℝ _).sum_mem
      (fun e _ => hb0 e) hb1 fun e he => subset_convexHull ℝ _ he) (by
        rw [hfx, hfy]
        simp only [hau, hbu]
        exact he)
    have hab := weights_eq_of_eq hα hβ ha0 haα ha1 hb0 hbβ hb1 hxy
    funext k
    rw [← hau, ← hbu, hab]
  obtain ⟨c, hc, hcb⟩ := exists_lowerBound_sub (affMapLinear q) s t hinjF
  refine ⟨c / (2 * (M + 1)), by positivity, fun g hg hδ x hx y hy hgxy => ?_⟩
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hy
  set u : Fin (M + 1) → ℝ := fun k => a (vv k) with hu
  set u' : Fin (M + 1) → ℝ := fun k => b (vv k) with hu'
  have hus := hcoord hαV hs ha0 haα ha1
  have hut := hcoord hβV ht hb0 hbβ hb1
  have hg' : affMap (fun k => g (vv k)) u = affMap (fun k => g (vv k)) u' := by
    rw [← hval hα hαV hg ha0 haα ha1, ← hval hβ hβV hg hb0 hbβ hb1]
    exact hgxy
  have hb := hcb u hus u' hut
  have hdiff : affMapLinear q u - affMapLinear q u' =
      ∑ k, (u k - u' k) • (f (vv k) - g (vv k)) := by
    have e1 : affMapLinear q u - affMapLinear q u' =
        affMap q u - affMap q u' - (affMap (fun k => g (vv k)) u -
          affMap (fun k => g (vv k)) u') := by
      rw [hg', sub_self, sub_zero]; rfl
    rw [e1]
    simp only [affMap, q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_smul, smul_sub]
  have hle : ‖affMapLinear q u - affMapLinear q u'‖ ≤ (M + 1) * (c / (2 * (M + 1))) * ‖u - u'‖ := by
    rw [hdiff]
    calc ‖∑ k, (u k - u' k) • (f (vv k) - g (vv k))‖
        ≤ ∑ k : Fin (M + 1), ‖u - u'‖ * (c / (2 * (M + 1))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_smul]
          refine mul_le_mul (by simpa using norm_le_pi_norm (u - u') k) ?_ (norm_nonneg _)
            (norm_nonneg _)
          rw [norm_sub_rev]
          exact hδ _ (hvvV k)
      _ = (M + 1) * (c / (2 * (M + 1))) * ‖u - u'‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hhalf : (M + 1 : ℝ) * (c / (2 * (M + 1))) = c / 2 := by field_simp
  rw [hhalf] at hle
  have h0 : ‖u - u'‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u - u'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have huu : u = u' := sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hab : ∀ e, a e = b e := by
    intro e
    by_cases he : e ∈ V
    · have := congrFun huu (eqv.symm ⟨e, he⟩)
      simpa [u, u', vv] using this
    · have h1 : e ∉ α := fun h => he (hαV h)
      have h2 : e ∉ β := fun h => he (hβV h)
      rw [haα e h1, hbβ e h2]
  rw [sum_eq_of_subset hαV (fun e he => by simp [haα e he]),
    sum_eq_of_subset hβV (fun e he => by simp [hbβ e he])]
  exact Finset.sum_congr rfl fun e _ => by rw [hab e]

/-- **Disjointness of the images of two simplices survives small vertex moves.** -/
theorem eventually_disjoint_image [DecidableEq E] {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) {α β : Finset E} (hα : α ∈ L.faces) (hβ : β ∈ L.faces)
    (hdis : Disjoint (f '' convexHull ℝ (α : Set E)) (f '' convexHull ℝ (β : Set E))) :
    ∃ δ > 0, ∀ g : E → Fin d → ℝ, AffOn L g → (∀ v ∈ α ∪ β, ‖g v - f v‖ ≤ δ) →
      Disjoint (g '' convexHull ℝ (α : Set E)) (g '' convexHull ℝ (β : Set E)) := by
  classical
  have hcpt : ∀ γ ∈ L.faces, IsCompact (f '' convexHull ℝ (γ : Set E)) := by
    intro γ hγ
    obtain ⟨A, hA⟩ := hf γ hγ
    rw [hA.image_eq, AffineMap.image_convexHull]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (γ.finite_toSet.image _)
  obtain ⟨δ, hδ, hδd⟩ := hdis.exists_thickenings (hcpt α hα) (hcpt β hβ).isClosed
  refine ⟨δ / 2, by positivity, fun g hg hgv => ?_⟩
  have hmem : ∀ γ ∈ L.faces, γ ⊆ α ∪ β → ∀ x ∈ convexHull ℝ (γ : Set E),
      g x ∈ Metric.thickening δ (f '' convexHull ℝ (γ : Set E)) := by
    intro γ hγ hγs x hx
    refine Metric.mem_thickening_iff.2 ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_sub_le_of_affOn hf hg hγ (fun v hv => hgv v (hγs hv)) hx)
      (by linarith)
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact Set.disjoint_left.1 hδd (hmem α hα Finset.subset_union_left x hx)
    (hxy ▸ hmem β hβ Finset.subset_union_right y hy)

end Open

end TopComb.HW
