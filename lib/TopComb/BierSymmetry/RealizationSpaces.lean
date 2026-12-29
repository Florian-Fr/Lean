module

public import TopComb.BierSymmetry.CentralSymmetry
public import Mathlib.Topology.Homotopy.Contractible
import TopComb.Index.InvolutionFixedPoint
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Realization spaces of centrally symmetric spheres

The realization space of a simplicial sphere consists of the simplicial polytopes with labelled
vertices whose boundary complex is the sphere, up to affine isomorphisms. A symmetry of the sphere
acts on the realization space by a change of the labels.

If a centrally symmetric sphere is not the boundary of a centrally symmetric polytope, then no
realization is mapped to itself, up to an affine isomorphism, by the central symmetry. So the
realization space has an involution without fixed points. It also has an injective continuous map to
a finite-dimensional space: the points `a v` are determined up to an affine isomorphism by the
space of the restrictions of the affine functionals to the points, a subspace of `V → ℝ`, and
hence by the orthogonal projection to this subspace. By the Borsuk–Ulam theorem the realization
space is not contractible.

## Main results

* `TopComb.BierSymmetry.RealizationSpace`: the realization space.
* `TopComb.BierSymmetry.not_exists_affineMap`: **Lemma 3.10**: no realization has an affine symmetry
  that induces the central symmetry.
* `TopComb.BierSymmetry.exists_eq_relabel_of_contractible`: **Lemma 3.12** for involutions: every
  symmetry of order two has a fixed point if the realization space is contractible.
* `TopComb.BierSymmetry.not_contractibleSpace_realizationSpace`: **Proposition 3.14**: the
  realization space is not contractible.
* `TopComb.BierSymmetry.nonempty_realizationSpace`: it is not empty if the sphere is polytopal.

## References

* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233, Section 3.4.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open scoped Matrix

namespace TopComb.BierSymmetry

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {d : ℕ}

/-! ### The central symmetry is not affine -/

/-- If an affine map induces a central symmetry of the boundary complex of a simplicial polytope,
then the complex is cs-polytopal. -/
theorem isCsPolytopal_of_affineMap [Finite V] {ι : V → V} (hι : IsCentralSymmetry K ι) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E}
    {a : V → E} (h : IsRealization K P a) {φ : E →ᵃ[ℝ] E}
    (hφ : ∀ v ∈ K.vertices, φ (a v) = a (ι v)) : IsCsPolytopal K := by
  classical
  have hfin := Set.toFinite K.vertices
  have hS : ∀ v, v ∈ hfin.toFinset ↔ v ∈ K.vertices := fun v => hfin.mem_toFinset
  let x₀ : E := (hfin.toFinset.card : ℝ)⁻¹ • ∑ v ∈ hfin.toFinset, a v
  have hx₀ : ∑ v ∈ hfin.toFinset, (a v - x₀) = 0 := by
    rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]
    · have : (hfin.toFinset.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
      rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this,
        one_smul, sub_self]
  have hp := h.isPolarSupport hS hx₀
  have hιS : ∑ v ∈ hfin.toFinset, (a (ι v) - x₀) = 0 := by
    rw [← hx₀]
    refine sum_nbij ι (fun v hv => (hS _).mpr (hι.apply_mem ((hS v).mp hv))) ?_ ?_ fun _ _ => rfl
    · intro v hv w hw he
      rw [← hι.involutive v ((hS v).mp hv), ← hι.involutive w ((hS w).mp hw), he]
    · intro v hv
      exact ⟨ι v, (hS _).mpr (hι.apply_mem ((hS v).mp hv)), hι.involutive v ((hS v).mp hv)⟩
  -- the linear part maps the vertices, seen from the barycenter, to each other
  have hlin : ∀ v ∈ K.vertices, φ.linear (a v - x₀) = a (ι v) - x₀ := by
    have h₁ : ∀ v ∈ K.vertices, φ.linear (a v - x₀) = a (ι v) - φ x₀ := fun v hv => by
      rw [← hφ v hv, ← vsub_eq_sub, ← vsub_eq_sub, φ.linear_apply_vsub]
    intro v hv
    have h₂ : ∑ w ∈ hfin.toFinset, (a (ι w) - φ x₀) = 0 := by
      rw [← map_zero φ.linear, ← hx₀, map_sum]
      exact sum_congr rfl fun w hw => (h₁ w ((hS w).mp hw)).symm
    have h₃ : (hfin.toFinset.card : ℝ) • (φ x₀ - x₀) = 0 := by
      have h₄ := congrArg₂ (· - ·) hιS h₂
      simp only [← sum_sub_distrib, sub_sub_sub_cancel_left, sub_zero] at h₄
      rwa [sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at h₄
    have h₄ : (hfin.toFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨v, (hS v).mpr hv⟩).ne'
    rw [h₁ v hv, sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_left h₄)]
  refine hp.isCsPolytopal fun v hv => ⟨ι v, hι.apply_mem hv, ?_⟩
  rw [← sub_eq_zero, sub_neg_eq_add]
  by_contra hne
  obtain ⟨l, hl⟩ : ∃ l : Dual ℝ E, l (a (ι v) - x₀ + (a v - x₀)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((forall_dual_apply_eq_zero_iff ℝ _).mp hcon)
  -- an invariant functional
  let g : Dual ℝ E := l + l ∘ₗ φ.linear
  have hg : ∀ w ∈ K.vertices, g (a w - x₀) = l (a w - x₀) + l (a (ι w) - x₀) := fun w hw => by
    rw [LinearMap.add_apply, LinearMap.comp_apply, hlin w hw]
  have hginv : ∀ w ∈ K.vertices, g (a (ι w) - x₀) = g (a w - x₀) := fun w hw => by
    rw [hg w hw, hg _ (hι.apply_mem hw), hι.involutive w hw, add_comm]
  obtain ⟨w₀, hw₀, hmax⟩ := hfin.toFinset.exists_max_image (fun w => g (a w - x₀))
    ⟨v, (hS v).mpr hv⟩
  replace hw₀ := (hS _).mp hw₀
  replace hmax : ∀ w ∈ K.vertices, g (a w - x₀) ≤ g (a w₀ - x₀) := fun w hw =>
    hmax w ((hS w).mpr hw)
  have hpos : 0 < g (a w₀ - x₀) := by
    by_contra hcon
    refine hl ?_
    rw [map_add, add_comm, ← hg v hv]
    exact hp.eq_zero g (fun w hw => (hmax w hw).trans (not_lt.mp hcon)) v hv
  let σ : Finset V := {w ∈ hfin.toFinset | g (a w - x₀) = g (a w₀ - x₀)}
  have hσ : ∀ w, w ∈ σ ↔ w ∈ K.vertices ∧ g (a w - x₀) = g (a w₀ - x₀) := fun w => by
    simp [σ]
  have hσK : σ ∈ K := by
    refine hp.mem ((g (a w₀ - x₀))⁻¹ • g) (fun w hw => ?_) σ ⟨w₀, (hσ _).mpr ⟨hw₀, rfl⟩⟩
      fun w hw => ⟨((hσ w).mp hw).1, ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_le_one₀ hpos]
      exact hmax w hw
    · rw [LinearMap.smul_apply, smul_eq_mul, ((hσ w).mp hw).2, inv_mul_cancel₀ hpos.ne']
  have hσι : ∀ w ∈ σ, ι w ∈ σ := fun w hw => by
    rw [hσ] at hw ⊢
    exact ⟨hι.apply_mem hw.1, (hginv w hw.1).trans hw.2⟩
  refine hι.image_ne σ hσK (Finset.Subset.antisymm (image_subset_iff.mpr hσι) fun w hw => ?_)
  exact mem_image.mpr ⟨ι w, hσι w hw, hι.involutive w ((hσ w).mp hw).1⟩

/-- **Lemma 3.10 of arXiv:2608.07233.** If a complex with a central symmetry `ι` is not
cs-polytopal, then for every simplicial polytope with this boundary complex no affine map
induces `ι`. -/
theorem not_exists_affineMap [Finite V] (hK : ¬ IsCsPolytopal K) {ι : V → V}
    (hι : IsCentralSymmetry K ι) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} {a : V → E} (h : IsRealization K P a) :
    ¬ ∃ φ : E →ᵃ[ℝ] E, ∀ v ∈ K.vertices, φ (a v) = a (ι v) :=
  fun ⟨_, hφ⟩ => hK (isCsPolytopal_of_affineMap hι h hφ)

/-! ### Realization spaces -/

/-- The realizations of a complex `K` in dimension `d`, with labelled vertices: the families `a` of
points such that the convex hull is a simplicial polytope and `a` maps `K` isomorphically to its
boundary complex. This is used for complexes such that all elements of `V` are vertices. -/
def realizationSet (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    Set (V → EuclideanSpace ℝ (Fin d)) :=
  {a | IsRealization K (convexHull ℝ (Set.range a)) a}

/-- Two realizations are equivalent if an affine isomorphism maps one to the other. -/
def realizationSetoid (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    Setoid (realizationSet K d) where
  r a b := ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ v, b.1 v = φ (a.1 v)
  iseqv :=
    ⟨fun _ => ⟨AffineEquiv.refl ℝ _, fun _ => rfl⟩,
      fun ⟨φ, h⟩ => ⟨φ.symm, fun v => by rw [h v, AffineEquiv.symm_apply_apply]⟩,
      fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, fun v => by rw [h' v, h v, AffineEquiv.trans_apply]⟩⟩

/-- **The realization space** of a complex `K` in dimension `d`: the realizations with labelled
vertices modulo affine isomorphisms, with the quotient topology. -/
def RealizationSpace (K : PreAbstractSimplicialComplex V) (d : ℕ) : Type _ :=
  Quotient (realizationSetoid K d)

instance : TopologicalSpace (RealizationSpace K d) :=
  inferInstanceAs (TopologicalSpace (Quotient (realizationSetoid K d)))

section Matrices

variable [Fintype V] {a b : V → EuclideanSpace ℝ (Fin d)}

omit [Fintype V] [DecidableEq V] in
/-- The matrix with the rows `(1, a v)`. -/
def pointMatrix (a : V → EuclideanSpace ℝ (Fin d)) : Matrix V (Unit ⊕ Fin d) ℝ :=
  Matrix.of fun v => Sum.elim (fun _ => 1) fun j => a v j

omit [DecidableEq V] in
/-- The orthogonal projection to the space of the restrictions of the affine functionals to the
points, as a matrix. -/
noncomputable def hatMatrix (a : V → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  pointMatrix a * ((pointMatrix a)ᵀ * pointMatrix a)⁻¹ * (pointMatrix a)ᵀ

omit [Fintype V] [DecidableEq V] in
theorem pointMatrix_mulVec (x : Unit ⊕ Fin d → ℝ) (v : V) :
    (pointMatrix a *ᵥ x) v = x (.inl ()) + ∑ j, a v j * x (.inr j) := by
  simp [pointMatrix, Matrix.mulVec, dotProduct]

omit [Fintype V] [DecidableEq V] in
/-- The restriction of an affine functional is a combination of the columns. -/
theorem exists_mulVec_eq (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∃ x, ∀ v, f (a v) = (pointMatrix a *ᵥ x) v := by
  refine ⟨Sum.elim (fun _ => f 0) fun j => f.linear (EuclideanSpace.single j 1), fun v => ?_⟩
  rw [pointMatrix_mulVec]
  have h₁ : f (a v) = f.linear (a v) + f 0 := congrFun (AffineMap.decomp f) (a v)
  have h₂ : f.linear (a v) = ∑ j, a v j * f.linear (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (a v)]
    simp
  rw [h₁, h₂, add_comm]
  rfl

omit [DecidableEq V] in
theorem isUnit_det_of_vectorSpan (ha : vectorSpan ℝ (Set.range a) = ⊤) [Nonempty V] :
    IsUnit ((pointMatrix a)ᵀ * pointMatrix a).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).mpr fun x hx => ?_
  rw [← LinearMap.mem_ker, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.mem_ker,
    Matrix.mulVecLin_apply] at hx
  have h₁ : ∀ v, x (.inl ()) + ∑ j, a v j * x (.inr j) = 0 := fun v => by
    rw [← pointMatrix_mulVec, hx, Pi.zero_apply]
  let l : Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
    ∑ j, x (.inr j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap
  have hl : ∀ y, l y = ∑ j, y j * x (.inr j) := fun y => by simp [l, mul_comm]
  have hker : vectorSpan ℝ (Set.range a) ≤ LinearMap.ker l := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    change l (a v - a w) = 0
    rw [map_sub, hl, hl]
    linarith [h₁ v, h₁ w]
  rw [ha, top_le_iff, LinearMap.ker_eq_top] at hker
  have h₂ : ∀ j, x (.inr j) = 0 := fun j => by
    have := hl (EuclideanSpace.single j 1)
    rw [hker, LinearMap.zero_apply] at this
    simpa [Pi.single_apply] using this.symm
  obtain ⟨v⟩ := ‹Nonempty V›
  have h₃ := h₁ v
  simp only [h₂, mul_zero, sum_const_zero, add_zero] at h₃
  ext i
  rcases i with i | j
  · exact h₃
  · exact h₂ j

omit [DecidableEq V] in
theorem hatMatrix_mul_pointMatrix (ha : IsUnit ((pointMatrix a)ᵀ * pointMatrix a).det) :
    hatMatrix a * pointMatrix a = pointMatrix a := by
  rw [hatMatrix, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha, Matrix.mul_one]

omit [DecidableEq V] in
theorem transpose_hatMatrix : (hatMatrix a)ᵀ = hatMatrix a := by
  rw [hatMatrix, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

omit [DecidableEq V] in
theorem hatMatrix_mul_hatMatrix (ha : IsUnit ((pointMatrix a)ᵀ * pointMatrix a).det)
    {φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} (hφ : ∀ v, b v = φ (a v)) :
    hatMatrix a * hatMatrix b = hatMatrix b := by
  have h₁ : ∀ i, ∃ x, ∀ v, pointMatrix b v i = (pointMatrix a *ᵥ x) v := by
    rintro (i | j)
    · obtain ⟨x, hx⟩ := exists_mulVec_eq (a := a) (AffineMap.const ℝ _ 1)
      exact ⟨x, fun v => (hx v).symm ▸ rfl⟩
    · obtain ⟨x, hx⟩ := exists_mulVec_eq (a := a)
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap.toAffineMap.comp φ)
      exact ⟨x, fun v => by rw [← hx v]; exact congrArg (fun y => y j) (hφ v)⟩
  choose g hg using h₁
  have h₂ : pointMatrix b = pointMatrix a * (Matrix.of g)ᵀ := by
    ext v i
    rw [hg]
    rfl
  have h₃ : hatMatrix a * pointMatrix b = pointMatrix b := by
    rw [h₂, ← Matrix.mul_assoc, hatMatrix_mul_pointMatrix ha]
  rw [hatMatrix.eq_def b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₃]

omit [DecidableEq V] in
/-- The projection does not change under affine isomorphisms. -/
theorem hatMatrix_eq (ha : IsUnit ((pointMatrix a)ᵀ * pointMatrix a).det)
    (hb : IsUnit ((pointMatrix b)ᵀ * pointMatrix b).det)
    {φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)} (hφ : ∀ v, b v = φ (a v)) :
    hatMatrix a = hatMatrix b := by
  have h₁ := hatMatrix_mul_hatMatrix ha (φ := φ.toAffineMap) hφ
  have h₂ := hatMatrix_mul_hatMatrix hb (b := a) (φ := φ.symm.toAffineMap) fun v => by
    rw [hφ v]
    exact (φ.symm_apply_apply _).symm
  have h₃ := congrArg Matrix.transpose h₁
  rw [Matrix.transpose_mul, transpose_hatMatrix, transpose_hatMatrix] at h₃
  exact h₂.symm.trans h₃

omit [DecidableEq V] in
/-- If the projections are equal, an affine map sends one family to the other. -/
theorem exists_affineMap_of_hatMatrix_eq (hb : IsUnit ((pointMatrix b)ᵀ * pointMatrix b).det)
    (h : hatMatrix a = hatMatrix b) :
    ∃ φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ v, φ (a v) = b v := by
  have h₁ := hatMatrix_mul_pointMatrix hb
  rw [← h, hatMatrix, Matrix.mul_assoc, Matrix.mul_assoc] at h₁
  let g := ((pointMatrix a)ᵀ * pointMatrix a)⁻¹ * ((pointMatrix a)ᵀ * pointMatrix b)
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => g (.inl ()) (.inr j)
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 fun j => g (.inr i) (.inr j)
  refine ⟨(∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap.smulRight
    (w i)).toAffineMap + AffineMap.const ℝ _ c, fun v => ?_⟩
  ext j
  have h₂ : pointMatrix b v (.inr j) = (pointMatrix a * g) v (.inr j) := congrFun₂ h₁.symm v _
  have h₃ : (pointMatrix a * g) v (.inr j) = (pointMatrix a *ᵥ fun i => g i (.inr j)) v := rfl
  rw [h₃, pointMatrix_mulVec] at h₂
  change _ = pointMatrix b v (.inr j)
  rw [h₂]
  simp [c, w, add_comm]

omit [DecidableEq V] in
/-- If the points of the second family span the space and the projections are equal, an affine
isomorphism maps the first family to the second. -/
theorem exists_affineEquiv_of_hatMatrix_eq [Nonempty V]
    (hb : vectorSpan ℝ (Set.range b) = ⊤) (h : hatMatrix a = hatMatrix b) :
    ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d), ∀ v, b v = φ (a v) := by
  obtain ⟨φ, hφ⟩ := exists_affineMap_of_hatMatrix_eq (isUnit_det_of_vectorSpan hb) h
  have hsurj : Function.Surjective φ.linear := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hb]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨a v -ᵥ a w, by rw [φ.linear_apply_vsub, hφ, hφ]⟩
  have hbij : Function.Bijective φ :=
    φ.linear_bijective_iff.mp ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨AffineEquiv.ofBijective hbij, fun v => (hφ v).symm⟩

end Matrices

/-! ### The topology of the realization space -/

section Topology

variable [Fintype V] {e : ℕ}

omit [Fintype V] in
/-- The points of a realization of a combinatorial `e`-sphere span the space of dimension
`e + 1`. -/
theorem vectorSpan_eq_top_of_mem (hK : K.IsCombinatorialSphere e)
    {a : V → EuclideanSpace ℝ (Fin (e + 1))} (ha : a ∈ realizationSet K (e + 1)) :
    vectorSpan ℝ (Set.range a) = ⊤ := by
  have h := IsRealization.finrank_vectorSpan_eq ha hK
  rw [Polytope.vectorSpan_convexHull] at h
  exact Submodule.eq_top_of_finrank_eq (by rw [h, finrank_euclideanSpace_fin])

omit [Fintype V] in
theorem nonempty_of_isCombinatorialSphere (hK : K.IsCombinatorialSphere e) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hK.ne_bot (SetLike.ext fun σ => iff_of_false (fun hσ => by
    obtain ⟨v, -⟩ := (K.isRelLowerSet_faces hσ).1
    exact h.elim v) id)

omit [Fintype V] [DecidableEq V] in
theorem continuous_pointMatrix {d : ℕ} :
    Continuous (pointMatrix : (V → EuclideanSpace ℝ (Fin d)) → Matrix V (Unit ⊕ Fin d) ℝ) := by
  refine continuous_matrix fun v i => ?_
  rcases i with i | j
  · exact continuous_const
  · change Continuous fun a : V → EuclideanSpace ℝ (Fin d) => a v j
    fun_prop

/-- **The realization space has an injective continuous map to a finite-dimensional space.** -/
theorem exists_continuous_injective (hK : K.IsCombinatorialSphere e) :
    ∃ f : RealizationSpace K (e + 1) → Matrix V V ℝ, Continuous f ∧ Function.Injective f := by
  have := nonempty_of_isCombinatorialSphere hK
  have hdet : ∀ a : realizationSet K (e + 1),
      IsUnit ((pointMatrix a.1)ᵀ * pointMatrix a.1).det := fun a =>
    isUnit_det_of_vectorSpan (vectorSpan_eq_top_of_mem hK a.2)
  have hcont : Continuous fun a : realizationSet K (e + 1) => hatMatrix a.1 := by
    have h₁ : Continuous fun a : realizationSet K (e + 1) => pointMatrix a.1 :=
      continuous_pointMatrix.comp continuous_subtype_val
    have h₂ : Continuous fun a : realizationSet K (e + 1) =>
        ((pointMatrix a.1)ᵀ * pointMatrix a.1)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact ((h₁.matrix_transpose.matrix_mul h₁).matrix_det.inv₀ fun a => (hdet a).ne_zero).smul
        (h₁.matrix_transpose.matrix_mul h₁).matrix_adjugate
    exact (h₁.matrix_mul h₂).matrix_mul h₁.matrix_transpose
  refine ⟨Quotient.lift (fun a => hatMatrix a.1) fun a b ⟨φ, hφ⟩ =>
    hatMatrix_eq (hdet a) (hdet b) hφ, hcont.quotient_lift _, fun x y => ?_⟩
  refine Quotient.inductionOn₂ x y fun a b h => Quotient.sound ?_
  exact exists_affineEquiv_of_hatMatrix_eq (vectorSpan_eq_top_of_mem hK b.2) h

omit [Fintype V] in
/-- A permutation `s` of the vertices that preserves the complex maps realizations to
realizations. -/
theorem comp_mem_realizationSet {d : ℕ} {s : Equiv.Perm V} (hs : K.map s = K)
    {a : V → EuclideanSpace ℝ (Fin d)} (ha : a ∈ realizationSet K d) :
    a ∘ s ∈ realizationSet K d := by
  have hv : ∀ v ∈ K.vertices, s v ∈ K.vertices := fun v hv => by
    have : ({v} : Finset V).image s ∈ K.map s := ⟨{v}, hv, rfl⟩
    rwa [hs, image_singleton] at this
  have hr : Set.range (a ∘ s) = Set.range a := s.surjective.range_comp a
  refine ⟨hr ▸ ha.isPolytope, hr ▸ ha.isSimplicial, fun v hv' w hw' h =>
    s.injective (ha.injOn (hv v hv') (hv w hw') h), ?_⟩
  rw [hr, ← ha.map_eq]
  refine SetLike.ext fun τ => ?_
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ.image s, hs ▸ ⟨σ, hσ, rfl⟩, ?_⟩
    exact image_image
  · rintro ⟨σ, hσ, rfl⟩
    rw [← hs] at hσ
    obtain ⟨ρ, hρ, rfl⟩ := hσ
    exact ⟨ρ, hρ, image_image.symm⟩

/-- **The action on the realization space**: a permutation `s` of the vertices that preserves the
complex sends the class of `a` to the class of `a ∘ s`. -/
def relabel {d : ℕ} (s : Equiv.Perm V) (hs : K.map s = K) :
    RealizationSpace K d → RealizationSpace K d :=
  Quotient.map (fun a => ⟨a.1 ∘ s, comp_mem_realizationSet hs a.2⟩)
    fun _ _ ⟨φ, hφ⟩ => ⟨φ, fun v => hφ (s v)⟩

omit [Fintype V] in
theorem continuous_relabel {d : ℕ} (s : Equiv.Perm V) (hs : K.map s = K) :
    Continuous (relabel (d := d) s hs) := by
  refine Continuous.quotient_map' (Continuous.subtype_mk ?_ _) _
  exact continuous_pi fun v => (continuous_apply (s v)).comp continuous_subtype_val

omit [Fintype V] in
theorem involutive_relabel {d : ℕ} (s : Equiv.Perm V) (hs : K.map s = K)
    (hs₂ : ∀ v, s (s v) = v) : Function.Involutive (relabel (d := d) s hs) := by
  intro x
  refine Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (Subtype.ext ?_)
  funext v
  exact congrArg a.1 (hs₂ v)

/-- **Lemma 3.12 of arXiv:2608.07233** for `p = 2`. Let the realization space of a combinatorial
sphere be contractible. Then every symmetry of order two of the sphere has a fixed point on the
realization space. The paper uses a theorem of Smith theory. Here the Borsuk–Ulam theorem is
applied to the injective continuous map of the realization space to a finite-dimensional space. -/
theorem exists_eq_relabel_of_contractible (hK : K.IsCombinatorialSphere e)
    [ContractibleSpace (RealizationSpace K (e + 1))] (s : Equiv.Perm V) (hs : K.map s = K)
    (hs₂ : ∀ v, s (s v) = v) : ∃ x : RealizationSpace K (e + 1), relabel s hs x = x := by
  obtain ⟨f, hf, hinj⟩ := exists_continuous_injective hK
  exact Involution.exists_fixedPoint_of_injective (E := Matrix V V ℝ) (continuous_relabel s hs)
    (involutive_relabel s hs hs₂) hf hinj

/-- **Proposition 3.14 of arXiv:2608.07233.** Let `K` be a combinatorial sphere of dimension `e`
with the vertex set `V` and with a central symmetry. If `K` is not the boundary complex of a
centrally symmetric polytope, then its realization space is not contractible. -/
theorem not_contractibleSpace_realizationSpace (hK : K.IsCombinatorialSphere e)
    (hv : K.vertices = Set.univ) {ι : V → V} (hι : IsCentralSymmetry K ι)
    (hcs : ¬ IsCsPolytopal K) : ¬ ContractibleSpace (RealizationSpace K (e + 1)) := by
  intro _
  have hι₂ : Function.Involutive ι := fun v => hι.involutive v (hv ▸ Set.mem_univ v)
  have hs : K.map (hι₂.toPerm ι) = K := SetLike.ext fun σ => by
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact hι.image_mem τ hτ
    · intro hσ
      refine ⟨σ.image ι, hι.image_mem σ hσ, ?_⟩
      change (σ.image ι).image ι = σ
      rw [image_image, hι₂.comp_self, image_id]
  obtain ⟨x, hx⟩ := exists_eq_relabel_of_contractible hK (hι₂.toPerm ι) hs hι₂
  revert hx
  refine Quotient.inductionOn x fun a hx => ?_
  obtain ⟨φ, hφ⟩ := Quotient.exact hx
  refine not_exists_affineMap hcs hι a.2 ⟨φ.toAffineMap, fun v _ => ?_⟩
  have h₁ : a.1 (ι v) = φ (a.1 (ι (ι v))) := hφ (ι v)
  rw [hι₂ v] at h₁
  exact h₁.symm

/-- The realization space of a polytopal combinatorial sphere of dimension `e` is not empty in
dimension `e + 1`. -/
theorem nonempty_realizationSpace (hK : K.IsCombinatorialSphere e) (hv : K.vertices = Set.univ)
    (h : IsPolytopal K) : Nonempty (RealizationSpace K (e + 1)) := by
  classical
  obtain ⟨n, P, f, hf⟩ := isPolytopal_iff_exists_isRealization.mp h
  obtain ⟨v₀⟩ := nonempty_of_isCombinatorialSphere hK
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'
  let x₀ := (Fintype.card V : ℝ)⁻¹ • ∑ v, f v
  have hx₀ : ∑ v, (f v - x₀) = 0 := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, card_univ,
      mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hp := hf.isPolarSupport (S := univ) (fun v => by simp [hv]) hx₀
  have hmem : ∀ v, f v ∈ P := fun v => by
    have hv' : v ∈ K.vertices := hv ▸ Set.mem_univ v
    have : f v ∈ P.extremePoints ℝ :=
      hf.image_vertices (σ := {v}) hv' ▸ Set.mem_image_of_mem f hv'
    exact this.1
  -- the points lie in the direction of the polytope
  have hW : ∀ v, f v - x₀ ∈ vectorSpan ℝ P := fun v => by
    have h₁ : f v - x₀ = (Fintype.card V : ℝ)⁻¹ • ∑ w, (f v - f w) := by
      rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_univ, smul_sub, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    rw [h₁]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ =>
      vsub_mem_vectorSpan ℝ (hmem v) (hmem w))
  have hdim := hf.finrank_vectorSpan_eq hK
  let φ : vectorSpan ℝ P ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (e + 1)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim, finrank_euclideanSpace_fin])
  have hq : IsPolarSupport K fun v => (⟨f v - x₀, hW v⟩ : vectorSpan ℝ P) := by
    have hext : ∀ g : Dual ℝ (vectorSpan ℝ P), ∃ g' : Dual ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ x : vectorSpan ℝ P, g' x = g x := fun g => by
      obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
      exact ⟨g', fun x => LinearMap.congr_fun hg' x⟩
    refine ⟨fun g => ?_, fun g => ?_, fun σ hσ => ?_⟩
    · obtain ⟨g', hg'⟩ := hext g
      simpa only [← hg'] using hp.eq_zero g'
    · obtain ⟨g', hg'⟩ := hext g
      simpa only [← hg'] using hp.mem g'
    · obtain ⟨g, hg⟩ := hp.exists_dual σ hσ
      exact ⟨g ∘ₗ (vectorSpan ℝ P).subtype, hg⟩
  have hr := (hq.map φ.toLinearMap φ.injective).isRealization
  rw [hv, Set.image_univ] at hr
  exact ⟨Quotient.mk _ ⟨_, hr⟩⟩

end Topology

end TopComb.BierSymmetry
