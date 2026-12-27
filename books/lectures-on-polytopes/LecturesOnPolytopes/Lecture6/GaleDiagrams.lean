module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TopComb.Polytopes.GaleAffineDiagrams
public import TopComb.Polytopes.GalePyramids

/-!
# Lecture 6: dual configurations and Gale diagrams

G. M. Ziegler, *Lectures on Polytopes*, Sections 6.4 and 6.5, pp. 165–171.

A *Gale diagram* of a finite family `x` of points is a family `g` of vectors with
`TopComb.Polytopes.IsGaleDiagram x g`: after multiplication with positive factors the values of the
linear functionals on `g` are the affine dependences of the points. So Gale diagrams are considered
up to positive factors, and Theorem 6.19 and Corollary 6.20 hold in this form. An *affine Gale
diagram* consists of points `a i` with signs `ε i`; it stands for the vectors `ε i • (1, a i)`. The
points with sign `0` are the special points.

The matrices of Theorem 6.14 have rows and columns with indices in `ι` and in `Fin r` or `Fin m`,
where `m + r` is the number of the elements of `ι`.
-/

public section

open Module Set Convex Matrix TopComb TopComb.SignVector TopComb.OrientedMatroid
  TopComb.Polytopes TopComb.VectorConfiguration

namespace LecturesOnPolytopes

variable {ι : Type*} [Fintype ι]

/-! ### Dual configurations -/

omit [Fintype ι] in
private theorem values_row {m : ℕ} (G : Matrix ι (Fin m) ℝ) :
    (values ℝ G.row : Set (ι → ℝ)) = {c | ∃ y, G *ᵥ y = c} := by
  ext c
  rw [SetLike.mem_coe, mem_values]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f (Pi.single j 1), funext fun i => ?_⟩
    rw [← hf, f.pi_apply_eq_sum_univ, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_eq_mul]
      congr 2
      ext k
      simp [Pi.single_apply, eq_comm]
  · rintro ⟨y, rfl⟩
    refine ⟨∑ j, y j • LinearMap.proj j, fun i => ?_⟩
    simp [mulVec, dotProduct, mul_comm]

private theorem dependences_row {m : ℕ} (G : Matrix ι (Fin m) ℝ) :
    (dependences ℝ G.row : Set (ι → ℝ)) = {c | c ᵥ* G = 0} := by
  ext c
  rw [SetLike.mem_coe, mem_dependences, mem_ofPred_eq, vecMul_eq_sum]
  rfl

omit [Fintype ι] in
private theorem values_col {r : ℕ} (V : Matrix (Fin r) ι ℝ) :
    (values ℝ V.col : Set (ι → ℝ)) = {c | ∃ y, y ᵥ* V = c} := by
  have h := values_row Vᵀ
  simp only [mulVec_transpose] at h
  exact h

private theorem dependences_col {r : ℕ} (V : Matrix (Fin r) ι ℝ) :
    (dependences ℝ V.col : Set (ι → ℝ)) = {c | V *ᵥ c = 0} := by
  have h := dependences_row Vᵀ
  simp only [vecMul_transpose] at h
  exact h

private theorem finrank_dependences_col {r m : ℕ} {V : Matrix (Fin r) ι ℝ} (hV : V.rank = r)
    (hm : m + r = Fintype.card ι) : finrank ℝ (dependences ℝ V.col) = m := by
  have h1 := finrank_dependences_add (K := ℝ) V.col
  have h2 := V.rank_eq_finrank_span_cols
  omega

/-- **Theorem 6.14, existence** (p. 166). Let `V` be a matrix of rank `r` with `r` rows and `n`
columns. There is a matrix `G` with `n` rows and `n - r` columns such that the row vectors `y V` are
the row vectors `c` with `c G = 0`, and the column vectors `z` with `V z = 0` are the vectors `G y`.
-/
theorem theorem_6_14_existence {r m : ℕ} (V : Matrix (Fin r) ι ℝ) (hV : V.rank = r)
    (hm : m + r = Fintype.card ι) :
    ∃ G : Matrix ι (Fin m) ℝ, {c | ∃ y, y ᵥ* V = c} = {c | c ᵥ* G = 0} ∧
      {z | V *ᵥ z = 0} = {z | ∃ y, G *ᵥ y = z} := by
  let L : Dual ℝ (dependences ℝ V.col) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _
    (by rw [Subspace.dual_finrank_eq, finrank_dependences_col hV hm, finrank_fin_fun])
  let G : Matrix ι (Fin m) ℝ := Matrix.of (L ∘ dualConfiguration ℝ V.col)
  have h2 : values ℝ G.row = dependences ℝ V.col :=
    (values_comp _ (L := L.toLinearMap) L.injective).trans (values_dualConfiguration _)
  refine ⟨G, ?_, ?_⟩
  · rw [← values_col, ← dependences_row, dependences_eq_values_iff.2 h2]
  · rw [← dependences_col, ← values_row, h2]

/-- **Theorem 6.14, uniqueness** (p. 166). Let `V` be a matrix of rank `r` with `r` rows and `n`
columns. For a matrix `G` with `n` rows and `n - r` columns the two conditions on `G` are
equivalent. Two matrices `G` and `G'` with these conditions differ by an invertible matrix:
`G' = G A`. -/
theorem theorem_6_14_uniqueness {r m : ℕ} (V : Matrix (Fin r) ι ℝ) (hV : V.rank = r)
    (hm : m + r = Fintype.card ι) :
    (∀ G : Matrix ι (Fin m) ℝ, {c | ∃ y, y ᵥ* V = c} = {c | c ᵥ* G = 0} ↔
      {z | V *ᵥ z = 0} = {z | ∃ y, G *ᵥ y = z}) ∧
    ∀ G G' : Matrix ι (Fin m) ℝ, {z | V *ᵥ z = 0} = {z | ∃ y, G *ᵥ y = z} →
      {z | V *ᵥ z = 0} = {z | ∃ y, G' *ᵥ y = z} → ∃ A : GL (Fin m) ℝ,
        G' = G * (A : Matrix (Fin m) (Fin m) ℝ) := by
  constructor
  · intro G
    rw [← values_col, ← dependences_row, ← dependences_col, ← values_row, SetLike.coe_set_eq,
      SetLike.coe_set_eq]
    exact ⟨fun h => (dependences_eq_values_iff.1 h.symm).symm, fun h =>
      (dependences_eq_values_iff.2 h.symm).symm⟩
  · intro G G' hG hG'
    have hspan : ∀ H : Matrix ι (Fin m) ℝ, {z | V *ᵥ z = 0} = {z | ∃ y, H *ᵥ y = z} →
        values ℝ H.row = dependences ℝ V.col ∧ Submodule.span ℝ (range H.row) = ⊤ := by
      intro H hH
      rw [← dependences_col, ← values_row, SetLike.coe_set_eq] at hH
      refine ⟨hH.symm, Submodule.eq_top_of_finrank_eq ?_⟩
      rw [← finrank_values, ← hH, finrank_fin_fun, finrank_dependences_col hV hm]
    obtain ⟨hv, hs⟩ := hspan G hG
    obtain ⟨hv', hs'⟩ := hspan G' hG'
    obtain ⟨L, hL, -⟩ := existsUnique_linearEquiv hs hs' (hv.trans hv'.symm)
    refine ⟨GeneralLinearGroup.mkOfDetNeZero (LinearMap.toMatrix' L.toLinearMap)ᵀ ?_, ?_⟩
    · rw [det_transpose, LinearMap.det_toMatrix']
      exact (LinearEquiv.isUnit_det' L).ne_zero
    · ext i j
      have h4 : G' i j = L (G.row i) j := (congrFun (hL i) j).symm
      change G' i j = (G * (LinearMap.toMatrix' L.toLinearMap)ᵀ) i j
      rw [Matrix.mul_apply]
      have h5 := congrFun (LinearMap.toMatrix'_mulVec L.toLinearMap (G.row i)) j
      rw [mulVec, dotProduct] at h5
      rw [h4]
      exact h5.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)

section Vectors

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Theorem 6.14 without coordinates** (p. 166). Every finite family `v` of vectors has a dual
configuration `g`: a family of vectors that span their space such that the values of the linear
functionals on `g` are the linear dependences of `v`, and the linear dependences of `g` are the
values of the linear functionals on `v`. -/
theorem theorem_6_14_family (v : ι → V) :
    ∃ g : ι → Fin (finrank ℝ (dependences ℝ v)) → ℝ, Submodule.span ℝ (range g) = ⊤ ∧
      values ℝ g = dependences ℝ v ∧ dependences ℝ g = values ℝ v := by
  let L : Dual ℝ (dependences ℝ v) ≃ₗ[ℝ] (Fin (finrank ℝ (dependences ℝ v)) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq, finrank_fin_fun])
  have h2 : values ℝ (L ∘ dualConfiguration ℝ v) = dependences ℝ v :=
    (values_comp _ (L := L.toLinearMap) L.injective).trans (values_dualConfiguration _)
  refine ⟨L ∘ dualConfiguration ℝ v, ?_, h2, dependences_eq_values_iff.2 h2⟩
  rw [range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span, span_dualConfiguration,
    Submodule.map_top, LinearEquiv.range]

/-- **Corollary 6.15** (p. 166). Let `g` be a dual configuration of `v`. Then the oriented matroid
of `g` is the dual of the oriented matroid of `v`; the circuits of `v` are the cocircuits of `g`,
and the cocircuits of `v` are the circuits of `g`. -/
theorem corollary_6_15 (v : ι → V) (g : ι → W) (h : values ℝ g = dependences ℝ v) :
    ofVectors ℝ g = (ofVectors ℝ v).dual ∧
      (ofVectors ℝ v).circuits = (ofVectors ℝ g).cocircuits ∧
      (ofVectors ℝ v).cocircuits = (ofVectors ℝ g).circuits := by
  have h1 : ofVectors ℝ g = (ofVectors ℝ v).dual := (dual_ofVectors_eq h).symm
  exact ⟨h1, by rw [h1, cocircuits_dual], by rw [h1, circuits_dual]⟩

/-- **Totally cyclic configurations** (p. 167). For a finite family `g` of vectors every nonnegative
vector of values of a linear functional is zero if and only if there is a linear dependence with
positive coefficients. -/
theorem page_167_totally_cyclic (g : ι → W) :
    (∀ f : W →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (g i)) → ∀ i, f (g i) = 0) ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • g i = 0 := by
  have h1 : (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • g i = 0) ↔
      (ofVectors ℝ g).IsTotallyCyclic := by
    refine Iff.trans (exists_congr fun c => ?_) mem_vectors_ofVectors.symm
    rw [and_comm]
    exact and_congr_right fun _ => forall_congr' fun i => sign_eq_one_iff.symm
  rw [h1, isTotallyCyclic_iff_covectors]
  constructor
  · intro h X hX h0
    obtain ⟨f, hf⟩ := mem_covectors_ofVectors.1 hX
    funext i
    rw [← hf, h f (fun i => sign_nonneg_iff.1 (hf i ▸ h0 i)) i, sign_zero]
    rfl
  · intro h f hf i
    have h2 := h _ (mem_covectors_ofVectors.2 ⟨f, fun _ => rfl⟩) fun i => sign_nonneg_iff.2 (hf i)
    exact sign_eq_zero_iff.1 (congrFun h2 i)

/-- **Corollary 6.16, acyclic configurations** (p. 167). The following conditions on a finite family
`v` of vectors are equivalent: some linear functional is positive on all vectors; the oriented
matroid has no nonnegative circuit; the sign vector with all entries `+` is a covector; every index
is in the support of a nonnegative cocircuit. -/
theorem corollary_6_16_acyclic (v : ι → V) :
    List.TFAE [∃ f : V →ₗ[ℝ] ℝ, ∀ i, 0 < f (v i),
      ¬∃ C ∈ (ofVectors ℝ v).circuits, ∀ i, 0 ≤ C i, 1 ∈ (ofVectors ℝ v).covectors,
      ∀ i, ∃ C ∈ (ofVectors ℝ v).cocircuits, (∀ j, 0 ≤ C j) ∧ C i ≠ 0] := by
  have h0 : ∀ s : SignType, s = -1 ↔ ¬0 ≤ s := by decide
  have h1 : ∀ s : SignType, 0 ≤ s → (s = 1 ↔ s ≠ 0) := by decide
  tfae_have 1 ↔ 3 := by
    refine Iff.trans ?_ mem_covectors_ofVectors.symm
    simp only [Pi.one_apply, sign_eq_one_iff]
  tfae_have 3 ↔ 2 := by
    refine (isAcyclic_iff_circuits (M := ofVectors ℝ v)).trans ?_
    push Not
    simp only [h0, not_le]
  tfae_have 3 ↔ 4 := (isAcyclic_iff_cocircuits (M := ofVectors ℝ v)).trans <|
    forall_congr' fun i => exists_congr fun C => and_congr_right fun _ => and_congr_right fun h =>
      h1 _ (h i)
  tfae_finish

/-- **Corollary 6.16, totally cyclic configurations** (p. 167). The following conditions on a finite
family `g` of vectors are equivalent: there is a linear dependence with positive coefficients; the
oriented matroid has no nonnegative cocircuit; the sign vector with all entries `+` is a vector;
every index is in the support of a nonnegative circuit. -/
theorem corollary_6_16_totally_cyclic (g : ι → W) :
    List.TFAE [∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • g i = 0,
      ¬∃ C ∈ (ofVectors ℝ g).cocircuits, ∀ i, 0 ≤ C i, 1 ∈ (ofVectors ℝ g).vectors,
      ∀ i, ∃ C ∈ (ofVectors ℝ g).circuits, (∀ j, 0 ≤ C j) ∧ C i ≠ 0] := by
  have h0 : ∀ s : SignType, s = -1 ↔ ¬0 ≤ s := by decide
  have h1 : ∀ s : SignType, 0 ≤ s → (s = 1 ↔ s ≠ 0) := by decide
  tfae_have 1 ↔ 3 := by
    refine Iff.trans (exists_congr fun c => ?_) mem_vectors_ofVectors.symm
    rw [and_comm]
    exact and_congr_right fun _ => forall_congr' fun i => sign_eq_one_iff.symm
  tfae_have 3 ↔ 2 := by
    refine (isTotallyCyclic_iff_cocircuits (M := ofVectors ℝ g)).trans ?_
    push Not
    simp only [h0, not_le]
  tfae_have 3 ↔ 4 := (isTotallyCyclic_iff_circuits (M := ofVectors ℝ g)).trans <|
    forall_congr' fun i => exists_congr fun C => and_congr_right fun _ => and_congr_right fun h =>
      h1 _ (h i)
  tfae_finish

/-- **Corollary 6.16, duality** (p. 167). Let `g` be a dual configuration of `v`. Then `v` is
acyclic if and only if `g` is totally cyclic, and `v` is totally cyclic if and only if `g` is
acyclic. -/
theorem corollary_6_16_dual (v : ι → V) (g : ι → W) (h : values ℝ g = dependences ℝ v) :
    ((ofVectors ℝ v).IsAcyclic ↔ (ofVectors ℝ g).IsTotallyCyclic) ∧
      ((ofVectors ℝ v).IsTotallyCyclic ↔ (ofVectors ℝ g).IsAcyclic) := by
  rw [(corollary_6_15 v g h).1]
  exact ⟨isTotallyCyclic_dual_iff.symm, isAcyclic_dual_iff.symm⟩

end Vectors

/-! ### Gale diagrams -/

section Gale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 6.17, Gale diagrams** (p. 168). A family `g` of vectors is a Gale diagram of the
points `x i` if and only if, after multiplication with positive factors, it is a dual configuration
of the vectors `(1, x i)`. Every finite family of points whose convex hull has the dimension `d` has
a Gale diagram that spans a space of dimension `n - d - 1`. Two spanning Gale diagrams of the same
points differ by a linear isomorphism and positive factors. -/
theorem definition_6_17_linear [Nonempty ι] (x : ι → E) :
    (∀ {m : ℕ} (g : ι → Fin m → ℝ), IsGaleDiagram x g ↔ ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      values ℝ (fun i => c i • g i) = dependences ℝ fun i => ((1 : ℝ), x i)) ∧
    (∀ m, m + affineDim (convexHull ℝ (range x)) + 1 = Fintype.card ι →
      ∃ g : ι → Fin m → ℝ, Submodule.span ℝ (range g) = ⊤ ∧ IsGaleDiagram x g) ∧
    ∀ {m m' : ℕ} (g : ι → Fin m → ℝ) (g' : ι → Fin m' → ℝ), IsGaleDiagram x g →
      IsGaleDiagram x g' → Submodule.span ℝ (range g) = ⊤ → Submodule.span ℝ (range g') = ⊤ →
      ∃ (L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m' → ℝ)) (a : ι → ℝ), (∀ i, 0 < a i) ∧
        ∀ i, g' i = a i • L (g i) := by
  refine ⟨fun g => Iff.rfl, fun m hm => ?_, fun g g' hg hg' => hg.exists_linearEquiv hg'⟩
  have h1 := finrank_dependences_one_prod_add x
  obtain rfl : finrank ℝ (dependences ℝ fun i => ((1 : ℝ), x i)) = m := by omega
  obtain ⟨g, hs, hg, -⟩ := theorem_6_14_family fun i => ((1 : ℝ), x i)
  exact ⟨g, hs, isGaleDiagram_of_values_eq hg⟩

/-- **Definition 6.17, affine Gale diagrams** (p. 168). A family of points whose convex hull has the
dimension `d < n - 1` has an affine Gale diagram in dimension `m = n - d - 2`: points `a i` with
signs `ε i` such that the vectors `ε i • (1, a i)` are a Gale diagram. -/
theorem definition_6_17_affine [Nonempty ι] (x : ι → E) {m : ℕ}
    (hm : m + affineDim (convexHull ℝ (range x)) + 2 = Fintype.card ι) :
    ∃ (ε : ι → SignType) (a : ι → EuclideanSpace ℝ (Fin m)), IsAffineGaleDiagram x ε a ∧
      IsGaleDiagram x fun i => (ε i : ℝ) • ((1 : ℝ), a i) := by
  obtain ⟨g, -, hg⟩ := (definition_6_17_linear x).2.1 (m + 1) (by omega)
  obtain ⟨ε, a, -, h⟩ := hg.exists_isAffineGaleDiagram (m := m) (finrank_fin_fun ℝ)
  exact ⟨ε, a, h, h⟩

/-- **The oriented matroid of a Gale diagram** (p. 168). The circuits of the points are the
cocircuits of every Gale diagram, and the cocircuits of the points are its circuits. This also holds
for affine Gale diagrams with the vectors `ε i • (1, a i)`. -/
theorem page_168_circuits {W : Type*} [AddCommGroup W] [Module ℝ W] {x : ι → E} {g : ι → W}
    (hg : IsGaleDiagram x g) : (pointMatroid x).circuits = (ofVectors ℝ g).cocircuits ∧
      (pointMatroid x).cocircuits = (ofVectors ℝ g).circuits := by
  rw [hg.pointMatroid_eq, circuits_dual, cocircuits_dual]
  exact ⟨rfl, rfl⟩

/-- **Faces in the Gale diagram** (addition to Section 6.4; it follows from Corollary 6.15). Let `g`
be a Gale diagram of the points `x i` with the convex hull `P`. A set `J` of indices is the set of
the indices of the points on a face of `P` if and only if `J` contains all indices or `0` is in the
relative interior of the convex hull of the vectors `g i` with `i ∉ J`. -/
theorem section_6_4_faces [FiniteDimensional ℝ E] {m : ℕ} {x : ι → E}
    {g : ι → EuclideanSpace ℝ (Fin m)}
    (hg : IsGaleDiagram x g) (J : Set ι) :
    (∃ F, IsFace (convexHull ℝ (range x)) F ∧ {i | x i ∈ F} = J) ↔
      J = univ ∨ 0 ∈ intrinsicInterior ℝ (convexHull ℝ (g '' Jᶜ)) :=
  isFaceSet_pointMatroid_iff.symm.trans hg.isFaceSet_iff_mem_intrinsicInterior

/-- **Faces in the affine Gale diagram** (addition to Section 6.4). A set `J` of indices is the set
of the indices of the points on a face if and only if all points `a i` with `i ∉ J` are special, or
the relative interiors of the convex hulls of the positive and of the negative points among them
have a common point. -/
theorem section_6_4_faces_affine [FiniteDimensional ℝ E] {m : ℕ} {x : ι → E} {ε : ι → SignType}
    {a : ι → EuclideanSpace ℝ (Fin m)} (h : IsAffineGaleDiagram x ε a) (J : Set ι) :
    (∃ F, IsFace (convexHull ℝ (range x)) F ∧ {i | x i ∈ F} = J) ↔ (∀ i ∉ J, ε i = 0) ∨
      (intrinsicInterior ℝ (convexHull ℝ (a '' {i | i ∉ J ∧ ε i = 1})) ∩
        intrinsicInterior ℝ (convexHull ℝ (a '' {i | i ∉ J ∧ ε i = -1}))).Nonempty :=
  isFaceSet_pointMatroid_iff.symm.trans h.isFaceSet_iff

/-- **Theorem 6.19** (p. 170), for Gale diagrams up to positive factors. Let `n` vectors `g i` span
a space of dimension `n - r`, with `r = d + 1`. They are a Gale diagram of a `d`-dimensional
polytope with `n` vertices if and only if every cocircuit has at least two positive elements. The
vertices are given by a family `x` that is convexly independent, that is, the points are pairwise
different and are the vertices of their convex hull. -/
theorem theorem_6_19 {m d : ℕ} (g : ι → Fin m → ℝ) (hg : Submodule.span ℝ (range g) = ⊤)
    (hd : m + (d + 1) = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsGaleDiagram x g) ↔ ∀ C ∈ (ofVectors ℝ g).cocircuits, 2 ≤ {i | C i = 1}.ncard :=
  exists_isGaleDiagram_iff (by rw [hg, finrank_top, finrank_fin_fun, add_assoc, hd])

/-- **Corollary 6.20** (p. 171). Let `n` points `a i` in a space of dimension `m = n - d - 2 ≥ 1` be
declared to be positive (`ε i = 1`), negative (`ε i = -1`) or special (`ε i = 0`), such that the
points that are not special span the space. They are an affine Gale diagram of a `d`-dimensional
polytope with `n` vertices if and only if for every oriented hyperplane spanned by some of these
points the number of the positive points on the positive side and of the negative points on the
negative side is at least two. The hyperplane is the zero set of a nonconstant affine function `f`,
and its positive side is given by `f > 0`. -/
theorem corollary_6_20 {m d : ℕ} (hm : 1 ≤ m) (ε : ι → SignType)
    (a : ι → EuclideanSpace ℝ (Fin m)) (ha : affineSpan ℝ (a '' {i | ε i ≠ 0}) = ⊤)
    (hd : m + d + 2 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsAffineGaleDiagram x ε a) ↔ ∀ f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, f.linear ≠ 0 →
        (affineSpan ℝ (a '' {i | ε i ≠ 0 ∧ f (a i) = 0}) : Set _) = {p | f p = 0} →
        2 ≤ {i | 0 < f (a i) ∧ ε i = 1}.ncard + {i | f (a i) < 0 ∧ ε i = -1}.ncard := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  exact exists_isAffineGaleDiagram_iff ha (by rwa [finrank_euclideanSpace_fin])

/-- **Corollary 6.20 for `n = d + 2`** (p. 171). In this case the affine Gale diagram is a cloud of
`n` signed points in a space with one point. It belongs to a `d`-dimensional polytope with `d + 2`
vertices if and only if at least two points are positive and at least two points are negative. -/
theorem corollary_6_20_zero {d : ℕ} (ε : ι → SignType) (a : ι → EuclideanSpace ℝ (Fin 0))
    (hd : d + 2 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsAffineGaleDiagram x ε a) ↔ 2 ≤ {i | ε i = 1}.ncard ∧ 2 ≤ {i | ε i = -1}.ncard :=
  exists_isAffineGaleDiagram_iff_of_subsingleton hd

/-- **Special points** (p. 171). The vector `g i` of a Gale diagram is zero if and only if the point
`x i` is not in the affine hull of the other points. If the points `x i` are the vertices of a
polytope `P`, then this says that `P` is a pyramid with the apex `x i`. -/
theorem page_171_special {W : Type*} [AddCommGroup W] [Module ℝ W] {x : ι → E} {g : ι → W}
    (hg : IsGaleDiagram x g) (i : ι) : g i = 0 ↔ x i ∉ affineSpan ℝ (x '' {i}ᶜ) :=
  hg.eq_zero_iff

/-- **Iterated pyramids** (p. 171). Let `k` zero vectors be added to a family `g`. The result is a
Gale diagram of a family of points if and only if `g` is a Gale diagram of the first points and the
`k` additional points are the apices of a `k`-fold pyramid: none of them is in the affine hull of
the other points. -/
theorem page_171_pyramids {W : Type*} [AddCommGroup W] [Module ℝ W] {k : ℕ} (g : ι → W)
    (y : ι ⊕ Fin k → E) :
    IsGaleDiagram y (Sum.elim g fun _ => 0) ↔
      (∀ j, y (Sum.inr j) ∉ affineSpan ℝ (y '' {Sum.inr j}ᶜ)) ∧
        IsGaleDiagram (fun i => y (Sum.inl i)) g :=
  isGaleDiagram_sumElim_zero_iff

/-- **The face lattice of an iterated pyramid** (p. 171): it is the product of the face lattice of
the base and the lattice of all sets of apices. -/
theorem page_171_pyramid_faces [FiniteDimensional ℝ E] {k : ℕ} (y : ι ⊕ Fin k → E)
    (hy : ∀ j, y (Sum.inr j) ∉ affineSpan ℝ (y '' {Sum.inr j}ᶜ)) :
    Nonempty (FaceLattice (convexHull ℝ (range y)) ≃o
      FaceLattice (convexHull ℝ (range fun i => y (Sum.inl i))) × Set (Fin k)) :=
  ⟨IsIteratedPyramid.faceLatticeOrderIso hy⟩

/-- **Combinatorial equivalence from Gale diagrams** (Section 6.6, p. 179). If the Gale diagrams of
two families of points have the same oriented matroid, then the families are combinatorially
equivalent. -/
theorem page_179_gale [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {m m' : ℕ} {x : ι → E} {y : ι → E'}
    {g : ι → Fin m → ℝ} {h : ι → Fin m' → ℝ} (hg : IsGaleDiagram x g) (hh : IsGaleDiagram y h)
    (hgh : ofVectors ℝ g = ofVectors ℝ h) : LabelledEquivalent x y :=
  hg.labelledEquivalent hh hgh

end Gale

end LecturesOnPolytopes
