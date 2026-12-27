module

public import LecturesOnPolytopes.Lecture6.Octahedra
public import TopComb.Polytopes.LawrencePolytopes
public import TopComb.Polytopes.LawrenceRealizations

/-!
# Lecture 6: rigidity and Lawrence polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 6.6, pp. 179–181.

Polytopes are given by the families of their vertices. The labels of the vertices of combinatorially
equivalent polytopes are identified, as in `TopComb.Polytopes.LabelledEquivalent`. A vector
configuration is a finite family `v`, and the two points of the Lawrence polytope that belong to
`v k` have the labels `inl k` and `inr k`.

In Theorem 6.26 the vectors `v k` have to be different from zero, and this is the only condition: a
coloop of the configuration does no harm, while a zero vector gives a point that is not a vertex. As
Gale diagrams are considered up to positive factors, the vectors `v k + e k` and `v k + 2 e k` of
the book are scaled to the hyperplane where the sum of the additional coordinates is `1`.
-/

@[expose] public section

open Module Set Convex Sum TopComb TopComb.OrientedMatroid TopComb.Polytopes
  TopComb.VectorConfiguration

namespace LecturesOnPolytopes

/-! ### Definition 6.25 -/

section Rigid

variable {ι E E' : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] in
/-- **Definition 6.25** (p. 179). The oriented matroid of the points `x i` is rigid if every family
of points that is combinatorially equivalent to `x` has the same oriented matroid. Here the points
`y i` are in a space `ℝ ^ d`; `definition_6_25_apply` allows every space of finite dimension. -/
theorem definition_6_25 (x : ι → E) : IsRigid x ↔
    ∀ (d : ℕ) (y : ι → EuclideanSpace ℝ (Fin d)), LabelledEquivalent x y →
      pointMatroid y = pointMatroid x := Iff.rfl

/-- Rigidity gives the oriented matroids of the equivalent families in all spaces. -/
theorem definition_6_25_apply {x : ι → E} (h : IsRigid x) {y : ι → E'}
    (hxy : LabelledEquivalent x y) : pointMatroid y = pointMatroid x :=
  h.pointMatroid_eq hxy

/-- **Combinatorial equivalence by positive cocircuits** (p. 179). Two families are combinatorially
equivalent if and only if their oriented matroids have the same nonnegative cocircuits. -/
theorem page_179_cocircuits (x : ι → E) (y : ι → E') : LabelledEquivalent x y ↔
    {C ∈ (pointMatroid x).cocircuits | ∀ i, 0 ≤ C i} =
      {C ∈ (pointMatroid y).cocircuits | ∀ i, 0 ≤ C i} := by
  have key : ∀ {M M' : OrientedMatroid ι}, (∀ J, M.IsFaceSet J ↔ M'.IsFaceSet J) →
      ∀ C, C ∈ M.cocircuits → (∀ i, 0 ≤ C i) → C ∈ M'.cocircuits := by
    intro M M' h C hC h0
    have h1 := M.maximal_isFaceSet_iff.2 ⟨C, hC, h0, rfl⟩
    simp only [h] at h1
    obtain ⟨C', hC', h0', hz⟩ := M'.maximal_isFaceSet_iff.1 h1
    have aux : ∀ a b : SignType, 0 ≤ a → 0 ≤ b → (a = 0 ↔ b = 0) → a = b := by decide
    have h2 : C' = C := funext fun i => aux _ _ (h0' i) (h0 i) (Set.ext_iff.1 hz i)
    exact h2 ▸ hC'
  rw [labelledEquivalent_iff]
  constructor
  · intro h
    ext C
    exact ⟨fun hC => ⟨key h C hC.1 hC.2, hC.2⟩, fun hC => ⟨key (fun J => (h J).symm) C hC.1 hC.2,
      hC.2⟩⟩
  · intro h J
    have h1 : ∀ C, C ∈ (pointMatroid x).cocircuits ∧ (∀ i, 0 ≤ C i) ↔
        C ∈ (pointMatroid y).cocircuits ∧ ∀ i, 0 ≤ C i := Set.ext_iff.1 h
    rw [isFaceSet_iff_forall_cocircuits, isFaceSet_iff_forall_cocircuits]
    simp only [← and_assoc, h1]

/-- **Rigidity in terms of cocircuits** (p. 179): the nonnegative cocircuits determine all
cocircuits. -/
theorem definition_6_25_cocircuits {x : ι → E} (h : IsRigid x) {y : ι → E'}
    (hxy : {C ∈ (pointMatroid x).cocircuits | ∀ i, 0 ≤ C i} =
      {C ∈ (pointMatroid y).cocircuits | ∀ i, 0 ≤ C i}) :
    (pointMatroid x).cocircuits = (pointMatroid y).cocircuits := by
  rw [h.pointMatroid_eq ((page_179_cocircuits x y).2 hxy)]

/-- **Octahedra are not rigid** (p. 179). -/
theorem page_179_octahedron : ¬ IsRigid octahedron₁ := fun h =>
  example_6_3.2.2.2 (h.pointMatroid_eq example_6_3.2.2.1).symm

end Rigid

/-! ### Prisms over simplices -/

section Prism

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The vertices of the prism over the simplex with the vertices `t k`. -/
def prismPoints (t : κ → E) : κ ⊕ κ → E × ℝ :=
  Sum.elim (fun k => (t k, 0)) fun k => (t k, 1)

omit [Fintype κ] [FiniteDimensional ℝ E] in
/-- The convex hull of the points is the prism. -/
theorem convexHull_prismPoints (t : κ → E) :
    convexHull ℝ (range (prismPoints t)) = convexHull ℝ (range t) ×ˢ Icc (0 : ℝ) 1 := by
  have h : range (prismPoints t) = range t ×ˢ {0, 1} := by
    ext ⟨a, s⟩
    simp only [prismPoints, Set.Sum.elim_range, mem_union, mem_range, Prod.mk.injEq, mem_prod,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
      exacts [⟨⟨k, rfl⟩, Or.inl rfl⟩, ⟨⟨k, rfl⟩, Or.inr rfl⟩]
    · rintro ⟨⟨k, rfl⟩, rfl | rfl⟩
      exacts [Or.inl ⟨k, rfl, rfl⟩, Or.inr ⟨k, rfl, rfl⟩]
  rw [h, convexHull_prod, convexHull_pair, segment_eq_Icc zero_le_one]

omit [FiniteDimensional ℝ E] in
/-- The prism over a simplex has the oriented matroid of the Lawrence polytope of the vectors `1` in
`ℝ`. -/
private theorem pointMatroid_prismPoints (t : AffineBasis κ ℝ E) :
    pointMatroid (prismPoints t) = pointMatroid (lawrencePoints fun _ : κ => (1 : ℝ)) := by
  let φ : E × ℝ →ᵃ[ℝ] ℝ × (κ → ℝ) :=
    ((AffineMap.const ℝ (E × ℝ) (1 : ℝ) -
      (1 / 2 : ℝ) • (LinearMap.snd ℝ E ℝ).toAffineMap).prod
        (t.coords.comp (LinearMap.fst ℝ E ℝ).toAffineMap))
  have hφ : ∀ p, φ p = (1 - 1 / 2 * p.2, t.coords p.1) := fun p => rfl
  have hinj : Function.Injective φ := by
    rintro ⟨a, s⟩ ⟨b, u⟩ h
    rw [hφ, hφ, Prod.mk.injEq] at h
    refine Prod.ext (t.ext_elem fun i => congrFun h.2 i) ?_
    have := h.1
    simp only at this
    linarith
  have h : φ ∘ prismPoints t = lawrencePoints fun _ : κ => (1 : ℝ) := by
    classical
    funext a
    rcases a with k | k
    · rw [Function.comp_apply, lawrencePoints_inl, hφ]
      refine Prod.ext (by simp [prismPoints]) (funext fun i => ?_)
      simp [prismPoints, AffineBasis.coord_apply, Pi.single_apply]
    · rw [Function.comp_apply, lawrencePoints_inr, hφ]
      refine Prod.ext (by norm_num [prismPoints]) (funext fun i => ?_)
      simp [prismPoints, AffineBasis.coord_apply, Pi.single_apply]
  rw [← h, pointMatroid_affineMap_comp hinj]

/-- **Triangular prisms are rigid** (p. 179), and more generally the prisms over simplices. The
vertices `t k` of the simplex are an affine basis of `E`; for three vertices this is the triangular
prism. By `IsRigid.of_labelledEquivalent` all polytopes of this combinatorial type are rigid. -/
theorem page_179_prism (t : AffineBasis κ ℝ E) : IsRigid (prismPoints t) :=
  (isRigid_congr (pointMatroid_prismPoints t)).2 (isRigid_lawrencePoints _)

/-- **Nonzero vectors in `ℝ`** (p. 181). The Lawrence polytope of `n` nonzero numbers is
combinatorially equivalent to the prism over a simplex with `n` vertices. For `n = 3` this is the
triangular prism. -/
theorem page_181_prism (t : AffineBasis κ ℝ E) {v : κ → ℝ} (hv : ∀ k, v k ≠ 0) :
    Nonempty (FaceLattice (lawrencePolytope v) ≃o
      FaceLattice (convexHull ℝ (range t) ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨π, -, h⟩ := exists_equiv_pointMatroid_lawrencePoints_smul (fun _ : κ => (1 : ℝ)) hv
  simp only [smul_eq_mul, mul_one] at h
  obtain ⟨e, -⟩ := labelledEquivalent_of_pointMatroid_eq h
  obtain ⟨e', -⟩ := labelledEquivalent_of_pointMatroid_eq (pointMatroid_prismPoints t)
  rw [π.surjective.range_comp] at e
  rw [convexHull_prismPoints] at e'
  exact ⟨e.trans e'.symm⟩

end Prism

/-! ### The Lawrence construction -/

section Lawrence

variable {κ V W E : Type*} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {v : κ → V} {g : κ → W} {c : κ → ℝ}

omit [FiniteDimensional ℝ V] in
/-- **Theorem 6.26** (p. 180). Let `n` vectors `v k` span a space of dimension `d + 1`, and let `g`
be a Gale diagram of `v`: after multiplication with positive factors `c k` its values are the
linear dependences of `v`. The vectors `g k` and `-g k` are together a Gale diagram of an
`(n + d)`-dimensional polytope with `2 n` vertices in `ℝ ^ (n + d)` if and only if all vectors `v k`
are different from zero. -/
theorem theorem_6_26 {d : ℕ} (hv : finrank ℝ (Submodule.span ℝ (range v)) = d + 1)
    (hc : ∀ k, 0 < c k) (hg : values ℝ (fun k => c k • g k) = dependences ℝ v) :
    (∃ x : κ ⊕ κ → EuclideanSpace ℝ (Fin (Fintype.card κ + d)), ConvexIndependent ℝ x ∧
      affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x (Sum.elim g (-g))) ↔ ∀ k, v k ≠ 0 := by
  have h1 : Submodule.span ℝ (range (Sum.elim g (-g))) = Submodule.span ℝ (range g) :=
    span_range_elim_neg g id
  have h2 : finrank ℝ (Submodule.span ℝ (range g)) + (d + 1) = Fintype.card κ := by
    rw [← hv, ← finrank_dependences_add (K := ℝ) v, ← hg, finrank_values, span_smul_eq g hc]
  rw [exists_isGaleDiagram_iff (by rw [h1, Fintype.card_sum]; omega),
    ← (isGaleDiagram_lawrencePoints hc hg).convexIndependent_iff,
    convexIndependent_lawrencePoints_iff]

/-- **The Lawrence polytope** `Λ(v)` is `TopComb.Polytopes.lawrencePolytope v` (p. 180): the convex
hull of the points `(v k, e k)` and `(v k / 2, e k)`. For `n` nonzero vectors that span a space of
dimension `r = d + 1` it is a polytope of dimension `n + r - 1 = n + d` with these `2 n` points as
vertices, and `(g, -g)` is its Gale diagram. -/
theorem definition_6_26 [Nonempty κ] (h0 : ∀ k, v k ≠ 0) (hc : ∀ k, 0 < c k)
    (hg : values ℝ (fun k => c k • g k) = dependences ℝ v) :
    IsPolytope (lawrencePolytope v) ∧
      affineDim (lawrencePolytope v) + 1 =
        Fintype.card κ + finrank ℝ (Submodule.span ℝ (range v)) ∧
      ConvexIndependent ℝ (lawrencePoints v) ∧
      (lawrencePolytope v).extremePoints ℝ = range (lawrencePoints v) ∧
      ((lawrencePolytope v).extremePoints ℝ).ncard = 2 * Fintype.card κ ∧
      IsGaleDiagram (lawrencePoints v) (Sum.elim g (-g)) :=
  ⟨isPolytope_lawrencePolytope v, affineDim_lawrencePolytope_add_one v,
    convexIndependent_lawrencePoints_iff.2 h0, extremePoints_lawrencePolytope h0,
    ncard_extremePoints_lawrencePolytope h0, isGaleDiagram_lawrencePoints hc hg⟩

/-- **The two descriptions agree** (pp. 180–181): every family with the Gale diagram `(g, -g)` is
combinatorially equivalent to the vertices of the Lawrence polytope, and it has the same oriented
matroid. -/
theorem page_180_unique (hc : ∀ k, 0 < c k)
    (hg : values ℝ (fun k => c k • g k) = dependences ℝ v) {x : κ ⊕ κ → E}
    (hx : IsGaleDiagram x (Sum.elim g (-g))) :
    LabelledEquivalent (lawrencePoints v) x ∧ pointMatroid (lawrencePoints v) = pointMatroid x := by
  have h := ((isGaleDiagram_lawrencePoints hc hg).pointMatroid_eq_iff hx).2 rfl
  exact ⟨labelledEquivalent_of_pointMatroid_eq h, h⟩

omit [FiniteDimensional ℝ V] in
/-- **The coordinates** (p. 180). The vectors `v k + e k` and `v k + 2 e k` are the family
`lawrenceLift v id`. This family is acyclic, and its points in the affine hyperplane where the sum
of the additional coordinates is `1` are the vertices of the Lawrence polytope, with the same
oriented matroid. -/
theorem page_180_coordinates [DecidableEq κ] (v : κ → V) :
    (∀ k, lawrenceLift v id (inl k) = (v k, Pi.single k 1) ∧
      lawrenceLift v id (inr k) = (v k, Pi.single k 2)) ∧
    (∀ k, lawrencePoints v (inl k) = lawrenceLift v id (inl k) ∧
      lawrencePoints v (inr k) = (1 / 2 : ℝ) • lawrenceLift v id (inr k)) ∧
    (ofVectors ℝ (lawrenceLift v id)).IsAcyclic ∧
    ofVectors ℝ (lawrenceLift v id) = pointMatroid (lawrencePoints v) := by
  have h1 : ∀ k, lawrenceLift v id (inl k) = (v k, Pi.single k 1) := fun k => by
    rw [lawrenceLift_inl]
    refine congrArg _ (funext fun s => ?_)
    simp [Pi.single_apply]
  have h2 : ∀ k, lawrenceLift v id (inr k) = (v k, Pi.single k 2) := fun k => by
    rw [lawrenceLift_inr]
    refine congrArg _ (funext fun s => ?_)
    simp [Pi.single_apply]
  refine ⟨fun k => ⟨h1 k, h2 k⟩, fun k => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h1, lawrencePoints_inl]
    refine congrArg _ (funext fun s => ?_)
    simp [Pi.single_apply]
  · rw [h2, lawrencePoints_inr, Prod.smul_mk]
    refine congrArg _ (funext fun s => ?_)
    simp [Pi.single_apply]
  · rw [ofVectors_lawrenceLift v Function.injective_id]
    exact isAcyclic_lawrence _
  · rw [ofVectors_lawrenceLift v Function.injective_id, pointMatroid_lawrencePoints]

omit [Fintype κ] [FiniteDimensional ℝ V] in
/-- **Successive Lawrence extensions** (p. 180): the extension at the elements `j s` followed by the
extension at the elements `j' u` is, up to the order of the coordinates and of the elements, the
extension at all these elements in one step. -/
theorem page_180_successive {σ τ : Type*} (v : κ → V) {j : σ → κ} {j' : τ → κ}
    (hj : Function.Injective (Sum.elim j j')) :
    ∃ L : ((V × (σ → ℝ)) × (τ → ℝ)) ≃ₗ[ℝ] V × (σ ⊕ τ → ℝ), ∀ a,
      L (lawrenceLift (lawrenceLift v j) (inl ∘ j') a) =
        lawrenceLift v (Sum.elim j j') (Equiv.sumAssoc κ σ τ a) :=
  ⟨_, lawrenceLift_lawrenceLift v hj⟩

omit [FiniteDimensional ℝ E] in
/-- **Affine Lawrence extensions** (p. 180). For points `x k` the extension is defined with the
points themselves. The extension of all points gives a polytope with `2 n` vertices, whose dimension
is larger by `n`; its Gale diagram is `(g, -g)`, and it has the oriented matroid of the Lawrence
polytope of the vectors `(1, x k)`. -/
theorem page_180_affine [Nonempty κ] {x : κ → E} (hx : IsGaleDiagram x g) :
    ConvexIndependent ℝ (lawrenceLift x id) ∧
      affineDim (convexHull ℝ (range (lawrenceLift x id))) =
        affineDim (convexHull ℝ (range x)) + Fintype.card κ ∧
      IsGaleDiagram (lawrenceLift x id) (Sum.elim g (-g)) ∧
      pointMatroid (lawrenceLift x id) = pointMatroid (lawrencePoints fun k => ((1 : ℝ), x k)) :=
  ⟨convexIndependent_lawrenceLift x,
    affineDim_convexHull_lawrenceLift x Function.injective_id,
    isGaleDiagram_lawrenceLift hx Function.injective_id, by
      rw [pointMatroid_lawrenceLift x Function.injective_id, pointMatroid_lawrencePoints]
      rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **One Lawrence extension** (p. 180) increases the dimension of a point configuration by one, and
adds the opposite of one vector to the Gale diagram. -/
theorem page_180_single [Nonempty κ] {x : κ → E} (hx : IsGaleDiagram x g) (k : κ) :
    affineDim (convexHull ℝ (range (lawrenceLift x fun _ : Unit => k))) =
        affineDim (convexHull ℝ (range x)) + 1 ∧
      IsGaleDiagram (lawrenceLift x fun _ : Unit => k) (Sum.elim g fun _ => -g k) :=
  ⟨by rw [affineDim_convexHull_lawrenceLift x (Function.injective_of_subsingleton _),
      Fintype.card_unit],
    isGaleDiagram_lawrenceLift hx (Function.injective_of_subsingleton _)⟩

/-! ### Theorem 6.27 -/

/-- **Theorem 6.27** (p. 181). Lawrence polytopes are rigid. -/
theorem theorem_6_27 (v : κ → V) : IsRigid (lawrencePoints v) := isRigid_lawrencePoints v

/-- **Theorem 6.27** for polytopes: if the polytope `P` is combinatorially equivalent to the
Lawrence polytope of nonzero vectors, then its vertices have a numbering `π` with the oriented
matroid of the Lawrence polytope, which is also compatible with the faces. For every Gale diagram
`h` of the vertices of `P` in this numbering the oriented matroid is that of `(g, -g)`. -/
theorem theorem_6_27_polytope (h0 : ∀ k, v k ≠ 0) (hc : ∀ k, 0 < c k)
    (hg : values ℝ (fun k => c k • g k) = dependences ℝ v) {P : Set E} (hP : IsPolytope P)
    (e : Nonempty (FaceLattice (lawrencePolytope v) ≃o FaceLattice P)) :
    ∃ π : κ ⊕ κ ≃ P.extremePoints ℝ, LabelledEquivalent (lawrencePoints v) (fun a => (π a : E)) ∧
      pointMatroid (fun a => (π a : E)) = pointMatroid (lawrencePoints v) ∧
      ∀ {U : Type*} [AddCommGroup U] [Module ℝ U] (h : κ ⊕ κ → U),
        IsGaleDiagram (fun a => (π a : E)) h → ofVectors ℝ h = ofVectors ℝ (Sum.elim g (-g)) := by
  obtain ⟨π, h1, h2⟩ := (isRigid_lawrencePoints v).exists_equiv
    (convexIndependent_lawrencePoints_iff.2 h0) hP e
  exact ⟨π, h1, h2, fun h hh =>
    (hh.pointMatroid_eq_iff (isGaleDiagram_lawrencePoints hc hg)).1 h2⟩

/-- The Lawrence polytopes of two configurations are combinatorially equivalent with the same labels
if and only if the configurations have the same oriented matroid. Without the labels the signs and
the order of the vectors are not determined. -/
theorem theorem_6_27_configuration (v v' : κ → V) :
    LabelledEquivalent (lawrencePoints v) (lawrencePoints v') ↔ ofVectors ℝ v = ofVectors ℝ v' := by
  rw [labelledEquivalent_iff, pointMatroid_lawrencePoints, pointMatroid_lawrencePoints,
    isFaceSet_lawrence_iff_iff]

/-- **The Gale diagrams in the proof of Theorem 6.27** (p. 181). Let `(g, -g)` be a Gale diagram of
the points `x a`, and `h` one of the points `y a`. The families are combinatorially equivalent if
and only if the vectors of `h` come in pairs of opposite directions and the first vectors of the
pairs have the oriented matroid of `g`. -/
theorem page_181_pairs {F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [AddCommGroup U] [Module ℝ U] {x : κ ⊕ κ → E} {y : κ ⊕ κ → F}
    {h : κ ⊕ κ → U} (hx : IsGaleDiagram x (Sum.elim g (-g))) (hy : IsGaleDiagram y h) :
    LabelledEquivalent x y ↔ ofVectors ℝ (h ∘ inl) = ofVectors ℝ g ∧
      ∀ k, ∃ c : ℝ, 0 < c ∧ h (inr k) = -(c • h (inl k)) :=
  labelledEquivalent_iff_of_isGaleDiagram_elim_neg hx hy

end Lawrence

end LecturesOnPolytopes
