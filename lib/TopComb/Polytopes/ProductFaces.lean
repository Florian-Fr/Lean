module

public import Mathlib.Algebra.Polynomial.Coeff
public import TopComb.Polytope.Product
public import TopComb.Polytopes.Joins
public import TopComb.Polytopes.OrderIsoExtension
public import TopComb.Polytopes.SimpleForms

/-!
# Faces of products of two polytopes

* `TopComb.Polytopes.isFace_prod_iff`: **the nonempty faces of `P × Q` are the products of nonempty
  faces of `P` and `Q`**; `prodFaceOrderIso` is the order isomorphism.
* `TopComb.Polytopes.nonempty_orderIso_prod`: the combinatorial type of a product is determined by
  the combinatorial types of the factors.
* `TopComb.Polytopes.facePoly_prod`, `faceCount_prod`: the face polynomial is multiplicative, that
  is `f_k (P × Q) = ∑ f_i (P) f_j (Q)` with `i + j = k`.
* `TopComb.Polytopes.isFacet_prod_iff`, `ncard_facets_prod`: the facets are `H × Q` and `P × H'` for
  facets `H` and `H'`, so their numbers add up.
* `TopComb.Polytopes.isSimple_prod_iff`: **the product is simple if and only if both factors are**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {P F : Set E} {Q G : Set E'}

/-- **The nonempty faces of a product** are the products of nonempty faces (G. M. Ziegler,
*Lectures on Polytopes*, Example 0.5). -/
theorem isFace_prod_iff {K : Set (E × E')} (hne : K.Nonempty) :
    IsFace (P ×ˢ Q) K ↔
      ∃ F G, (IsFace P F ∧ F.Nonempty) ∧ (IsFace Q G ∧ G.Nonempty) ∧ K = F ×ˢ G := by
  constructor
  · intro hK
    obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hK hne
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, h0⟩ := hne
    have hs : ∀ x y, l (x, y) = l.comp (ContinuousLinearMap.inl ℝ E E') x +
        l.comp (ContinuousLinearMap.inr ℝ E E') y := fun x y => by simp [← map_add]
    set a := l.comp (ContinuousLinearMap.inl ℝ E E')
    set b := l.comp (ContinuousLinearMap.inr ℝ E E')
    rw [hs] at h0
    have ha : ∀ x ∈ P, a x ≤ a x₀ := fun x hx => by
      have h1 := hl (x, y₀) ⟨hx, hy₀⟩
      rw [hs] at h1
      linarith
    have hb : ∀ y ∈ Q, b y ≤ b y₀ := fun y hy => by
      have h1 := hl (x₀, y) ⟨hx₀, hy⟩
      rw [hs] at h1
      linarith
    refine ⟨{x ∈ P | a x = a x₀}, {y ∈ Q | b y = b y₀}, ⟨isFace_iff_exists_functional.2
      ⟨a, _, ha, rfl⟩, x₀, hx₀, rfl⟩, ⟨isFace_iff_exists_functional.2 ⟨b, _, hb, rfl⟩, y₀, hy₀,
      rfl⟩, ?_⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      rw [hs] at h
      have h1 := ha x hx
      have h2 := hb y hy
      exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩
    · rintro ⟨⟨hx, h1⟩, hy, h2⟩
      exact ⟨⟨hx, hy⟩, by rw [hs, h1, h2, h0]⟩
  · rintro ⟨F, G, hF, hG, rfl⟩
    exact isFace_prod hF.1 hG.1

/-- The order isomorphism between the pairs of nonempty faces of `P` and `Q` and the nonempty faces
of `P × Q`, which takes `(F, G)` to `F × G`. -/
noncomputable def prodFaceOrderIso (P : Set E) (Q : Set E') :
    {F : FaceLattice P // F ≠ ⊥} × {G : FaceLattice Q // G ≠ ⊥} ≃o
      {K : FaceLattice (P ×ˢ Q) // K ≠ ⊥} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun X => ⟨⟨X.1.1.1 ×ˢ X.2.1.1, isFace_prod X.1.1.2 X.2.1.2⟩,
      FaceLattice.ne_bot_iff.2 ((FaceLattice.ne_bot_iff.1 X.1.2).prod
        (FaceLattice.ne_bot_iff.1 X.2.2))⟩) fun X Y => by
    change X.1.1.1 ×ˢ X.2.1.1 ⊆ Y.1.1.1 ×ˢ Y.2.1.1 ↔ X.1.1.1 ⊆ Y.1.1.1 ∧ X.2.1.1 ⊆ Y.2.1.1
    rw [prod_subset_prod_iff]
    exact or_iff_left (not_or.2 ⟨(FaceLattice.ne_bot_iff.1 X.1.2).ne_empty,
      (FaceLattice.ne_bot_iff.1 X.2.2).ne_empty⟩)) fun K => by
    obtain ⟨F, G, hF, hG, h⟩ := (isFace_prod_iff (FaceLattice.ne_bot_iff.1 K.2)).1 K.1.2
    exact ⟨(⟨⟨F, hF.1⟩, FaceLattice.ne_bot_iff.2 hF.2⟩, ⟨⟨G, hG.1⟩, FaceLattice.ne_bot_iff.2 hG.2⟩),
      Subtype.ext (Subtype.ext h.symm)⟩

@[simp] theorem coe_prodFaceOrderIso
    (X : {F : FaceLattice P // F ≠ ⊥} × {G : FaceLattice Q // G ≠ ⊥}) :
    (prodFaceOrderIso P Q X).1.1 = X.1.1.1 ×ˢ X.2.1.1 := rfl

/-- **The combinatorial type of a product** is determined by the combinatorial types of the
factors. -/
theorem nonempty_orderIso_prod {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {R : Set V} {S : Set V'}
    (e : FaceLattice P ≃o FaceLattice R) (e' : FaceLattice Q ≃o FaceLattice S) :
    Nonempty (FaceLattice (P ×ˢ Q) ≃o FaceLattice (R ×ˢ S)) :=
  ⟨orderIsoOfNeBot ((prodFaceOrderIso P Q).symm.trans
    (((neBotOrderIso e).prodCongr (neBotOrderIso e')).trans (prodFaceOrderIso R S)))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

open Polynomial in
/-- **The face polynomial is multiplicative.** -/
theorem facePoly_prod (hP : IsPolytope P) (hQ : IsPolytope Q) :
    facePoly (P ×ˢ Q) = facePoly P * facePoly Q := by
  have hPQ : IsPolytope (P ×ˢ Q) := isPolytope_prod hP hQ
  rw [facePoly_eq_sum_nonemptyFaces hP, facePoly_eq_sum_nonemptyFaces hQ,
    facePoly_eq_sum_nonemptyFaces hPQ, Finset.sum_mul_sum,
    ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun X => X.1 ×ˢ X.2) ?_ ?_ ?_ ?_
  · rintro ⟨F, G⟩ h
    rw [Finset.mem_product, IsPolytope.mem_nonemptyFacesFinset_iff,
      IsPolytope.mem_nonemptyFacesFinset_iff] at h
    exact (IsPolytope.mem_nonemptyFacesFinset_iff _).2 ⟨isFace_prod h.1.1 h.2.1, h.1.2.prod h.2.2⟩
  · rintro ⟨F, G⟩ h ⟨F', G'⟩ - h1
    rw [Finset.mem_coe, Finset.mem_product, IsPolytope.mem_nonemptyFacesFinset_iff,
      IsPolytope.mem_nonemptyFacesFinset_iff] at h
    have h2 : F ×ˢ G = F' ×ˢ G' := h1
    rw [prod_eq_prod_iff_of_nonempty (h.1.2.prod h.2.2)] at h2
    exact Prod.ext h2.1 h2.2
  · intro K hK
    rw [Finset.mem_coe, IsPolytope.mem_nonemptyFacesFinset_iff] at hK
    obtain ⟨F, G, hF, hG, rfl⟩ := (isFace_prod_iff hK.2).1 hK.1
    exact ⟨(F, G), Finset.mem_coe.2 (Finset.mem_product.2
      ⟨(IsPolytope.mem_nonemptyFacesFinset_iff _).2 hF,
        (IsPolytope.mem_nonemptyFacesFinset_iff _).2 hG⟩), rfl⟩
  · rintro ⟨F, G⟩ h
    rw [Finset.mem_product, IsPolytope.mem_nonemptyFacesFinset_iff,
      IsPolytope.mem_nonemptyFacesFinset_iff] at h
    rw [affineDim_prod h.1.2 h.2.2, pow_add]

/-- **The face numbers of a product**: `f_k (P × Q)` is the sum of the products `f_i (P) f_j (Q)`
with `i + j = k`. -/
theorem faceCount_prod (hP : IsPolytope P) (hQ : IsPolytope Q) (k : ℕ) :
    faceCount (P ×ˢ Q) k =
      ∑ ij ∈ Finset.antidiagonal k, faceCount P ij.1 * faceCount Q ij.2 := by
  have h := coeff_facePoly (P ×ˢ Q) k
  rw [facePoly_prod hP hQ, Polynomial.coeff_mul] at h
  simp only [coeff_facePoly] at h
  exact_mod_cast h.symm

/-! ### Facets -/

omit [FiniteDimensional ℝ E] in
/-- A nonempty face is a facet if and only if its dimension is one less. -/
theorem isFacet_iff_affineDim_add_one :
    IsFacet P F ↔ (IsFace P F ∧ F.Nonempty) ∧ affineDim F + 1 = affineDim P :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, fun h' => by
    have := h.2
    rw [h'] at this
    omega, h.2⟩⟩

/-- A nonempty face of the full dimension is the polytope. -/
theorem eq_of_isFace_of_affineDim_eq (hP : Convex ℝ P) (hF : IsFace P F) (hne : F.Nonempty)
    (h : affineDim F = affineDim P) : F = P := by
  by_contra h'
  exact (affineDim_lt_of_isFace_ne hP hF hne h').ne h

/-- **The facets of a product** are the products of a facet of one factor with the other factor. -/
theorem isFacet_prod_iff (hP : IsPolytope P) (hQ : IsPolytope Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) {K : Set (E × E')} :
    IsFacet (P ×ˢ Q) K ↔
      (∃ H, IsFacet P H ∧ K = H ×ˢ Q) ∨ ∃ H, IsFacet Q H ∧ K = P ×ˢ H := by
  constructor
  · intro hK
    obtain ⟨F, G, hF, hG, rfl⟩ := (isFace_prod_iff hK.2.1).1 hK.1
    have h1 := hK.2.2.2
    rw [affineDim_prod hF.2 hG.2, affineDim_prod hPne hQne] at h1
    have h2 := affineDim_mono hF.1.subset
    have h3 := affineDim_mono hG.1.subset
    rcases h2.eq_or_lt with h4 | h4
    · refine Or.inr ⟨G, isFacet_iff_affineDim_add_one.2 ⟨hG, by omega⟩, ?_⟩
      rw [eq_of_isFace_of_affineDim_eq hP.convex hF.1 hF.2 h4]
    · refine Or.inl ⟨F, isFacet_iff_affineDim_add_one.2 ⟨hF, by omega⟩, ?_⟩
      rw [eq_of_isFace_of_affineDim_eq hQ.convex hG.1 hG.2 (by omega)]
  · rintro (⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩)
    · refine isFacet_iff_affineDim_add_one.2 ⟨⟨isFace_prod hH.1 (isFace_self Q), hH.2.1.prod hQne⟩,
        ?_⟩
      rw [affineDim_prod hH.2.1 hQne, affineDim_prod hPne hQne, ← hH.2.2.2]
      omega
    · refine isFacet_iff_affineDim_add_one.2 ⟨⟨isFace_prod (isFace_self P) hH.1, hPne.prod hH.2.1⟩,
        ?_⟩
      rw [affineDim_prod hPne hH.2.1, affineDim_prod hPne hQne, ← hH.2.2.2]
      omega

/-- The numbers of the facets `H × Q` and `P × H'` with a condition on `H` and `H'` add up. -/
theorem ncard_facets_prod_of_iff (hP : IsPolytope P) (hQ : IsPolytope Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) {p : Set (E × E') → Prop} {q : Set E → Prop} {r : Set E' → Prop}
    (h1 : ∀ H, p (H ×ˢ Q) ↔ q H) (h2 : ∀ H, p (P ×ˢ H) ↔ r H) :
    {K | IsFacet (P ×ˢ Q) K ∧ p K}.ncard =
      {H | IsFacet P H ∧ q H}.ncard + {H | IsFacet Q H ∧ r H}.ncard := by
  have h3 : {K | IsFacet (P ×ˢ Q) K ∧ p K} = (fun H => H ×ˢ Q) '' {H | IsFacet P H ∧ q H} ∪
      (fun H => P ×ˢ H) '' {H | IsFacet Q H ∧ r H} := by
    ext K
    simp only [mem_ofPred_eq, isFacet_prod_iff hP hQ hPne hQne, mem_union, mem_image]
    constructor
    · rintro ⟨⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩, h⟩
      · exact Or.inl ⟨H, ⟨hH, (h1 H).1 h⟩, rfl⟩
      · exact Or.inr ⟨H, ⟨hH, (h2 H).1 h⟩, rfl⟩
    · rintro (⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩)
      · exact ⟨Or.inl ⟨H, hH.1, rfl⟩, (h1 H).2 hH.2⟩
      · exact ⟨Or.inr ⟨H, hH.1, rfl⟩, (h2 H).2 hH.2⟩
  have hf1 : {H | IsFacet P H ∧ q H}.Finite := (finite_facets hP).subset fun H h => h.1
  have hf2 : {H | IsFacet Q H ∧ r H}.Finite := (finite_facets hQ).subset fun H h => h.1
  rw [h3, ncard_union_eq ?_ (hf1.image _) (hf2.image _), InjOn.ncard_image, InjOn.ncard_image]
  · intro H hH H' _ h
    exact ((prod_eq_prod_iff_of_nonempty (hPne.prod hH.1.2.1)).1 h).2
  · intro H hH H' _ h
    exact ((prod_eq_prod_iff_of_nonempty (hH.1.2.1.prod hQne)).1 h).1
  · rw [disjoint_left]
    rintro _ ⟨H, hH, rfl⟩ ⟨H', _, h⟩
    exact hH.1.2.2.1 ((prod_eq_prod_iff_of_nonempty (hH.1.2.1.prod hQne)).1 h.symm).1

/-- **The number of facets of a product** is the sum of the numbers of facets of the factors. -/
theorem ncard_facets_prod (hP : IsPolytope P) (hQ : IsPolytope Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) :
    {K | IsFacet (P ×ˢ Q) K}.ncard = {H | IsFacet P H}.ncard + {H | IsFacet Q H}.ncard := by
  simpa using ncard_facets_prod_of_iff hP hQ hPne hQne (p := fun _ => True) (q := fun _ => True)
    (r := fun _ => True) (fun _ => Iff.rfl) fun _ => Iff.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The number of vertices of a product** is the product of the numbers of vertices. -/
theorem ncard_extremePoints_prod (P : Set E) (Q : Set E') :
    ((P ×ˢ Q).extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard * (Q.extremePoints ℝ).ncard := by
  rw [extremePoints_prod, ncard_prod]

/-- A polytope is simple if and only if every vertex lies in exactly `dim P` facets. -/
theorem isSimple_iff_ncard_facets_vertex (hP : IsPolytope P) :
    IsSimple P ↔ ∀ v ∈ P.extremePoints ℝ, {H | IsFacet P H ∧ v ∈ H}.ncard = affineDim P :=
  isSimple_iff_isSimpleVertex.trans
    (forall₂_congr fun _ hv => isSimpleVertex_iff_ncard_facets hP hv)

/-- **A product of two nonempty polytopes is simple if and only if both factors are simple.** -/
theorem isSimple_prod_iff (hP : IsPolytope P) (hQ : IsPolytope Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) : IsSimple (P ×ˢ Q) ↔ IsSimple P ∧ IsSimple Q := by
  have key : ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ Q.extremePoints ℝ,
      {K | IsFacet (P ×ˢ Q) K ∧ (v, w) ∈ K}.ncard =
        {H | IsFacet P H ∧ v ∈ H}.ncard + {H | IsFacet Q H ∧ w ∈ H}.ncard := fun v hv w hw =>
    ncard_facets_prod_of_iff hP hQ hPne hQne (fun H => and_iff_left hw.1) fun H =>
      and_iff_right hv.1
  have hPQ : IsPolytope (P ×ˢ Q) := isPolytope_prod hP hQ
  rw [isSimple_iff_ncard_facets_vertex hPQ, isSimple_iff_ncard_facets_vertex hP,
    isSimple_iff_ncard_facets_vertex hQ, affineDim_prod hPne hQne]
  constructor
  · intro h
    have h1 : ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ Q.extremePoints ℝ,
        {H | IsFacet P H ∧ v ∈ H}.ncard = affineDim P ∧
          {H | IsFacet Q H ∧ w ∈ H}.ncard = affineDim Q := fun v hv w hw => by
      have h2 := h (v, w) (by rw [extremePoints_prod]; exact ⟨hv, hw⟩)
      rw [key v hv w hw] at h2
      have h3 := affineDim_le_ncard_facets_vertex hP hv
      have h4 := affineDim_le_ncard_facets_vertex hQ hw
      omega
    obtain ⟨v₀, hv₀, -⟩ := exists_extremePoint_mem hP (isFace_self P) hPne
    obtain ⟨w₀, hw₀, -⟩ := exists_extremePoint_mem hQ (isFace_self Q) hQne
    exact ⟨fun v hv => (h1 v hv w₀ hw₀).1, fun w hw => (h1 v₀ hv₀ w hw).2⟩
  · rintro ⟨h1, h2⟩ ⟨v, w⟩ hvw
    rw [extremePoints_prod] at hvw
    rw [key v hvw.1 w hvw.2, h1 v hvw.1, h2 w hvw.2]

end TopComb.Polytopes
