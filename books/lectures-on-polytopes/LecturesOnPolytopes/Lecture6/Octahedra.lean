module

public import TopComb.OrientedMatroid.FiniteCheck
public import TopComb.Polytopes.GaleAffineDiagrams
import TopComb.Polytopes.GaleIntegerPoints
import TopComb.PseudosphereArrangements.SignedIsomorphisms

/-!
# Lecture 6: two octahedra

G. M. Ziegler, *Lectures on Polytopes*, Examples 6.3 and 6.18, pp. 155–156 and 169.

The regular octahedron with the vertices `e₁, -e₁, e₂, -e₂, e₃, -e₃` and the octahedron with the
first vertex moved to `e₁ + e₂ / 6` have isomorphic face lattices, but different oriented matroids.
The complete lists of the circuits and the cocircuits are checked by
`TopComb.OrientedMatroid.signCheck`. The points have the indices `0, …, 5` instead of `1, …, 6`.
-/

@[expose] public section

open Module Set Convex TopComb TopComb.SignVector TopComb.OrientedMatroid TopComb.Polytopes
  TopComb.VectorConfiguration

namespace LecturesOnPolytopes

/-! ### The points and the lists -/

/-- The vertices of the regular octahedron. -/
def octahedron₁ : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The vertices of the octahedron whose first vertex is moved. -/
noncomputable def octahedron₂ : Fin 6 → Fin 3 → ℝ :=
  ![![1, 1 / 6, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- One circuit of each pair `C`, `-C` for the regular octahedron. -/
def octahedronCircuits₁ : List (Fin 6 → SignType) :=
  [![1, 1, -1, -1, 0, 0], ![1, 1, 0, 0, -1, -1], ![0, 0, 1, 1, -1, -1]]

/-- One circuit of each pair `C`, `-C` for the second octahedron. -/
def octahedronCircuits₂ : List (Fin 6 → SignType) :=
  [![1, 1, -1, -1, 0, 0], ![1, 1, -1, 0, -1, -1], ![1, 1, 0, 1, -1, -1], ![0, 0, 1, 1, -1, -1]]

/-- One cocircuit of each pair `C`, `-C` for the regular octahedron. -/
def octahedronCocircuits₁ : List (Fin 6 → SignType) :=
  [![0, 0, 0, 0, 1, -1], ![0, 0, 1, -1, 0, 0], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 1, 0],
    ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 0, 1, 0], ![1, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 1, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0], ![1, -1, 0, 0, 0, 0]]

/-- One cocircuit of each pair `C`, `-C` for the second octahedron. -/
def octahedronCocircuits₂ : List (Fin 6 → SignType) :=
  [![0, 0, 0, 0, 1, -1], ![1, 0, 1, -1, 0, 0], ![0, 1, 1, -1, 0, 0], ![0, 0, 1, -1, -1, 0],
    ![0, 0, 1, -1, 0, -1], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 1],
    ![0, 1, 1, 0, 1, 0], ![1, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 1],
    ![1, 0, 1, 0, 1, 0], ![1, -1, 0, 0, 0, 0]]

/-! ### The checks -/

/-- The coordinates of the first octahedron. -/
private def W₁ : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The coordinates of the second octahedron, multiplied by `6`. -/
private def W₂ : Fin 6 → Fin 3 → ℤ :=
  ![![6, 1, 0], ![-6, 0, 0], ![0, 6, 0], ![0, -6, 0], ![0, 0, 6], ![0, 0, -6]]

private theorem hW₁ (i : Fin 6) (j : Fin 3) : ((1 : ℤ) : ℝ) * octahedron₁ i j = W₁ i j := by
  fin_cases i <;> fin_cases j <;> simp [octahedron₁, W₁]

private theorem hW₂ (i : Fin 6) (j : Fin 3) : ((6 : ℤ) : ℝ) * octahedron₂ i j = W₂ i j := by
  fin_cases i <;> fin_cases j <;> simp [octahedron₂, W₂]

private theorem vectors₁ : ∀ X ∈ octahedronCircuits₁, X ∈ (pointMatroid octahedron₁).vectors := by
  have h : ∀ X ∈ octahedronCircuits₁, ∃ c ∈ ([![1, 1, -1, -1, 0, 0], ![1, 1, 0, 0, -1, -1],
      ![0, 0, 1, 1, -1, -1]] : List (Fin 6 → ℤ)), (∑ i, c i = 0 ∧ ∀ j, ∑ i, c i * W₁ i j = 0) ∧
        ∀ i, SignType.sign (c i) = X i := by decide +kernel
  intro X hX
  obtain ⟨c, -, ⟨h0, h1⟩, h2⟩ := h X hX
  exact mem_vectors_of_intCast one_ne_zero hW₁ c h0 h1 h2

private theorem vectors₂ : ∀ X ∈ octahedronCircuits₂, X ∈ (pointMatroid octahedron₂).vectors := by
  have h : ∀ X ∈ octahedronCircuits₂, ∃ c ∈ ([![12, 12, -13, -11, 0, 0], ![12, 12, -2, 0, -11, -11],
      ![12, 12, 0, 2, -13, -13], ![0, 0, 1, 1, -1, -1]] : List (Fin 6 → ℤ)),
      (∑ i, c i = 0 ∧ ∀ j, ∑ i, c i * W₂ i j = 0) ∧ ∀ i, SignType.sign (c i) = X i := by
    decide +kernel
  intro X hX
  obtain ⟨c, -, ⟨h0, h1⟩, h2⟩ := h X hX
  exact mem_vectors_of_intCast (by norm_num) hW₂ c h0 h1 h2

private theorem covectors₁ :
    ∀ X ∈ octahedronCocircuits₁, X ∈ (pointMatroid octahedron₁).covectors := by
  have h : ∀ X ∈ octahedronCocircuits₁, ∃ a ∈ ([(0, ![0, 0, 1]), (0, ![0, 1, 0]),
      (1, ![-1, -1, -1]), (1, ![-1, -1, 1]), (1, ![-1, 1, -1]), (1, ![-1, 1, 1]),
      (1, ![1, -1, -1]), (1, ![1, -1, 1]), (1, ![1, 1, -1]), (1, ![1, 1, 1]), (0, ![1, 0, 0])] :
      List (ℤ × (Fin 3 → ℤ))), ∀ i, SignType.sign (a.1 + ∑ j, a.2 j * W₁ i j) = X i := by
    decide +kernel
  intro X hX
  obtain ⟨a, -, h0⟩ := h X hX
  exact mem_covectors_of_intCast hW₁ a.1 a.2 h0

private theorem covectors₂ :
    ∀ X ∈ octahedronCocircuits₂, X ∈ (pointMatroid octahedron₂).covectors := by
  have h : ∀ X ∈ octahedronCocircuits₂, ∃ a ∈ ([(0, ![0, 0, 1]), (0, ![0, 1, 0]), (0, ![-1, 6, 0]),
      (-6, ![-1, 12, -1]), (-6, ![-1, 12, 1]), (36, ![-5, -6, -6]), (36, ![-5, -6, 6]),
      (36, ![-7, 6, -6]), (36, ![-7, 6, 6]), (6, ![1, -1, -1]), (6, ![1, -1, 1]),
      (6, ![1, 1, -1]), (6, ![1, 1, 1]), (0, ![1, 0, 0])] : List (ℤ × (Fin 3 → ℤ))),
      ∀ i, SignType.sign (a.1 + ∑ j, a.2 j * W₂ i j) = X i := by decide +kernel
  intro X hX
  obtain ⟨a, -, h0⟩ := h X hX
  exact mem_covectors_of_intCast hW₂ a.1 a.2 h0

private theorem cocircuits₁ :
    (pointMatroid octahedron₁).covectors = orthogonal {X | X ∈ octahedronCircuits₁} ∧
      (pointMatroid octahedron₁).cocircuits =
        {X | X ∈ octahedronCocircuits₁ ∨ -X ∈ octahedronCocircuits₁} :=
  cocircuits_eq_of_signCheck vectors₁ covectors₁ (by decide +kernel)

private theorem circuits₁ :
    (pointMatroid octahedron₁).vectors = orthogonal {X | X ∈ octahedronCocircuits₁} ∧
      (pointMatroid octahedron₁).circuits =
        {X | X ∈ octahedronCircuits₁ ∨ -X ∈ octahedronCircuits₁} :=
  circuits_eq_of_signCheck vectors₁ covectors₁ (by decide +kernel)

private theorem cocircuits₂ :
    (pointMatroid octahedron₂).covectors = orthogonal {X | X ∈ octahedronCircuits₂} ∧
      (pointMatroid octahedron₂).cocircuits =
        {X | X ∈ octahedronCocircuits₂ ∨ -X ∈ octahedronCocircuits₂} :=
  cocircuits_eq_of_signCheck vectors₂ covectors₂ (by decide +kernel)

private theorem circuits₂ :
    (pointMatroid octahedron₂).vectors = orthogonal {X | X ∈ octahedronCocircuits₂} ∧
      (pointMatroid octahedron₂).circuits =
        {X | X ∈ octahedronCircuits₂ ∨ -X ∈ octahedronCircuits₂} :=
  circuits_eq_of_signCheck vectors₂ covectors₂ (by decide +kernel)

/-- The number of the elements of a list and of their negatives. -/
private theorem ncard_eq (L : List (Fin 6 → SignType))
    (h : (L ++ L.map Neg.neg).Nodup) : {X | X ∈ L ∨ -X ∈ L}.ncard = 2 * L.length := by
  have h1 : {X | X ∈ L ∨ -X ∈ L} = ((L ++ L.map Neg.neg).toFinset : Set (Fin 6 → SignType)) := by
    ext X
    rw [List.coe_toFinset, mem_ofPred_eq, mem_ofPred_eq, List.mem_append, List.mem_map]
    exact or_congr_right ⟨fun h => ⟨_, h, neg_neg X⟩, fun ⟨Y, hY, h⟩ => by rwa [← h, neg_neg]⟩
  rw [h1, ncard_coe_finset, List.toFinset_card_of_nodup h, List.length_append, List.length_map,
    two_mul]

/-- **Example 6.3, circuits and cocircuits** (pp. 155–156). The complete lists of the signed
circuits and cocircuits of the two octahedra. -/
theorem example_6_3_lists :
    ((pointMatroid octahedron₁).circuits =
        {C | C ∈ octahedronCircuits₁ ∨ -C ∈ octahedronCircuits₁} ∧
      (pointMatroid octahedron₁).cocircuits =
        {C | C ∈ octahedronCocircuits₁ ∨ -C ∈ octahedronCocircuits₁}) ∧
    (pointMatroid octahedron₂).circuits = {C | C ∈ octahedronCircuits₂ ∨ -C ∈ octahedronCircuits₂} ∧
      (pointMatroid octahedron₂).cocircuits =
        {C | C ∈ octahedronCocircuits₂ ∨ -C ∈ octahedronCocircuits₂} :=
  ⟨⟨circuits₁.2, cocircuits₁.2⟩, circuits₂.2, cocircuits₂.2⟩

/-- **Example 6.3, numbers** (pp. 155–156). The regular octahedron has `3` pairs of circuits and
`11` pairs of cocircuits, the second octahedron has `4` pairs of circuits and `14` pairs of
cocircuits. -/
theorem example_6_3_numbers :
    ((pointMatroid octahedron₁).circuits.ncard = 2 * 3 ∧
      (pointMatroid octahedron₁).cocircuits.ncard = 2 * 11) ∧
    (pointMatroid octahedron₂).circuits.ncard = 2 * 4 ∧
      (pointMatroid octahedron₂).cocircuits.ncard = 2 * 14 := by
  rw [circuits₁.2, cocircuits₁.2, circuits₂.2, cocircuits₂.2]
  exact ⟨⟨ncard_eq _ (by decide +kernel), ncard_eq _ (by decide +kernel)⟩,
    ncard_eq _ (by decide +kernel), ncard_eq _ (by decide +kernel)⟩

/-- The two lists of circuits have the same orthogonal nonnegative sign vectors. -/
private theorem faces_aux : ∀ X : Fin 6 → Bool,
    (∀ C ∈ octahedronCircuits₁, C ⟂ₛ fun i => if X i then 0 else 1) ↔
      ∀ C ∈ octahedronCircuits₂, C ⟂ₛ fun i => if X i then 0 else 1 := by
  simp only [Orth]
  decide +kernel

/-- **Example 6.3** (p. 155). The points of each of the two octahedra are the six different vertices
of their convex hull. The two octahedra are combinatorially equivalent with the given labels of the
vertices, but their oriented matroids are different. -/
theorem example_6_3 :
    ConvexIndependent ℝ octahedron₁ ∧ ConvexIndependent ℝ octahedron₂ ∧
      LabelledEquivalent octahedron₁ octahedron₂ ∧
      pointMatroid octahedron₁ ≠ pointMatroid octahedron₂ := by
  classical
  have key : ∀ L : List (Fin 6 → SignType),
      (∀ C ∈ L ++ L.map Neg.neg, 2 ≤ (Finset.univ.filter fun i => C i = 1).card) →
      ∀ C ∈ {C | C ∈ L ∨ -C ∈ L}, 2 ≤ {i | C i = 1}.ncard := by
    intro L h C hC
    have h1 : {i | C i = 1} = ((Finset.univ.filter fun i => C i = 1 : Finset (Fin 6)) :
        Set (Fin 6)) := by simp
    rw [h1, ncard_coe_finset]
    refine h C (List.mem_append.2 (hC.imp_right fun h => List.mem_map.2 ⟨_, h, neg_neg C⟩))
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · rw [convexIndependent_iff_circuits, circuits₁.2]
    exact key _ (by decide +kernel)
  · rw [convexIndependent_iff_circuits, circuits₂.2]
    exact key _ (by decide +kernel)
  · rw [labelledEquivalent_iff]
    intro J
    rw [isFaceSet_iff_indicator, isFaceSet_iff_indicator, cocircuits₁.1, cocircuits₂.1]
    have h := faces_aux fun i => decide (i ∈ J)
    simp only [decide_eq_true_eq] at h
    exact h
  · have h1 := example_6_3_numbers.1.1
    rw [h, example_6_3_numbers.2.1] at h1
    omega

/-- **Example 6.3, affine maps** (p. 155). No affine isomorphism carries the regular octahedron to
the second octahedron. -/
theorem example_6_3_affine :
    ¬∃ φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
      φ '' convexHull ℝ (range octahedron₁) = convexHull ℝ (range octahedron₂) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨h1, h2, -, -⟩ := example_6_3
  -- the isomorphism permutes the vertices
  have hM : pointMatroid (φ ∘ octahedron₁) = pointMatroid octahedron₁ :=
    pointMatroid_affineMap_comp (φ := φ.toAffineMap) φ.injective
  have h1' : ConvexIndependent ℝ (φ ∘ octahedron₁) := by
    rwa [convexIndependent_iff_circuits, hM, ← convexIndependent_iff_circuits]
  obtain ⟨hi1, he1⟩ := convexIndependent_iff_extremePoints.1 h1'
  obtain ⟨hi2, he2⟩ := convexIndependent_iff_extremePoints.1 h2
  have hr : range (φ ∘ octahedron₁) = range octahedron₂ := by
    rw [← he1, ← he2, ← hφ, range_comp]
    exact congrArg _ (φ.toAffineMap.image_convexHull _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Fin 6 ≃ Fin 6, octahedron₂ ∘ π = φ ∘ octahedron₁ := by
    choose f hf using fun i => hr.le (mem_range_self i)
    have hinj : Function.Injective f := fun i j hij => hi1 (by rw [← hf, ← hf, hij])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), funext hf⟩
  -- so the numbers of the circuits agree
  have hcirc : (pointMatroid octahedron₁).circuits =
      (· ∘ π) '' (pointMatroid octahedron₂).circuits := by
    have ht : ∀ X : Fin 6 → SignType, twist π 1 X = X ∘ π := fun X =>
      funext fun i => by simp [twist]
    have hiso : IsSignedIso (pointMatroid octahedron₁)
        (pointMatroid octahedron₂) π 1 := fun X => by
      rw [ht, ← hM, ← hπ, ← restrict_pointMatroid, mem_covectors_restrict]
      exact ⟨fun ⟨Y, hY, h⟩ => π.surjective.injective_comp_right h ▸ hY, fun h => ⟨X, h, rfl⟩⟩
    ext X
    constructor
    · intro hX
      refine ⟨X ∘ π.symm, (hiso.mem_circuits_iff _).1 ?_, ?_⟩
      · rw [ht, Function.comp_assoc, π.symm_comp_self, Function.comp_id]
        exact hX
      · exact funext fun i => congrArg X (π.symm_apply_apply i)
    · rintro ⟨Y, hY, rfl⟩
      change Y ∘ π ∈ _
      rw [← ht]
      exact (hiso.mem_circuits_iff Y).2 hY
  have hn := example_6_3_numbers.1.1
  rw [hcirc, ncard_image_of_injective _ π.surjective.injective_comp_right,
    example_6_3_numbers.2.1] at hn
  omega

/-! ### Gale diagrams -/

/-- The Gale transform of the regular octahedron. -/
def octahedronGale₁ : Fin 6 → Fin 2 → ℝ :=
  ![![0, 1], ![0, 1], ![1, 0], ![1, 0], ![-1, -1], ![-1, -1]]

/-- The Gale transform of the second octahedron. -/
noncomputable def octahedronGale₂ : Fin 6 → Fin 2 → ℝ :=
  ![![0, 1], ![0, 1], ![1, 0], ![1, 1 / 6], ![-1, -(13 / 12)], ![-1, -(13 / 12)]]

private theorem values_gale (g : Fin 6 → Fin 2 → ℝ) (c : Fin 6 → ℝ) :
    c ∈ values ℝ g ↔ ∃ s t : ℝ, ∀ i, s * g i 0 + t * g i 1 = c i := by
  rw [mem_values]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f ![1, 0], f ![0, 1], fun i => ?_⟩
    rw [← hf, mul_comm, mul_comm (f _), ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
      ← map_add]
    congr 1
    ext j
    fin_cases j <;> simp
  · rintro ⟨s, t, h⟩
    refine ⟨s • LinearMap.proj 0 + t • LinearMap.proj 1, fun i => ?_⟩
    rw [← h]
    simp

/-- **Example 6.18, Gale transforms** (p. 169). For both octahedra the values of linear functionals
at the rows of the printed matrices are the affine dependences of the vertices. The rows span the
plane, so they are Gale diagrams. -/
theorem example_6_18_linear :
    (values ℝ octahedronGale₁ = dependences ℝ (fun i => ((1 : ℝ), octahedron₁ i)) ∧
      Submodule.span ℝ (range octahedronGale₁) = ⊤ ∧ IsGaleDiagram octahedron₁ octahedronGale₁) ∧
    values ℝ octahedronGale₂ = dependences ℝ (fun i => ((1 : ℝ), octahedron₂ i)) ∧
      Submodule.span ℝ (range octahedronGale₂) = ⊤ ∧
      IsGaleDiagram octahedron₂ octahedronGale₂ := by
  have h1 : values ℝ octahedronGale₁ = dependences ℝ fun i => ((1 : ℝ), octahedron₁ i) := by
    ext c
    rw [values_gale, mem_dependences_one_prod, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, octahedron₁, octahedronGale₁]
    simp
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have h2 : values ℝ octahedronGale₂ = dependences ℝ fun i => ((1 : ℝ), octahedron₂ i) := by
    ext c
    rw [values_gale, mem_dependences_one_prod, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, octahedron₂, octahedronGale₂]
    simp
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hs : ∀ g : Fin 6 → Fin 2 → ℝ, g 0 = ![0, 1] → g 2 = ![1, 0] →
      Submodule.span ℝ (range g) = ⊤ := by
    intro g h0 h2
    refine eq_top_iff.2 fun y _ => ?_
    have h3 : y = y 0 • g 2 + y 1 • g 0 := by
      rw [h0, h2]
      ext j
      fin_cases j <;> simp
    rw [h3]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  exact ⟨⟨h1, hs _ rfl rfl, isGaleDiagram_of_values_eq h1⟩, h2, hs _ rfl rfl,
    isGaleDiagram_of_values_eq h2⟩

/-- **Example 6.18, affine Gale diagrams** (p. 169). The line `y₀ + y₁ = 1` gives affine Gale
diagrams of dimension one with four positive and two negative points. In the coordinate `y₀` the
points are `0, 0, 1, 1, 1/2, 1/2` for the regular octahedron and `0, 0, 1, 6/7, 12/25, 12/25` for
the second octahedron. -/
theorem example_6_18_affine :
    IsAffineGaleDiagram octahedron₁ ![1, 1, 1, 1, -1, -1] (![0, 0, 1, 1, 1 / 2, 1 / 2] : _ → ℝ) ∧
      IsAffineGaleDiagram octahedron₂ ![1, 1, 1, 1, -1, -1]
        (![0, 0, 1, 6 / 7, 12 / 25, 12 / 25] : _ → ℝ) := by
  -- the coordinates `(y₀ + y₁, y₀)`
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun y => (y 0 + y 1, y 0)
      map_add' := fun y z => by
        ext
        · simp only [Pi.add_apply, Prod.fst_add]
          ring
        · rfl
      map_smul' := fun a y => by
        ext
        · simp [mul_add]
        · rfl
      invFun := fun p => ![p.2, p.1 - p.2]
      left_inv := fun y => by
        ext j
        fin_cases j <;> simp
      right_inv := fun p => by simp }
  have hL : ∀ y, L y = (y 0 + y 1, y 0) := fun y => rfl
  obtain ⟨⟨-, -, h1⟩, -, -, h2⟩ := example_6_18_linear
  constructor
  · refine Eq.mp ?_ ((isAffineGaleDiagram_iff_of_linearEquiv L fun i hi => ?_).2 h1)
    · congr 1 <;> funext i <;> fin_cases i <;> norm_num [hL, octahedronGale₁]
    · exfalso
      revert hi
      fin_cases i <;> norm_num [hL, octahedronGale₁]
  · refine Eq.mp ?_ ((isAffineGaleDiagram_iff_of_linearEquiv L fun i hi => ?_).2 h2)
    · congr 1 <;> funext i <;> fin_cases i <;> norm_num [hL, octahedronGale₂]
    · exfalso
      revert hi
      fin_cases i <;> norm_num [hL, octahedronGale₂]

end LecturesOnPolytopes
