module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TopComb.Cohomology.DoubleCover.SimplicialComplexFormula
public import TopComb.OrderedCellComplexes.DeterminantBound
public import TopComb.OrderedCellComplexes.ProductSpaces

/-!
# Periodic triangulations of `ℝⁿ` and the rank of the determinant

A **`ℤⁿ`-invariant triangulation of `ℝⁿ`** is a simplicial complex `K` with a simplicial action of
`ℤⁿ` and a homeomorphism `h : |K| ≃ₜ ℝⁿ` such that `h (g • x) = h x + g`. The images of the
simplices may be curved, and simplices of the quotient `|K| / ℤⁿ` may have equal vertices, or may
have the same set of vertices. The number of orbits of `n`-dimensional simplices is at least the
rank of the determinant of `n × n` matrices.

The proof orders the vertices of `K` by the lexicographic order of their images in `ℝⁿ`. This order
is invariant under translations, so the orbits of simplices form a trisp (Δ-complex) with space
`ℝⁿ / ℤⁿ`, and `TopComb.GluingData.detRank_le_card_simplex_of_cupProd_ne_zero` applies to `n`
classes of degree one with nonzero product.

## Main results

* `TopComb.simplexOrbits`: the set of orbits of the simplices of a given dimension;
* `TopComb.detRank_le_encard_simplexOrbits`: the number of orbits of `n`-dimensional simplices is at
  least `rank(detₙ)`;
* `TopComb.pow_le_factorial_mul_encard_simplexOrbits`: it is at least `nⁿ⁻¹ / (n - 1)!`.

## References

* S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of `ℝⁿ`*,
  arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction SSet Topology TauCeti
open _root_.AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

open GluingData

/-! ### Orbits of simplices -/

/-- **The set of orbits of the `m`-dimensional simplices** of a simplicial complex under the action
of a group on the vertices. -/
def simplexOrbits {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G]
    [MulAction G V] (m : ℕ) : Set (Set (Finset V)) :=
  {O | ∃ s ∈ K, s.card = m + 1 ∧
    O = Set.range fun g : G ↦ s.map ⟨(g • ·), MulAction.injective g⟩}

variable {V : Type} {K : AbstractSimplicialComplex V} {G : Type} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- The number of simplices of the quotient trisp is at most the number of orbits of simplices. -/
theorem card_simplex_orbitGluing_le [PartialOrder V] (hG : ∀ g : G, StrictMono (g • · : V → V))
    (m : ℕ) :
    ENat.card ((orbitGluing (orderedAction K hG)).Simplex m) ≤ (simplexOrbits K G m).encard := by
  have hv (g : G) (x : (orderedGluing K).Simplex m) :
      orderedVertices ((orderedAction K hG g).asHom.app _ x) =
        (orderedVertices x).map ⟨(g • ·), MulAction.injective g⟩ := by
    apply Finset.coe_injective
    rw [coe_orderedVertices, Finset.coe_map, coe_orderedVertices, ← Set.range_comp]
    rfl
  let f : (orbitGluing (orderedAction K hG)).Simplex m → simplexOrbits K G m := fun z ↦
    let x := (orbitsπ_surjective (orderedAction K hG) _ z).choose
    ⟨_, orderedVertices x, orderedVertices_mem x, card_orderedVertices x, rfl⟩
  refine ENat.card_le_card_of_injective (f := f) fun z z' h ↦ ?_
  have hz := (orbitsπ_surjective (orderedAction K hG) _ z).choose_spec
  have hz' := (orbitsπ_surjective (orderedAction K hG) _ z').choose_spec
  rw [← hz, ← hz']
  refine (orbitsπ_eq_iff (orderedAction K hG)).2 ?_
  have h1 : orderedVertices (orbitsπ_surjective (orderedAction K hG) _ z).choose ∈ (f z).1 :=
    ⟨1, by ext; simp⟩
  rw [h] at h1
  obtain ⟨g, hg⟩ := h1
  refine ⟨g, orderedVertex_injective (strictMono_eq_of_range_eq (strictMono_orderedVertex _)
    (strictMono_orderedVertex _) ?_)⟩
  rw [← coe_orderedVertices, ← coe_orderedVertices]
  exact congrArg _ ((hv g _).trans hg)

/-- The point of the realization given by a vertex. -/
def vertexPosition (K : AbstractSimplicialComplex V) (v : V) : K.Realization :=
  faceInclusion K ⟨{v}, K.singleton_mem v⟩ ⟨Finsupp.single v 1, by
    refine subset_convexHull ℝ _ ?_
    simp⟩

/-- The barycentric coordinates of a vertex. -/
theorem vertexPosition_val (v : V) : (vertexPosition K v).1 = Finsupp.single v 1 :=
  faceInclusion_val K _ _

/-- Different vertices give different points. -/
theorem injective_vertexPosition : Function.Injective (vertexPosition K) := fun v w h ↦ by
  have h1 := congrArg Subtype.val h
  rw [vertexPosition_val, vertexPosition_val] at h1
  exact Finsupp.single_left_injective one_ne_zero h1

/-- The points given by the vertices are permuted by a simplicial action. -/
theorem smul_vertexPosition (g : G) (v : V) :
    letI := realizationMulAction K G
    g • vertexPosition K v = vertexPosition K (g • v) := by
  classical
  let := realizationMulAction K G
  apply Subtype.ext
  refine (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _).trans ?_
  rw [vertexPosition_val, vertexPosition_val]
  exact Finsupp.mapDomain_single

/-! ### Periodic triangulations -/

/-- The projection `ℝⁿ → (ℝ/ℤ)ⁿ` to the torus. -/
def torusMap (n : ℕ) (x : Fin n → ℝ) : Fin n → UnitAddCircle := fun i ↦ (x i : UnitAddCircle)

/-- The projection to the torus is a quotient map. -/
theorem isQuotientMap_torusMap (n : ℕ) : IsQuotientMap (torusMap n) :=
  (IsOpenQuotientMap.piMap fun _ : Fin n ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- Two points have the same image in the torus if and only if they differ by an integral vector. -/
theorem torusMap_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    torusMap n x = torusMap n y ↔ ∃ g : Fin n → ℤ, y + (fun i ↦ (g i : ℝ)) = x := by
  rw [funext_iff]
  constructor
  · intro h
    choose g hg using fun i ↦ AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 (h i).symm)
    refine ⟨g, funext fun i ↦ ?_⟩
    have := hg i
    simp only [zsmul_eq_mul, mul_one] at this
    simp [this]
  · rintro ⟨g, rfl⟩ i
    simp [torusMap]

/-- **Periodic triangulations and the torus.** Let `ℤⁿ` act on a simplicial complex `K`, and let
`h : |K| ≃ₜ ℝⁿ` be a homeomorphism with `h (g • x) = h x + g`. Then there is a trisp with space
homeomorphic to the torus whose number of simplices of each dimension is at most the number of
orbits of simplices of `K`. -/
theorem exists_trisp_torus {n : ℕ} {V : Type} (K : AbstractSimplicialComplex V)
    [MulAction (Multiplicative (Fin n → ℤ)) V] [K.IsSimplicialAction (Multiplicative (Fin n → ℤ))]
    (h : K.Realization ≃ₜ (Fin n → ℝ))
    (hh : letI := realizationMulAction K (Multiplicative (Fin n → ℤ))
      ∀ (g : Fin n → ℤ) (x : K.Realization),
        h (Multiplicative.ofAdd g • x) = h x + fun i ↦ (g i : ℝ)) :
    ∃ S : GluingData.{0}, Nonempty (S.Space ≃ₜ (Fin n → UnitAddCircle)) ∧ ∀ m,
      ENat.card (S.Simplex m) ≤ (simplexOrbits K (Multiplicative (Fin n → ℤ)) m).encard := by
  let := realizationMulAction K (Multiplicative (Fin n → ℤ))
  let pos : V → Lex (Fin n → ℝ) := fun v ↦ toLex (h (vertexPosition K v))
  have hpos : Function.Injective pos :=
    toLex.injective.comp (h.injective.comp injective_vertexPosition)
  let : LinearOrder V := LinearOrder.lift' pos hpos
  have hG : ∀ g : Multiplicative (Fin n → ℤ), StrictMono (g • · : V → V) := by
    intro g v w hvw
    have h1 (v : V) : pos (g • v) = pos v + toLex fun i ↦ ((g.toAdd i : ℤ) : ℝ) := by
      change toLex (h (vertexPosition K (g • v))) = _
      rw [← smul_vertexPosition]
      exact congrArg toLex (hh g.toAdd _)
    change pos (g • v) < pos (g • w)
    rw [h1, h1]
    exact add_lt_add_left (show pos v < pos w from hvw) _
  let ρ := orderedAction K hG
  let := spaceMulAction ρ
  have hK := isOrderedComplex_of_linearOrder K
  let f : (orderedGluing K).Space ≃ₜ (Fin n → ℝ) := (orderedSpaceHomeomorph hK).trans h
  have hf (g : Fin n → ℤ) (z : (orderedGluing K).Space) :
      f (Multiplicative.ofAdd g • z) = f z + fun i ↦ (g i : ℝ) :=
    (congrArg h (orderedSpaceMap_smul hG _ z)).trans (hh g _)
  have hfib (x y : (orderedGluing K).Space) :
      GluingData.orbitSpaceMap ρ x = GluingData.orbitSpaceMap ρ y ↔
        torusMap n (f x) = torusMap n (f y) := by
    rw [orbitSpaceMap_eq_iff, torusMap_eq_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.toAdd, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨Multiplicative.ofAdd g, ?_⟩⟩
    · rw [← hf]
      exact congrArg f hg
    · exact f.injective ((hf g y).trans hg)
  exact ⟨orbitGluing ρ, ⟨(isQuotientMap_orbitSpaceMap ρ).homeomorphOfFibers
    ((isQuotientMap_torusMap n).comp f.isQuotientMap) hfib⟩, card_simplex_orbitGluing_le hG⟩

/-- **Periodic triangulations of `ℝⁿ`.** Let `K` be a simplicial complex with a simplicial action of
`ℤⁿ` and let `h : |K| ≃ₜ ℝⁿ` be a homeomorphism with `h (g • x) = h x + g` for all `g ∈ ℤⁿ`. Then
the number of `ℤⁿ`-orbits of `n`-dimensional simplices of `K` is at least `rank(detₙ)`. The images
of the simplices in `ℝⁿ` need not be flat. This is Theorem 1.5 of arXiv:2509.22333. -/
theorem detRank_le_encard_simplexOrbits {n : ℕ} {V : Type} (K : AbstractSimplicialComplex V)
    [MulAction (Multiplicative (Fin n → ℤ)) V] [K.IsSimplicialAction (Multiplicative (Fin n → ℤ))]
    (h : K.Realization ≃ₜ (Fin n → ℝ))
    (hh : letI := realizationMulAction K (Multiplicative (Fin n → ℤ))
      ∀ (g : Fin n → ℤ) (x : K.Realization),
        h (Multiplicative.ofAdd g • x) = h x + fun i ↦ (g i : ℝ)) :
    (detRank ℝ n : ℕ∞) ≤ (simplexOrbits K (Multiplicative (Fin n → ℤ)) n).encard := by
  obtain ⟨S, ⟨e⟩, hS⟩ := exists_trisp_torus K h hh
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_torus ℝ n
  have h1 := detRank_le_card_simplex_of_cupProd_ne_zero (S := S) two_ne_zero odd_one _
    (cupProd_map_homeomorph_ne_zero e hα)
  rw [mul_one] at h1
  exact h1.trans (hS n)

/-- **The explicit bound for periodic triangulations**: the number of `ℤⁿ`-orbits of `n`-dimensional
simplices of a `ℤⁿ`-invariant triangulation of `ℝⁿ` is at least `nⁿ⁻¹ / (n - 1)!`. This is the
second bound of Theorem 1.5 of arXiv:2509.22333. -/
theorem pow_le_factorial_mul_encard_simplexOrbits {n : ℕ} {V : Type}
    (K : AbstractSimplicialComplex V) [MulAction (Multiplicative (Fin n → ℤ)) V]
    [K.IsSimplicialAction (Multiplicative (Fin n → ℤ))] (h : K.Realization ≃ₜ (Fin n → ℝ))
    (hh : letI := realizationMulAction K (Multiplicative (Fin n → ℤ))
      ∀ (g : Fin n → ℤ) (x : K.Realization),
        h (Multiplicative.ofAdd g • x) = h x + fun i ↦ (g i : ℝ)) :
    (n ^ (n - 1) : ℕ∞) ≤
      (n - 1).factorial * (simplexOrbits K (Multiplicative (Fin n → ℤ)) n).encard :=
  pow_le_factorial_mul_of_detRank_le (detRank_le_encard_simplexOrbits K h hh)

end TopComb
