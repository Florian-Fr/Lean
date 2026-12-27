module

public import TopComb.Convex.VPolyhedron
public import TopComb.Polytope.Product
public import TopComb.Polytopes.FaceLattice
public import TopComb.Polytopes.PiFaces
public import TopComb.Polytopes.PolarPairing

/-!
# Mapping polytopes

The affine maps `x ↦ A x + z` from `V` to `W` form the vector space `(V →L[ℝ] W) × W` of dimension
`(dim V + 1) dim W`. For polytopes `P` in `V` and `Q` in `W` the maps that send `P` to `Q` form the
**mapping polytope** of `P` and `Q`.

* `TopComb.Polytopes.mappingPolytope`.
* `TopComb.Polytopes.isPolytope_mappingPolytope`: **it is a polytope** if the affine hull of `P` is
  `V`.
* `TopComb.Polytopes.affineDim_mappingPolytope`: **it has the dimension `(dim V + 1) dim W`** if `Q`
  has interior points.
* `TopComb.Polytopes.exists_linearEquiv_mappingPolytope_simplex`: **for a simplex with the vertex
  set `ι` the mapping polytope is linearly isomorphic to the power `Q ^ ι`**, by the images of the
  vertices; `TopComb.Polytopes.exists_linearEquiv_mappingPolytope_point`: for a point it is
  isomorphic to `Q`.
* `TopComb.Polytopes.exists_linearEquiv_mappingPolytope_prod`: the maps to a product are the pairs
  of maps to the factors.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.16 and Examples 9.17.
-/

@[expose] public section

open Module Set Convex

namespace TopComb.Polytopes

variable {V W W' ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The **mapping polytope** of `P` and `Q`: the pairs `(A, z)` of a linear map and a vector such
that the affine map `x ↦ A x + z` sends `P` to `Q`. -/
def mappingPolytope (P : Set V) (Q : Set W) : Set ((V →L[ℝ] W) × W) :=
  {f | MapsTo (fun x => f.1 x + f.2) P Q}

theorem mem_mappingPolytope {P : Set V} {Q : Set W} {f : (V →L[ℝ] W) × W} :
    f ∈ mappingPolytope P Q ↔ ∀ x ∈ P, f.1 x + f.2 ∈ Q := Iff.rfl

/-- The evaluation of the maps `x ↦ A x + z` at the points `p i`. -/
def evalPoints (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (p : ι → V) :
    ((V →L[ℝ] W) × W) →ₗ[ℝ] ι → W where
  toFun f i := f.1 (p i) + f.2
  map_add' f g := funext fun i => by simp [add_add_add_comm]
  map_smul' c f := funext fun i => by simp

@[simp] theorem evalPoints_apply (p : ι → V) (f : (V →L[ℝ] W) × W) (i : ι) :
    evalPoints W p f i = f.1 (p i) + f.2 := rfl

/-- The affine map `x ↦ A x + z`. -/
def pairToAffineMap (f : (V →L[ℝ] W) × W) : V →ᵃ[ℝ] W :=
  f.1.toLinearMap.toAffineMap + AffineMap.const ℝ V f.2

@[simp] theorem pairToAffineMap_apply (f : (V →L[ℝ] W) × W) (x : V) :
    pairToAffineMap f x = f.1 x + f.2 := rfl

/-- A map sends the convex hull of the points `p i` to the convex set `Q` if and only if it sends
the points to `Q`. -/
theorem mappingPolytope_convexHull_range {Q : Set W} (hQ : Convex ℝ Q) (p : ι → V) :
    mappingPolytope (convexHull ℝ (range p)) Q = evalPoints W p ⁻¹' univ.pi fun _ => Q := by
  ext f
  constructor
  · exact fun h i _ => h (subset_convexHull ℝ (range p) (mem_range_self i))
  · intro h
    refine mapsTo_iff_image_subset.2 ?_
    change pairToAffineMap f '' _ ⊆ Q
    rw [AffineMap.image_convexHull]
    refine convexHull_min ?_ hQ
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h i (mem_univ i)

/-- Affine maps are determined by their values on points that span the space. -/
theorem evalPoints_injective {p : ι → V} (hp : affineSpan ℝ (range p) = ⊤) :
    Function.Injective (evalPoints W p) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h0 : pairToAffineMap f = 0 := by
    refine AffineMap.ext_on hp ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun hf i
  have h1 : ∀ x : V, f.1 x + f.2 = 0 := fun x => congrArg (fun g : V →ᵃ[ℝ] W => g x) h0
  have h2 : f.2 = 0 := by simpa using h1 0
  refine Prod.ext (ContinuousLinearMap.ext fun x => ?_) h2
  simpa [h2] using h1 x

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {P : Set V} {Q : Set W}

omit [FiniteDimensional ℝ V] in
/-- **The mapping polytope is a polytope** if the affine hull of `P` is the space. -/
theorem isPolytope_mappingPolytope (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hPs : affineSpan ℝ P = ⊤) : IsPolytope (mappingPolytope P Q) := by
  obtain ⟨s, rfl⟩ := hP
  let p : s → V := (↑)
  have hs : (s : Set V) = range p := Subtype.range_coe.symm
  rw [hs] at hPs ⊢
  rw [affineSpan_convexHull] at hPs
  have hinj := evalPoints_injective (W := W) hPs
  have h1 := (isPolytope_pi fun _ : s => hQ).inter_affineSubspace
    (LinearMap.range (evalPoints W p)).toAffineSubspace
  have h2 := isPolytope_preimage (ψ := (evalPoints W p).toAffineMap) hinj
    inter_subset_right h1
  rw [mappingPolytope_convexHull_range hQ.convex]
  convert h2 using 1
  ext f
  exact ⟨fun h => ⟨h, f, rfl⟩, fun h => h.1⟩

/-- If `Q` has interior points, the mapping polytope has interior points: the constant map to an
interior point of `Q` is one of them. -/
theorem interior_mappingPolytope_nonempty (hP : IsPolytope P) (hQ : Convex ℝ Q)
    (hQi : (interior Q).Nonempty) : (interior (mappingPolytope P Q)).Nonempty := by
  obtain ⟨s, rfl⟩ := hP
  let p : s → V := (↑)
  have hs : (s : Set V) = range p := Subtype.range_coe.symm
  rw [hs, mappingPolytope_convexHull_range hQ]
  obtain ⟨q, hq⟩ := hQi
  have hc : Continuous (evalPoints W p) := (evalPoints W p).continuous_of_finiteDimensional
  refine ⟨(0, q), interior_maximal (preimage_mono (pi_mono fun _ _ => interior_subset))
    ((isOpen_set_pi finite_univ fun _ _ => isOpen_interior).preimage hc) ?_⟩
  intro i _
  simpa using hq

/-- The space of the affine maps from `V` to `W` has the dimension `(dim V + 1) dim W`. -/
theorem finrank_affineMaps :
    finrank ℝ ((V →L[ℝ] W) × W) = (finrank ℝ V + 1) * finrank ℝ W := by
  rw [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V)
    (F' := W)).finrank_eq, Module.finrank_linearMap, add_one_mul]

/-- **The dimension of the mapping polytope** is `(dim V + 1) dim W`. -/
theorem affineDim_mappingPolytope (hP : IsPolytope P) (hQ : Convex ℝ Q)
    (hQi : (interior Q).Nonempty) :
    affineDim (mappingPolytope P Q) = (finrank ℝ V + 1) * finrank ℝ W := by
  rw [affineDim_eq_finrank (interior_mappingPolytope_nonempty hP hQ hQi), finrank_affineMaps]

/-- **The maps from a simplex**: if the points `p i` are affinely independent and span `V`, the
images of the points can be chosen independently in `Q`. The evaluation at the points is a linear
isomorphism that sends the mapping polytope to the product of copies of `Q`. -/
theorem exists_linearEquiv_mappingPolytope_simplex [Finite ι] {p : ι → V}
    (hp : AffineIndependent ℝ p) (hs : affineSpan ℝ (range p) = ⊤) (hQ : Convex ℝ Q) :
    ∃ e : ((V →L[ℝ] W) × W) ≃ₗ[ℝ] (ι → W), (∀ f i, e f i = f.1 (p i) + f.2) ∧
      e '' mappingPolytope (convexHull ℝ (range p)) Q = univ.pi fun _ => Q := by
  have := Fintype.ofFinite ι
  have hd : finrank ℝ ((V →L[ℝ] W) × W) = finrank ℝ (ι → W) := by
    rw [finrank_affineMaps, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 hs]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq (evalPoints W p) (evalPoints_injective hs) hd,
    fun _ _ => rfl, ?_⟩
  rw [mappingPolytope_convexHull_range hQ]
  exact image_preimage_eq _ (LinearEquiv.ofInjectiveOfFinrankEq (evalPoints W p)
    (evalPoints_injective hs) hd).surjective

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The maps from a point** to `Q` form a copy of `Q`. -/
theorem exists_linearEquiv_mappingPolytope_point [Subsingleton V] (hP : P.Nonempty) :
    ∃ e : ((V →L[ℝ] W) × W) ≃ₗ[ℝ] W, (∀ f, ∀ x ∈ P, e f = f.1 x + f.2) ∧
      e '' mappingPolytope P Q = Q := by
  let e : ((V →L[ℝ] W) × W) ≃ₗ[ℝ] W :=
    LinearEquiv.ofBijective (LinearMap.snd ℝ (V →L[ℝ] W) W)
      ⟨fun f g h => Prod.ext (Subsingleton.elim _ _) h, fun w => ⟨(0, w), rfl⟩⟩
  have he : ∀ f x, e f = f.1 x + f.2 := fun f x => by
    rw [Subsingleton.elim x 0, map_zero, zero_add]
    rfl
  refine ⟨e, fun f x _ => he f x, ?_⟩
  obtain ⟨x, hx⟩ := hP
  refine Subset.antisymm ?_ fun q hq => ⟨(0, q), fun y _ => ?_, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [he f x]
    exact hf hx
  · simpa using hq

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The maps to a product** are the pairs of maps to the factors. -/
theorem exists_linearEquiv_mappingPolytope_prod {Q' : Set W'} :
    ∃ e : ((V →L[ℝ] W × W') × (W × W')) ≃ₗ[ℝ] ((V →L[ℝ] W) × W) × ((V →L[ℝ] W') × W'),
      (∀ f x, ((e f).1.1 x + (e f).1.2, (e f).2.1 x + (e f).2.2) = f.1 x + f.2) ∧
        e '' mappingPolytope P (Q ×ˢ Q') = mappingPolytope P Q ×ˢ mappingPolytope P Q' := by
  let e : ((V →L[ℝ] W × W') × (W × W')) ≃ₗ[ℝ] ((V →L[ℝ] W) × W) × ((V →L[ℝ] W') × W') :=
    { toFun := fun f => (((ContinuousLinearMap.fst ℝ W W').comp f.1, f.2.1),
        ((ContinuousLinearMap.snd ℝ W W').comp f.1, f.2.2))
      invFun := fun g => (g.1.1.prod g.2.1, (g.1.2, g.2.2))
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp
      left_inv := fun f => rfl
      right_inv := fun g => rfl }
  have he : ∀ f x, ((e f).1.1 x + (e f).1.2, (e f).2.1 x + (e f).2.2) = f.1 x + f.2 :=
    fun f x => rfl
  refine ⟨e, he, ?_⟩
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun x hx => (hf hx).1, fun x hx => (hf hx).2⟩
  · exact fun h => ⟨e.symm g, fun x hx => ⟨h.1 hx, h.2 hx⟩, e.apply_symm_apply g⟩

end TopComb.Polytopes
