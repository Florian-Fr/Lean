module

public import TopComb.Arrangement.FaceCounts.LowestVertices
public import TopComb.Arrangement.FaceCounts.SetArrangements
public import TopComb.Arrangement.Salvetti.FacePoset
public import TopComb.Arrangement.Zaslavsky.Topology

/-!
# The faces of a real arrangement as connected components

For finitely many affine forms `f i` on a finite-dimensional real vector space let `L` be an
intersection of some of the hyperplanes. The components of the set of the points of `L` that lie on
none of the hyperplanes that do not contain `L` are the faces of the arrangement that span `L`. So
the faces given by sign vectors are the faces of the arrangement of the sets `{x | f i x = 0}` in
the sense of `TopComb.SetArrangement`.

## Main results

* `AffineArrangement.face_hyperplanes`: the face of a point in the arrangement of the hyperplanes is
  the set of the points with the same signs.
* `AffineArrangement.connectedComponentIn_flat`: the components of a flat without the hyperplanes
  that do not contain it.
* `AffineArrangement.closure_faceSet_eq_closedFace`: the closure of a face consists of the
  points whose sign vector conforms to the sign vector of the face.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.1 and 6.2.
-/

@[expose] public section

open Module Set

namespace TopComb.AffineArrangement

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : ι → V →ᵃ[ℝ] ℝ}

/-- **The two definitions of the faces agree**: in the arrangement of the hyperplanes `f i x = 0`
the face of `x` is the set of the points with the sign vector of `x`. -/
theorem face_hyperplanes (f : ι → V →ᵃ[ℝ] ℝ) (x : V) :
    SetArrangement.face (fun i => (hyperplane (f i) : Set V)) x = faceSet f (signVector f x) := by
  have h1 : (fun i => (hyperplane (f i) : Set V)) = fun i => {x | f i x = 0} := by
    funext i
    ext x
    exact mem_hyperplane
  have h2 : {y | ∀ i, SignType.sign (f i y) = SignType.sign (f i x)} =
      faceSet f (signVector f x) := by
    ext y
    exact funext_iff.symm
  rw [h1, SetArrangement.face_zeroSets (p := fun i => f i)
    fun i => (f i).continuous_of_finiteDimensional, h2]
  exact ((convex_faceSet f _).isPreconnected.connectedComponentIn rfl)

/-- The faces of the arrangement of the hyperplanes are the nonempty sets of points with given
signs. -/
theorem faces_hyperplanes (f : ι → V →ᵃ[ℝ] ℝ) :
    SetArrangement.faces (fun i => (hyperplane (f i) : Set V)) = faceSet f '' faces f := by
  rw [SetArrangement.faces, faces, ← range_comp]
  exact congrArg range (funext (face_hyperplanes f))

omit [FiniteDimensional ℝ V] in
/-- Different faces have different sign vectors. -/
theorem injOn_faceSet : InjOn (faceSet f) (faces f) := by
  rintro _ ⟨x, rfl⟩ σ _ h
  have h1 : x ∈ faceSet f (signVector f x) := rfl
  rw [h] at h1
  exact h1

/-- **The faces that span a flat `L`** are the connected components of `L` without the hyperplanes
that do not contain `L`. -/
theorem connectedComponentIn_flat {t : Finset ι} {x : V} (hx : x ∈ flat f ⊤ t)
    (h : ∀ i, ¬flat f ⊤ t ≤ hyperplane (f i) → f i x ≠ 0) :
    connectedComponentIn ((flat f ⊤ t : Set V) \
      ⋃ i ∈ {i | ¬flat f ⊤ t ≤ hyperplane (f i)}, (hyperplane (f i) : Set V)) x =
        faceSet f (signVector f x) := by
  rw [← face_hyperplanes, SetArrangement.face]
  congr 1
  have h1 : ∀ i, f i x = 0 ↔ flat f ⊤ t ≤ hyperplane (f i) := fun i =>
    ⟨fun h0 => by_contra fun h2 => h i h2 h0, fun h2 => mem_hyperplane.1 (h2 hx)⟩
  ext y
  simp only [mem_sdiff, SetLike.mem_coe, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
    not_and, mem_hyperplane, SetArrangement.membershipClass, h1]
  constructor
  · exact fun ⟨hy, h2⟩ i => ⟨fun h3 => by_contra fun h4 => h2 i h4 h3,
      fun h3 => mem_hyperplane.1 (h3 hy)⟩
  · refine fun h2 => ⟨mem_flat.2 ⟨AffineSubspace.mem_top ℝ V y, fun i hi => (h2 i).2 ?_⟩,
      fun i h3 h4 => h3 ((h2 i).1 h4)⟩
    exact fun z hz => mem_hyperplane.2 ((mem_flat.1 hz).2 i hi)

/-- **The closure of a face**: a point lies in the closure of the face with the sign vector `σ` if
every form vanishes at the point or has the sign prescribed by `σ`. -/
theorem closure_faceSet_eq_closedFace [Fintype ι] {σ : ι → SignType} (hσ : σ ∈ faces f) :
    closure (faceSet f σ) = closedFace f σ :=
  closure_faceSet (⟨σ, hσ⟩ : Face f)

end TopComb.AffineArrangement
