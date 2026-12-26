module

public import TopComb.Arrangement.Zaslavsky.IntersectionPoset
public import TopComb.Arrangement.Zaslavsky.Regions

/-!
# The faces of an affine arrangement

A face of an arrangement of affine hyperplanes over an ordered field is a nonempty set of points at
which every form has a prescribed sign. The faces are given by their sign vectors. The faces whose
points span the flat `X` are the regions of the restriction of the arrangement to `X`, so
Zaslavsky's theorem on the number of regions gives the number of faces of every dimension.

## Main definitions

* `AffineArrangement.faces f`: the sign vectors of the faces;
* `AffineArrangement.faceSet f σ`: the set of the points with the signs `σ`;
* `AffineArrangement.faceSpan f σ`: the intersection of the hyperplanes of the forms that vanish on
  the face; by `AffineArrangement.affineSpan_faceSet` this is the affine span of the face;
* `AffineArrangement.faceDim f σ`: the dimension of a face.

## Main results

* `AffineArrangement.ncard_faces_dim`: **the number of faces of dimension `k`** is
  `(-1) ^ k * ∑ χ_X(-1)`, where the sum is over the flats `X` of dimension `k` and `χ_X` is the
  characteristic polynomial of the restriction to `X`.
* `AffineArrangement.ncard_faces_dim_eq_sum_mu`: the form with the Möbius function.
* `AffineArrangement.sum_faces_neg_one_pow`: the **Euler relation**: the sum of `(-1) ^ dim F` over
  all faces is `(-1) ^ dim V`.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- The sign vector of a point: the signs of all forms at this point. -/
def signVector (f : ι → V →ᵃ[K] K) (x : V) : ι → SignType := fun i => SignType.sign (f i x)

/-- **The faces of an affine arrangement**, given by their sign vectors. -/
def faces (f : ι → V →ᵃ[K] K) : Set (ι → SignType) := Set.range (signVector f)

/-- The set of the points with given signs. -/
def faceSet (f : ι → V →ᵃ[K] K) (σ : ι → SignType) : Set V := {x | signVector f x = σ}

variable {f : ι → V →ᵃ[K] K} {σ : ι → SignType} {x : V}

omit [IsStrictOrderedRing K] in
theorem signVector_eq_zero_iff {i : ι} : signVector f x i = 0 ↔ f i x = 0 := sign_eq_zero_iff

omit [IsStrictOrderedRing K] in
theorem regions_subset_faces : regions f ⊆ faces f := fun _ ⟨x, _, h⟩ => ⟨x, h⟩

omit [IsStrictOrderedRing K] in
/-- The regions are the faces on which no form vanishes. -/
theorem mem_regions_iff : σ ∈ regions f ↔ σ ∈ faces f ∧ ∀ i, σ i ≠ 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun i h => hx i (sign_eq_zero_iff.1 h)⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, fun i h' => h i (sign_eq_zero_iff.2 h'), rfl⟩

variable [Fintype ι]

/-- The intersection of the hyperplanes of the forms that have the sign `0` in `σ`. -/
def faceSpan (f : ι → V →ᵃ[K] K) (σ : ι → SignType) : AffineSubspace K V :=
  flat f ⊤ (Finset.univ.filter fun i => σ i = 0)

/-- **The dimension of a face**. -/
noncomputable def faceDim (f : ι → V →ᵃ[K] K) (σ : ι → SignType) : ℕ :=
  finrank K (faceSpan f σ).direction

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_faceSpan : x ∈ faceSpan f σ ↔ ∀ i, σ i = 0 → f i x = 0 := by
  simp [faceSpan]

omit [IsStrictOrderedRing K] in
theorem faceSet_subset_faceSpan : faceSet f σ ⊆ faceSpan f σ := by
  rintro x rfl
  exact mem_faceSpan.2 fun i h => sign_eq_zero_iff.1 h

/-- The affine span of a face is the intersection of the hyperplanes that contain the face. -/
theorem affineSpan_faceSet (hσ : σ ∈ faces f) : affineSpan K (faceSet f σ) = faceSpan f σ := by
  refine le_antisymm (affineSpan_le.2 faceSet_subset_faceSpan) fun y hy => ?_
  obtain ⟨x, rfl⟩ := hσ
  have hx : x ∈ faceSet f (signVector f x) := rfl
  obtain ⟨ε, hε, h⟩ := exists_pos_signsOn (f := f)
    (s := Finset.univ.filter fun i => f i x ≠ 0) (x := x) (by simp) (y - x)
  have h1 : x + ε • (y - x) ∈ faceSet f (signVector f x) := by
    funext i
    by_cases hi : f i x = 0
    · have h2 := mem_faceSpan.1 hy i (sign_eq_zero_iff.2 hi)
      rw [signVector, signVector, map_add_smul, linear_sub, h2, hi, sub_zero, mul_zero, add_zero]
    · exact signsOn_eq_iff.1 (h ε (abs_of_pos hε).le) i (by simp [hi])
  have h2 := AffineMap.lineMap_mem (ε⁻¹) (subset_affineSpan K _ hx) (subset_affineSpan K _ h1)
  convert h2 using 1
  rw [AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hε.ne', one_smul, vadd_eq_add, sub_add_cancel]

/-- The element of the intersection poset that is spanned by a face. -/
def faceFlat (σ : faces f) : IntersectionPoset f :=
  ⟨faceSpan f σ.1, by
    obtain ⟨_, x, rfl⟩ := σ
    exact ⟨x, faceSet_subset_faceSpan rfl⟩, _, rfl⟩

open IntersectionPoset in
omit [IsStrictOrderedRing K] in
/-- **The faces that span the flat `X` are the regions of the restriction of the arrangement to
`X`.** -/
theorem regionsOn_outer (X : IntersectionPoset f) :
    regionsOn f X.1 X.outer = {σ ∈ faces f | faceSpan f σ = X.1} := by
  have hs : ∀ x ∈ X.1, signsOn f X.outer x = signVector f x := fun x hx => funext fun i => by
    by_cases hi : i ∈ X.outer
    · exact signsOn_of_mem hi
    · rw [signsOn_of_notMem hi, eq_comm, signVector_eq_zero_iff]
      rw [mem_outer, not_not] at hi
      exact mem_hyperplane.1 (hi hx)
  ext σ
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    rw [hs x hx]
    refine ⟨⟨x, rfl⟩, ?_⟩
    refine congrArg toAffineSubspace (eq_of_forall (X := X) (Y := faceFlat ⟨_, x, rfl⟩)
      (le_iff.2 fun y hy => ?_) fun i hi h1 => ?_).symm
    · obtain ⟨s, hs⟩ := X.exists_flat_eq
      rw [← hs, mem_flat] at hx ⊢
      exact ⟨AffineSubspace.mem_top K V y, fun i hi =>
        mem_faceSpan.1 hy i (sign_eq_zero_iff.2 (hx.2 i hi))⟩
    · exact h i hi (mem_hyperplane.1 (h1 (faceSet_subset_faceSpan rfl)))
  · rintro ⟨⟨x, rfl⟩, h⟩
    have hx : x ∈ X.1 := h ▸ faceSet_subset_faceSpan rfl
    refine ⟨x, hx, fun i hi h0 => mem_outer.1 hi fun y hy => ?_, hs x hx⟩
    rw [← h, mem_faceSpan] at hy
    exact mem_hyperplane.2 (hy i (sign_eq_zero_iff.2 h0))

variable [FiniteDimensional K V]

omit [IsStrictOrderedRing K] [FiniteDimensional K V] in
theorem finite_faces : (faces f).Finite := Set.toFinite _

/-- A sum over all faces of a function of the flat that is spanned by the face. -/
theorem sum_faces [Fintype (IntersectionPoset f)] [Fintype (faces f)] (g : ℕ → ℤ) :
    ∑ σ : faces f, g (faceDim f σ) = ∑ X : IntersectionPoset f,
      g (finrank K X.1.direction) * ((-1) ^ finrank K X.1.direction * X.charPoly.eval (-1)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := faceFlat) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · congr 1
    rw [IntersectionPoset.charPoly, ← ncard_regionsOn, regionsOn_outer, Nat.cast_inj,
      ← Set.ncard_coe_finset, ← Set.InjOn.ncard_image Subtype.val_injective.injOn]
    congr 1
    ext σ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ.2, congrArg IntersectionPoset.toAffineSubspace (Finset.mem_filter.1 hτ).2⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨σ, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, IntersectionPoset.ext h'⟩, rfl⟩
  · rw [faceDim, ← (Finset.mem_filter.1 hσ).2]
    rfl

/-- **The number of faces of dimension `k`** (T. Zaslavsky, *Facing up to arrangements*, 1975) is
the sum of the numbers of regions of the restrictions of the arrangement to the flats of
dimension `k`. -/
theorem ncard_faces_dim [Fintype (IntersectionPoset f)] (k : ℕ) :
    ({σ ∈ faces f | faceDim f σ = k}.ncard : ℤ) =
      ∑ X : IntersectionPoset f with finrank K X.1.direction = k,
        (-1) ^ k * X.charPoly.eval (-1) := by
  classical
  have : Fintype (faces f) := finite_faces.fintype
  have h := sum_faces (f := f) fun m => if m = k then 1 else 0
  have h1 : {σ ∈ faces f | faceDim f σ = k} =
      Subtype.val '' ({σ : faces f | faceDim f σ = k} : Set (faces f)) := by
    ext σ
    constructor
    · exact fun h => ⟨⟨σ, h.1⟩, h.2, rfl⟩
    · rintro ⟨τ, h, rfl⟩
      exact ⟨τ.2, h⟩
  rw [h1, Set.InjOn.ncard_image Subtype.val_injective.injOn, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs with h2
  · rw [h2, one_mul]
  · rw [zero_mul]

/-- **The number of faces of dimension `k`**, with the Möbius function of the intersection poset:
`∑ (-1) ^ (k - dim Y) μ(X, Y)`, where the sum is over all `X` of dimension `k` and all `Y`. -/
theorem ncard_faces_dim_eq_sum_mu [Fintype (IntersectionPoset f)]
    [DecidableEq (IntersectionPoset f)] [LocallyFiniteOrder (IntersectionPoset f)] (k : ℕ) :
    ({σ ∈ faces f | faceDim f σ = k}.ncard : ℤ) =
      ∑ X : IntersectionPoset f with finrank K X.1.direction = k, ∑ Y : IntersectionPoset f,
        (-1) ^ (k + finrank K Y.1.direction) * IncidenceAlgebra.mu ℤ X Y := by
  rw [ncard_faces_dim]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [IntersectionPoset.charPoly_eq_sum_mu, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, pow_add]
  ring

/-- **The Euler relation for the faces of an affine arrangement**: the sum of `(-1) ^ dim F` over
all faces `F` is `(-1) ^ dim V`. -/
theorem sum_faces_neg_one_pow [Fintype (faces f)] :
    ∑ σ : faces f, (-1 : ℤ) ^ faceDim f σ = (-1) ^ finrank K V := by
  have : Fintype (IntersectionPoset f) := Fintype.ofFinite _
  rw [sum_faces fun m => (-1) ^ m]
  have h := congrArg (eval (-1)) (sum_charPoly_restriction (f := f))
  rw [eval_finsetSum, eval_pow, eval_X] at h
  rw [← h]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← mul_assoc, ← mul_pow]
  simp

end TopComb.AffineArrangement
