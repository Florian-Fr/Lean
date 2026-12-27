module

public import TopComb.Polytopes.GaleDiagrams
import TopComb.Configuration.Flats

/-!
# Gale diagrams of pyramids

The zero vectors of a Gale diagram belong to the points `x i` that are not in the affine hull of the
other points. If `x i` are the vertices of a polytope, then these are the vertices such that the
polytope is a pyramid over the convex hull of the other vertices.

A family `y` with the index set `κ ⊕ σ` is an *iterated pyramid* over the family `y (inl k)` if no
apex `y (inr s)` is in the affine hull of the other points. So a diagram with additional zero
vectors is a diagram of an iterated pyramid. The faces of an iterated pyramid are given by a face of
the base and an arbitrary set of apices.

## Main definitions

* `IsIteratedPyramid y`: the points `y (inr s)` are the apices of an iterated pyramid.

## Main results

* `IsGaleDiagram.eq_zero_iff`: the zero vectors of a Gale diagram.
* `isGaleDiagram_sumElim_zero_iff`: the diagrams with additional zero vectors are the diagrams of
  the iterated pyramids.
* `IsIteratedPyramid.faceLatticeOrderIso`: the face lattice of an iterated pyramid is the product of
  the face lattice of the base and the lattice of the subsets of the set of apices.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 6.4 and 6.5.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.VectorConfiguration

variable {E K V : Type*} [Fintype E] [Field K] [AddCommGroup V] [Module K V] {v : E → V}

/-- **Coloops**: all linear dependences vanish at `e` if and only if the vector `v e` is not in the
span of the other vectors. -/
theorem forall_dependences_eq_zero_iff {e : E} :
    (∀ c ∈ dependences K v, c e = 0) ↔ v e ∉ Submodule.span K (v '' {e}ᶜ) := by
  classical
  constructor
  · intro h
    have h1 : (Pi.single e 1 : E → K) ∈ values K v := by
      rw [← perp_dependences, mem_perp]
      intro c hc
      rw [single_dotProduct, h c hc, mul_zero]
    obtain ⟨f, hf⟩ := mem_values.1 h1
    intro h2
    have h3 : Submodule.span K (v '' {e}ᶜ) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact (hf i).trans (Pi.single_eq_of_ne hi _)
    have h4 : f (v e) = 0 := h3 h2
    rw [hf, Pi.single_eq_same] at h4
    exact one_ne_zero h4
  · intro h c hc
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem h
    have h1 := congrArg f (mem_dependences.1 hc)
    rw [map_sum, map_zero, Finset.sum_eq_single e] at h1
    · rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hf
    · intro i _ hi
      have h2 : f (v i) = 0 := hf' (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [map_smul, h2, smul_zero]
    · exact fun h => absurd (Finset.mem_univ e) h

end TopComb.VectorConfiguration

namespace TopComb.Polytopes

variable {ι κ σ : Type*}

/-! ### Zero vectors -/

section Algebra

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- **The special points of a Gale diagram** (G. M. Ziegler, *Lectures on Polytopes*, p. 171): the
vector `g i` is zero if and only if the point `x i` is not in the affine hull of the other
points. -/
theorem IsGaleDiagram.eq_zero_iff [Fintype ι] {x : ι → E} {g : ι → W} (hg : IsGaleDiagram x g)
    {i : ι} : g i = 0 ↔ x i ∉ affineSpan ℝ (x '' {i}ᶜ) := by
  have h1 := Configuration.homogenize_mem_span_iff (K := ℝ) (0 : E) (x '' {i}ᶜ) (x i)
  simp only [Configuration.homogenize, vsub_eq_sub, sub_zero, image_image] at h1
  rw [← h1, ← image_image, image_image, ← forall_dependences_eq_zero_iff
    (v := fun i => ((1 : ℝ), x i))]
  obtain ⟨c, hc, h⟩ := hg
  rw [← h]
  constructor
  · rintro h0 u hu
    obtain ⟨f, hf⟩ := mem_values.1 hu
    rw [← hf, h0, smul_zero, map_zero]
  · intro h0
    rw [← forall_dual_apply_eq_zero_iff ℝ]
    intro f
    have h2 := h0 _ (apply_mem_values (fun i => c i • g i) f)
    rw [map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (hc i).ne'

/-- A family of points with the index set `κ ⊕ σ` is an iterated pyramid with the apices
`y (inr s)` over the points `y (inl k)` if no apex is in the affine hull of the other points. -/
def IsIteratedPyramid (y : κ ⊕ σ → E) : Prop :=
  ∀ s, y (Sum.inr s) ∉ affineSpan ℝ (y '' {Sum.inr s}ᶜ)

variable [Fintype κ] [Fintype σ] {y : κ ⊕ σ → E} {g : κ → W}

/-- **Gale diagrams of pyramids** (G. M. Ziegler, *Lectures on Polytopes*, p. 171): a diagram `g`
with additional zero vectors is a Gale diagram of the points `y` if and only if `y` is an iterated
pyramid and `g` is a Gale diagram of its base. -/
theorem isGaleDiagram_sumElim_zero_iff :
    IsGaleDiagram y (Sum.elim g (0 : σ → W)) ↔
      IsIteratedPyramid y ∧ IsGaleDiagram (y ∘ Sum.inl) g := by
  have hdep : ∀ d : κ → ℝ, (Sum.elim d (0 : σ → ℝ)) ∈ dependences ℝ (fun i => ((1 : ℝ), y i)) ↔
      d ∈ dependences ℝ fun k => ((1 : ℝ), (y ∘ Sum.inl) k) := fun d => by
    rw [mem_dependences_one_prod, mem_dependences_one_prod]
    simp
  constructor
  · intro h
    refine ⟨fun s => h.eq_zero_iff.1 rfl, ?_⟩
    obtain ⟨c, hc, h⟩ := h
    refine ⟨c ∘ Sum.inl, fun k => hc _, ?_⟩
    ext d
    rw [← hdep, ← h, mem_values, mem_values]
    refine exists_congr fun f => ?_
    rw [Sum.forall]
    simp
  · rintro ⟨hy, c, hc, h⟩
    refine ⟨Sum.elim c 1, ?_, ?_⟩
    · rintro (k | s)
      exacts [hc k, one_pos]
    ext d
    constructor
    · intro hd
      obtain ⟨f, hf⟩ := mem_values.1 hd
      have hd0 : Sum.elim (d ∘ Sum.inl) (0 : σ → ℝ) = d := by
        funext i
        rcases i with k | s
        · rfl
        · rw [← hf]
          simp
      rw [← hd0, hdep, ← h]
      exact mem_values.2 ⟨f, fun k => hf (Sum.inl k)⟩
    · intro hd
      have h0 : ∀ s, d (Sum.inr s) = 0 := fun s => by
        have h1 := Configuration.homogenize_mem_span_iff (K := ℝ) (0 : E) (y '' {Sum.inr s}ᶜ)
          (y (Sum.inr s))
        simp only [Configuration.homogenize, vsub_eq_sub, sub_zero, image_image] at h1
        exact forall_dependences_eq_zero_iff.2 (mt h1.1 (hy s)) d hd
      have hd0 : Sum.elim (d ∘ Sum.inl) (0 : σ → ℝ) = d := by
        funext i
        rcases i with k | s
        exacts [rfl, (h0 s).symm]
      rw [← hd0, hdep, ← h] at hd
      obtain ⟨f, hf⟩ := mem_values.1 hd
      refine mem_values.2 ⟨f, ?_⟩
      rintro (k | s)
      · exact hf k
      · simp [h0 s]

/-- **Face sets of an iterated pyramid**: a set of points is the set of the points on a face if and
only if its part in the base is. -/
theorem IsIteratedPyramid.isFaceSet_iff (hy : IsIteratedPyramid y) {J : Set (κ ⊕ σ)} :
    (pointMatroid y).IsFaceSet J ↔ (pointMatroid (y ∘ Sum.inl)).IsFaceSet (Sum.inl ⁻¹' J) := by
  classical
  have hg := isGaleDiagram_galeTransform (y ∘ Sum.inl)
  rw [hg.isFaceSet_iff_exists_pos,
    (isGaleDiagram_sumElim_zero_iff.2 ⟨hy, hg⟩).isFaceSet_iff_exists_pos]
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨c ∘ Sum.inl, fun k hk => h1 _ hk, fun k hk => h2 _ hk, ?_⟩
    simpa using h3
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨Sum.elim c fun s => if Sum.inr s ∈ J then 0 else 1, ?_, ?_, ?_⟩
    · rintro (k | s) hi
      exacts [h1 k hi, ite_eq_left hi]
    · rintro (k | s) hi
      · exact h2 k hi
      · exact one_pos.trans_eq (ite_eq_right hi).symm
    · simpa using h3

/-- The face sets of an iterated pyramid are the pairs of a face set of the base and a set of
apices. -/
def IsIteratedPyramid.faceSetsOrderIso (hy : IsIteratedPyramid y) :
    {J : Set (κ ⊕ σ) // (pointMatroid y).IsFaceSet J} ≃o
      {J : Set κ // (pointMatroid (y ∘ Sum.inl)).IsFaceSet J} × Set σ where
  toFun J := (⟨Sum.inl ⁻¹' J.1, hy.isFaceSet_iff.1 J.2⟩, Sum.inr ⁻¹' J.1)
  invFun J := ⟨Sum.inl '' J.1.1 ∪ Sum.inr '' J.2, hy.isFaceSet_iff.2 (by
    have : Sum.inl ⁻¹' (Sum.inl '' J.1.1 ∪ Sum.inr '' J.2 : Set (κ ⊕ σ)) = J.1.1 := by
      ext k
      simp
    rw [this]
    exact J.1.2)⟩
  left_inv J := by
    ext i
    rcases i with k | s <;> simp
  right_inv J := by
    ext i <;> simp
  map_rel_iff' {J J'} := by
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with k | s
      exacts [h1 hi, h2 hi]
    · intro h
      exact ⟨fun k hk => h hk, fun s hs => h hs⟩

end Algebra

section Normed

variable [Fintype κ] [Fintype σ] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {y : κ ⊕ σ → E} {y' : κ ⊕ σ → E'}

/-- **The face lattice of an iterated pyramid** is the product of the face lattice of the base and
the lattice of the subsets of the set of apices. -/
def IsIteratedPyramid.faceLatticeOrderIso (hy : IsIteratedPyramid y) :
    FaceLattice (convexHull ℝ (range y)) ≃o
      FaceLattice (convexHull ℝ (range (y ∘ Sum.inl))) × Set σ :=
  (faceSetOrderIso y).trans <| hy.faceSetsOrderIso.trans <|
    (faceSetOrderIso (y ∘ Sum.inl)).symm.prodCongr (OrderIso.refl _)

/-- Iterated pyramids with the same number of apices are combinatorially equivalent if and only if
their bases are. -/
theorem IsIteratedPyramid.labelledEquivalent_iff (hy : IsIteratedPyramid y)
    (hy' : IsIteratedPyramid y') :
    LabelledEquivalent y y' ↔ LabelledEquivalent (y ∘ Sum.inl) (y' ∘ Sum.inl) := by
  rw [Polytopes.labelledEquivalent_iff, Polytopes.labelledEquivalent_iff]
  constructor
  · intro h J
    have h1 := h (Sum.inl '' J)
    rwa [hy.isFaceSet_iff, hy'.isFaceSet_iff, preimage_image_eq _ Sum.inl_injective] at h1
  · intro h J
    rw [hy.isFaceSet_iff, hy'.isFaceSet_iff, h]

end Normed

end TopComb.Polytopes
