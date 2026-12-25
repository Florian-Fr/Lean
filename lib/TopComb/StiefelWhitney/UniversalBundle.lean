module

public import TopComb.StiefelWhitney.TautologicalSplitting
public import TopComb.StiefelWhitney.Dual
public import TopComb.Cohomology.ModTwo.ProductDegrees

/-!
# The Grassmannian of a Euclidean space and its universal bundle

Let `V` be a finite-dimensional real inner product space. The Grassmannian of the subspaces of `V`
of dimension `r` is the space `ProjectionBundle.Grassmannian V r` of the orthogonal projections of
`V` of rank `r`. A vector bundle of rank `r` over a space `X`, given as a family of projections of
`V`, is the pullback of the universal bundle over the Grassmannian along a map
(`ProjectionBundle.HasRank.classify`, `ProjectionBundle.HasRank.pullback_classify`). No hypothesis
on `X` is needed.

The mod-2 cohomology groups of the Grassmannian are finite dimensional
(`ProjectionBundle.Grassmannian.finite_cohomology`). Hence a formula for characteristic classes that
is known over spaces with finite dimensional cohomology groups holds over all spaces. The proof is
by induction on `r`: a line `ℓ` in a subspace `W` of dimension `r + 1` corresponds to a line `ℓ` in
the orthogonal complement of the subspace `W ⊖ ℓ` of dimension `r`, so the projective bundle of the
universal bundle for `r + 1` is the projective bundle of the complement of the universal bundle for
`r`. By the Leray–Hirsch theorem both cohomology groups are finite dimensional, and the pullback
from the Grassmannian to the first bundle is injective.

See J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §§ 5–7.
-/

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.ProjectionBundle

/-! ### Orthogonal sums of subbundles -/

section Join

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sum, inside the trivial bundle, of two orthogonal subbundles. -/
def join (E F : ProjectionBundle X V) (h : ∀ x v, F.pr x (E.pr x v) = 0) :
    ProjectionBundle X V where
  pr := E.pr + F.pr
  idem x v := by
    have h1 : E.pr x (F.pr x v) = 0 := ext_inner_right ℝ fun w => by
      rw [E.symm, F.symm, h, inner_zero_right, inner_zero_left]
    change E.pr x (E.pr x v + F.pr x v) + F.pr x (E.pr x v + F.pr x v) = E.pr x v + F.pr x v
    rw [map_add, map_add, E.idem, F.idem, h, h1, add_zero, zero_add]
  symm x v w := by
    change ⟪E.pr x v + F.pr x v, w⟫ = ⟪v, E.pr x w + F.pr x w⟫
    rw [inner_add_left, inner_add_right, E.symm, F.symm]

variable {E F : ProjectionBundle X V} (h : ∀ x v, F.pr x (E.pr x v) = 0)

theorem join_pr (x : X) (v : V) : (E.join F h).pr x v = E.pr x v + F.pr x v := rfl

theorem fiber_le_join (x : X) : F.fiber x ≤ (E.join F h).fiber x := fun v hv => by
  have h1 : F.pr x v = v := F.mem_fiber.1 hv
  have h2 : E.pr x v = 0 := ext_inner_right ℝ fun w => by
    rw [← h1, E.symm, F.symm, h, inner_zero_right, inner_zero_left]
  rw [mem_fiber, join_pr, h1, h2, zero_add]

theorem diff_join : (E.join F h).diff F (fiber_le_join h) = E := by
  obtain ⟨p, _, _⟩ := E
  obtain ⟨q, _, _⟩ := F
  have h1 : p + q - q = p := add_sub_cancel_right p q
  simp only [diff, join, h1]

theorem HasRank.join [FiniteDimensional ℝ V] {r s : ℕ} (hE : E.HasRank r) (hF : F.HasRank s) :
    (E.join F h).HasRank (r + s) := fun x => by
  rw [← finrank_fiber_diff_add (fiber_le_join h) x, diff_join, hE x, hF x]

end Join

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ}

/-! ### The Grassmannian -/

variable (V r) in
/-- **The Grassmannian** of the `r`-dimensional subspaces of `V`, as the space of the orthogonal
projections of `V` of rank `r`. -/
def Grassmannian : Type :=
  {p : V →L[ℝ] V // (∀ v, p (p v) = p v) ∧ (∀ v w, ⟪p v, w⟫ = ⟪v, p w⟫) ∧
    finrank ℝ p.range = r}

instance : TopologicalSpace (Grassmannian V r) :=
  inferInstanceAs (TopologicalSpace {_p : V →L[ℝ] V // _})

variable (V r) in
/-- **The universal bundle** over the Grassmannian. The fibre over a projection is its range. -/
def universal : ProjectionBundle (Grassmannian V r) V where
  pr := ⟨Subtype.val, continuous_subtype_val⟩
  idem p := p.2.1
  symm p := p.2.2.1

theorem hasRank_universal : (universal V r).HasRank r := fun p => p.2.2.2

variable {E : ProjectionBundle X V}

/-- The classifying map of a bundle in the trivial bundle with fibre `V`. -/
def HasRank.classify (hr : E.HasRank r) : C(X, Grassmannian V r) :=
  ⟨fun x => ⟨E.pr x, E.idem x, E.symm x, hr x⟩, E.pr.continuous.subtype_mk _⟩

/-- **A bundle is the pullback of the universal bundle** along its classifying map. -/
theorem HasRank.pullback_classify (hr : E.HasRank r) :
    (universal V r).pullback hr.classify = E := rfl

/-- The map from a bundle to the universal bundle. -/
def HasRank.toUniversal (hr : E.HasRank r) : FiberMap hr.classify E (universal V r) :=
  .ofPullback (universal V r) hr.classify

namespace Grassmannian

theorem ext {p q : Grassmannian V r} (h : ∀ v, p.1 v = q.1 v) : p = q :=
  Subtype.ext (ContinuousLinearMap.ext h)

/-! ### Lines in a subspace and lines in the complement -/

/-- The line bundle over the unit sphere bundle of `E` spanned by the vectors. -/
abbrev sphLine (E : ProjectionBundle X V) : ProjectionBundle E.Sph V :=
  unitLine ⟨Sph.vec, Sph.continuous_vec⟩ Sph.norm_vec

theorem sphLine_pr (E : ProjectionBundle X V) (z : E.Sph) (v : V) :
    (sphLine E).pr z v = ⟪z.vec, v⟫ • z.vec := rfl

theorem sphLine_pr_neg (E : ProjectionBundle X V) (z : E.Sph) (v : V) :
    (sphLine E).pr ((-1 : ℤˣ) • z) v = (sphLine E).pr z v := by
  rw [sphLine_pr, sphLine_pr, Sph.vec_neg_one_smul, inner_neg_left, neg_smul, smul_neg, neg_neg]

theorem sphLine_pr_vec (E : ProjectionBundle X V) (z : E.Sph) :
    (sphLine E).pr z z.vec = z.vec := by
  rw [sphLine_pr, real_inner_self_eq_norm_sq, z.norm_vec, one_pow, one_smul]

theorem sphLine_le (E : ProjectionBundle X V) (z : E.Sph) :
    (sphLine E).fiber z ≤ (E.pullback E.sphToBase).fiber z := by
  rw [fiber_unitLine, Submodule.span_singleton_le_iff_mem]
  exact z.vec_mem

theorem sphLine_compl_pr (E : ProjectionBundle X V) (z : E.compl.Sph) (v : V) :
    (sphLine E.compl).pr z ((E.pullback E.compl.sphToBase).pr z v) = 0 := by
  have h : E.pr z.pt z.vec = 0 := E.mem_fiber_compl.1 z.vec_mem
  rw [sphLine_pr, pullback_pr, sphToBase_apply, ← E.symm, h, inner_zero_left, zero_smul]

variable [FiniteDimensional ℝ V]

/-- The subspace `W ⊕ ℝ v` for a unit vector `v` in the orthogonal complement of `W`. -/
def addLine : C((universal V r).compl.Sph, Grassmannian V (r + 1)) :=
  ((hasRank_universal.pullback _).join (sphLine_compl_pr (universal V r))
    (hasRank_unitLine _ _)).classify

theorem addLine_apply (z : (universal V r).compl.Sph) (v : V) :
    (addLine z).1 v = z.pt.1 v + ⟪z.vec, v⟫ • z.vec := rfl

/-- The orthogonal complement in `W` of the line `ℝ v`, for a unit vector `v` of `W`. -/
def subLine : C((universal V (r + 1)).Sph, Grassmannian V r) :=
  ((hasRank_universal.pullback _).diff (hasRank_unitLine _ _)
    (sphLine_le (universal V (r + 1)))).classify

theorem subLine_apply (z : (universal V (r + 1)).Sph) (v : V) :
    (subLine z).1 v = z.pt.1 v - ⟪z.vec, v⟫ • z.vec := rfl

/-- The map `(W, v) ↦ (W ⊕ ℝ v, v)` for unit vectors `v` orthogonal to `W`. -/
def addLineSph : C((universal V r).compl.Sph, (universal V (r + 1)).Sph) where
  toFun z := .of (addLine z) z.vec (by
    have h : z.pt.1 z.vec = 0 := (universal V r).mem_fiber_compl.1 z.vec_mem
    refine (mem_fiber _).2 ((addLine_apply z _).trans ?_)
    rw [h, zero_add, real_inner_self_eq_norm_sq, z.norm_vec, one_pow, one_smul]) z.norm_vec
  continuous_toFun := Sph.continuous_iff.2 ⟨addLine.continuous, Sph.continuous_vec⟩

/-- The map `(W, v) ↦ (W ⊖ ℝ v, v)` for unit vectors `v` in `W`. -/
def subLineSph : C((universal V (r + 1)).Sph, (universal V r).compl.Sph) where
  toFun z := .of (subLine z) z.vec (by
    have h : z.pt.1 z.vec = z.vec := (mem_fiber _).1 z.vec_mem
    refine (mem_fiber_compl _).2 ((subLine_apply z _).trans ?_)
    rw [h, real_inner_self_eq_norm_sq, z.norm_vec, one_pow, one_smul, sub_self]) z.norm_vec
  continuous_toFun := Sph.continuous_iff.2 ⟨subLine.continuous, Sph.continuous_vec⟩

theorem addLineSph_subLineSph (z : (universal V (r + 1)).Sph) : addLineSph (subLineSph z) = z :=
  Sph.ext (ext fun v => sub_add_cancel (z.pt.1 v) (⟪z.vec, v⟫ • z.vec)) rfl

theorem addLineSph_neg (z : (universal V r).compl.Sph) :
    addLineSph ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • addLineSph z :=
  Sph.ext (ext fun v => congrArg (z.pt.1 v + ·) (sphLine_pr_neg _ z v)) rfl

theorem subLineSph_neg (z : (universal V (r + 1)).Sph) :
    subLineSph ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • subLineSph z :=
  Sph.ext (ext fun v => congrArg (z.pt.1 v - ·) (sphLine_pr_neg _ z v)) rfl

/-- The map `(W, ℓ) ↦ (W ⊕ ℓ, ℓ)` for lines `ℓ` orthogonal to `W`. -/
def addLineProj : C((universal V r).compl.Projective, (universal V (r + 1)).Projective) :=
  coverMap (isCover _) (isCover _) addLineSph addLineSph_neg

/-- The map `(W, ℓ) ↦ (W ⊖ ℓ, ℓ)` for lines `ℓ` in `W`. -/
def subLineProj : C((universal V (r + 1)).Projective, (universal V r).compl.Projective) :=
  coverMap (isCover _) (isCover _) subLineSph subLineSph_neg

theorem addLineProj_comp_subLineProj :
    (addLineProj (V := V) (r := r)).comp subLineProj = .id _ := by
  ext y
  obtain ⟨z, rfl⟩ := line_surjective _ y
  rw [ContinuousMap.comp_apply, subLineProj, coverMap_apply, addLineProj, coverMap_apply,
    addLineSph_subLineSph]
  rfl

/-! ### Cohomology -/

/-- **The groups `Hⁱ(Gr_r(V); 𝔽₂)` are finite dimensional.** -/
theorem finite_cohomology (r i : ℕ) : Module.Finite F (H (Grassmannian V r) i) := by
  induction r generalizing i with
  | zero =>
    have h : ∀ p : Grassmannian V 0, ∀ v, p.1 v = 0 := fun p v => by
      have h1 : p.1.range = ⊥ := Submodule.finrank_eq_zero.1 p.2.2.2
      exact (Submodule.mem_bot ℝ).1 (h1 ▸ ⟨v, rfl⟩)
    let e : C(Grassmannian V 0, Sphere 0) := .const _ ⟨EuclideanSpace.single 0 1, by simp⟩
    let e' : C(Sphere 0, Grassmannian V 0) := .const _ ((hasRank_zero (X := Unit)).classify ())
    have := finite_sphere 0 i
    refine Module.Finite.of_injective (pull e' R i).hom
      (Function.LeftInverse.injective (g := pull e R i) fun a => ?_)
    have h1 : e'.comp e = .id _ := ContinuousMap.ext fun p => ext fun v => by
      rw [h, h]
    change pull e R i (pull e' R i a) = a
    rw [← pull_comp, h1, pull_id]
  | succ r ih =>
    have h1 : ∀ i, Module.Finite F (H (universal V r).compl.Projective i) :=
      hasRank_universal.compl.finite_cohomology_projective ih
    have h2 : Function.Injective (pull (addLineProj (V := V) (r := r)) R i) :=
      Function.LeftInverse.injective (g := pull subLineProj R i) fun a => by
        rw [← pull_comp, addLineProj_comp_subLineProj, pull_id]
    have := h1 i
    exact Module.Finite.of_injective ((pull addLineProj R i).hom ∘ₗ
      (pull (universal V (r + 1)).toBase R i).hom)
      (h2.comp (hasRank_universal.pull_toBase_injective i))

end Grassmannian

end TopComb.ProjectionBundle
