module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TopComb.Por.Occurs

@[expose] public section

/-!
# Plus minus versions of affine Tverberg-type theorems

Let `a : V → E` be a finite family of points of a real vector space of dimension `d`, the images of
the vertices of a simplex under an affine map. Let `μ ⊆ V` be a face with fewer than `r` vertices
whose image is disjoint from the image of the complementary face. Any theorem that provides, for
every affine map of the simplex to a `d`-dimensional space, `r` pairwise disjoint faces whose images
have a common point, and any further property `A` of the tuple of faces, has a *plus minus* version
for `a`: there are `r` pairwise disjoint faces with the property `A` and a point `b` that is an
affine combination of the vertices of each of them, with coefficients that are nonpositive on `μ`
and nonnegative outside `μ`. This is the method of P. V. M. Blagojević, G. M. Ziegler, *Plus minus
analogues for affine Tverberg type results*, arXiv:1905.07715, Section 2.

* `IsPlusMinusPartition a μ σ b c`: the conclusion of the plus minus theorems.
* `exists_affineMap_neg_pos`: an affine function that separates the two faces strictly.
* `exists_projective_points`: the projective transformation.
* `exists_isPlusMinusPartition_of_weights`: the transfer for properties of the faces and the
  coefficients.
* `exists_isPlusMinusPartition`: the transfer for properties of the faces.

## Proof

Let `h` be an affine function that is negative on `a(μ)` and positive on the image of the
complementary face. The points `(a v, 1) / h (a v)` of `E × ℝ` lie on the affine hyperplane on which
the linear extension of `h` is `1`, which has dimension `d`. A common point `∑ x v • (a v, 1) / h (a
v)` of the convex hulls of `r` disjoint faces gives equal sums `∑ (x v / h (a v)) • a v` and equal
sums `β = ∑ x v / h (a v)`. One of the `r` faces has no vertex in `μ`, so `β > 0`, and the
coefficients `x v / (β h (a v))` have sum `1` and the required signs.
-/

noncomputable section

open Finset Module

namespace TopComb

variable {V κ E F : Type*} [Fintype V]

/-- The conclusion of the plus minus theorems for the points `a v`, `v ∈ V`, the images of the
vertices of a simplex under an affine map. The sets `σ i` are the vertex sets of pairwise disjoint
proper faces, the point `b` lies in the affine hull of the image of each of these faces, and
`b = ∑ c v • a v` is an affine combination of the vertices of `σ i`, for each `i`, with coefficients
that are nonpositive on `μ` and nonnegative on the complementary face. -/
structure IsPlusMinusPartition [AddCommGroup E] [Module ℝ E] (a : V → E) (μ : Finset V)
    (σ : κ → Finset V) (b : E) (c : V → ℝ) : Prop where
  nonempty : ∀ i, (σ i).Nonempty
  ne_univ : ∀ i, σ i ≠ univ
  disjoint : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)
  mem_affineSpan : ∀ i, b ∈ affineSpan ℝ (convexHull ℝ (a '' (σ i : Set V)))
  sum_smul : ∀ i, ∑ v ∈ σ i, c v • a v = b
  sum_eq_one : ∀ i, ∑ v ∈ σ i, c v = 1
  nonpos : ∀ v ∈ μ, c v ≤ 0
  nonneg : ∀ v ∉ μ, 0 ≤ c v

section Algebra

variable [AddCommGroup E] [Module ℝ E] {a : V → E} {μ : Finset V} {σ : κ → Finset V} {b : E}
  {c : V → ℝ}

/-- The affine combinations and the signs imply the other properties of a plus minus partition. -/
theorem isPlusMinusPartition_of_sums [Nontrivial κ]
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hb : ∀ i, ∑ v ∈ σ i, c v • a v = b)
    (h1 : ∀ i, ∑ v ∈ σ i, c v = 1) (hneg : ∀ v ∈ μ, c v ≤ 0) (hpos : ∀ v ∉ μ, 0 ≤ c v) :
    IsPlusMinusPartition a μ σ b c := by
  classical
  have hne : ∀ i, (σ i).Nonempty := fun i => nonempty_of_sum_ne_zero (by rw [h1 i]; simp)
  refine ⟨hne, fun i hi => ?_, hdisj, fun i => ?_, hb, h1, hneg, hpos⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    have h := hdisj j i hj
    obtain ⟨v, hv⟩ := hne j
    exact disjoint_left.1 h hv (hi ▸ mem_univ v)
  · rw [affineSpan_convexHull, ← hb i,
      ← (σ i).affineCombination_eq_linear_combination a c (h1 i)]
    exact affineCombination_mem_affineSpan_image (h1 i) (fun v hv hv' => absurd hv hv') a

/-- The faces of a plus minus partition can be reduced to the vertices with nonzero coefficient. -/
theorem IsPlusMinusPartition.filter_ne_zero [Nontrivial κ] (h : IsPlusMinusPartition a μ σ b c) :
    IsPlusMinusPartition a μ (fun i => (σ i).filter fun v => c v ≠ 0) b c := by
  classical
  refine isPlusMinusPartition_of_sums
    (fun i j hij => (h.disjoint i j hij).mono (filter_subset _ _) (filter_subset _ _))
    (fun i => ?_) (fun i => ?_) h.nonpos h.nonneg
  · rw [← h.sum_smul i]
    refine sum_filter_of_ne fun v _ hv h0 => hv (by rw [h0, zero_smul])
  · rw [← h.sum_eq_one i, sum_filter_ne_zero]

/-- **The projective transformation.** Let `h` be an affine function on `E` that does not vanish at
the points `a v`. In every vector space `F` of the dimension of `E` there are points `q v` with the
following property. If two families of weights with equal sums give the same combination of the
points `q v`, then the weights divided by `h (a v)` have equal sums and give the same combination of
the points `a v`. The points `q v` are the coordinates of the points `(a v, 1) / h (a v)` in the
hyperplane of `E × ℝ` on which the linear extension of `h` is `1`. -/
theorem exists_projective_points [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E) (h : E →ᵃ[ℝ] ℝ) (a : V → E)
    (ha : ∀ v, h (a v) ≠ 0) :
    ∃ q : V → F, ∀ w w' : V → ℝ, ∑ v, w v = ∑ v, w' v → ∑ v, w v • q v = ∑ v, w' v • q v →
      ∑ v, w v / h (a v) = ∑ v, w' v / h (a v) ∧
        ∑ v, (w v / h (a v)) • a v = ∑ v, (w' v / h (a v)) • a v := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ => 0, fun w w' _ _ => by simp⟩
  let L : E × ℝ →ₗ[ℝ] ℝ := h.linear.coprod (LinearMap.toSpanSingleton ℝ ℝ (h 0))
  have hL : ∀ x : E, L (x, 1) = h x := fun x => by
    have := h.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at this
    simp [L, this]
  let A : V → E × ℝ := fun v => (h (a v))⁻¹ • (a v, 1)
  have hA : ∀ v, L (A v) = 1 := fun v => by
    simp only [A, map_smul, hL, smul_eq_mul]
    exact inv_mul_cancel₀ (ha v)
  have hsurj : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun t =>
    ⟨t • A v₀, by rw [map_smul, hA, smul_eq_mul, mul_one]⟩
  have hker : finrank ℝ (LinearMap.ker L) = finrank ℝ F := by
    have h1 := L.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, finrank_self, finrank_prod, finrank_self] at h1
    omega
  let e : LinearMap.ker L ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ hker
  let B : V → LinearMap.ker L := fun v => ⟨A v - A v₀, by simp [hA]⟩
  refine ⟨fun v => e (B v), fun w w' hs hq => ?_⟩
  have key : ∑ v, w v • A v = ∑ v, w' v • A v := by
    simp only [← map_smul, ← map_sum] at hq
    have h2 := congrArg Subtype.val (e.injective hq)
    simp only [B, Submodule.coe_sum, Submodule.coe_smul, smul_sub, sum_sub_distrib,
      ← sum_smul, hs] at h2
    exact sub_left_injective h2
  have h1 := congrArg Prod.snd key
  have h2 := congrArg Prod.fst key
  simp only [A, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_smul,
    smul_eq_mul, mul_one, ← div_eq_mul_inv] at h1 h2
  exact ⟨h1, h2⟩

/-- **The transfer theorem for properties of the faces and the coefficients** (Section 2 of
arXiv:1905.07715). Let `A` be a property of tuples of vertex sets `σ i` and weights `x i`. Suppose
that for every family `q` of points of `F`, that is, for every affine map of the simplex to `F`,
there are pairwise disjoint faces `σ i` and convex combinations `x i` of their vertices with the
property `A` that give the same point. Let `h` be an affine function on `E` that is negative at the
points of `μ` and positive at the other points, and let `μ` have fewer vertices than the number of
faces. Then there are `σ`, `x` with the property `A` for which `σ` is a plus minus partition of the
points `a v`, with coefficients `c v` such that `h (a v) * c v` is a fixed positive multiple of
the weight `x i v`, for `v ∈ σ i`. -/
theorem exists_isPlusMinusPartition_of_weights [FiniteDimensional ℝ E] [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E) [Fintype κ]
    [Nontrivial κ] (a : V → E) (μ : Finset V) (hμ : #μ < Fintype.card κ) (h : E →ᵃ[ℝ] ℝ)
    (hneg : ∀ v ∈ μ, h (a v) < 0) (hpos : ∀ v ∉ μ, 0 < h (a v))
    (A : (κ → Finset V) → (κ → V → ℝ) → Prop)
    (tv : ∀ q : V → F, ∃ (σ : κ → Finset V) (x : κ → V → ℝ), A σ x ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ (∀ i v, 0 ≤ x i v) ∧
      (∀ i, ∑ v, x i v = 1) ∧ (∀ i, ∀ v ∉ σ i, x i v = 0) ∧
      ∀ i j, ∑ v, x i v • q v = ∑ v, x j v • q v) :
    ∃ (σ : κ → Finset V) (x : κ → V → ℝ) (b : E) (c : V → ℝ), A σ x ∧
      (∀ i v, 0 ≤ x i v) ∧ (∀ i, ∑ v, x i v = 1) ∧ (∀ i, ∀ v ∉ σ i, x i v = 0) ∧
      IsPlusMinusPartition a μ σ b c ∧
      ∃ t > 0, ∀ i, ∀ v ∈ σ i, h (a v) * c v = t * x i v := by
  classical
  have ha : ∀ v, h (a v) ≠ 0 := fun v => by
    by_cases hv : v ∈ μ
    exacts [(hneg v hv).ne, (hpos v hv).ne']
  obtain ⟨q, hq⟩ := exists_projective_points hF h a ha
  obtain ⟨σ, x, hA, hdisj, hx, hx1, hx0, heq⟩ := tv q
  -- one of the faces has no vertex in `μ`
  obtain ⟨l, hl⟩ : ∃ l, Disjoint (σ l) μ := by
    by_contra! hcon
    simp only [not_disjoint_iff] at hcon
    choose g hg hgμ using hcon
    have hinj : Function.Injective g := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hdisj i j hne) (hg i) (hij ▸ hg j)
    exact absurd (card_le_card_of_injOn g (s := univ) (fun i _ => hgμ i) hinj.injOn)
      (by simpa using hμ)
  set β := ∑ v, x l v / h (a v) with hβ
  have hterm : ∀ v, 0 ≤ x l v / h (a v) := fun v => by
    by_cases hv : v ∈ σ l
    · exact div_nonneg (hx l v) (hpos v (disjoint_left.1 hl hv)).le
    · simp [hx0 l v hv]
  have hβ0 : 0 < β := by
    refine (sum_nonneg fun v _ => hterm v).lt_of_ne fun h0 => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => hterm v).1 h0.symm
    have h2 : ∑ v, x l v = 0 := sum_eq_zero fun v hv =>
      (div_eq_zero_iff.1 (h1 v hv)).resolve_right (ha v)
    rw [hx1 l] at h2
    exact one_ne_zero h2
  have hsum := fun i => hq (x i) (x l) (by rw [hx1 i, hx1 l]) (heq i l)
  let c : V → ℝ := fun v => β⁻¹ * ((∑ i, x i v) / h (a v))
  have hc : ∀ i, ∀ v ∈ σ i, c v = β⁻¹ * (x i v / h (a v)) := fun i v hv => by
    simp only [c]
    rw [sum_eq_single i (fun j _ hj => hx0 j v fun hv' => disjoint_left.1 (hdisj j i hj) hv' hv)
      (by simp)]
  have hsub : ∀ i, ∑ v ∈ σ i, x i v / h (a v) = ∑ v, x i v / h (a v) := fun i =>
    sum_subset (subset_univ _) fun v _ hv => by simp [hx0 i v hv]
  have hsub' : ∀ i, ∑ v ∈ σ i, (x i v / h (a v)) • a v = ∑ v, (x i v / h (a v)) • a v := fun i =>
    sum_subset (subset_univ _) fun v _ hv => by simp [hx0 i v hv]
  refine ⟨σ, x, β⁻¹ • ∑ v, (x l v / h (a v)) • a v, c, hA, hx, hx1, hx0,
    isPlusMinusPartition_of_sums hdisj (fun i => ?_) (fun i => ?_) (fun v hv => ?_)
      (fun v hv => ?_), β⁻¹, inv_pos.2 hβ0, fun i v hv => ?_⟩
  · rw [sum_congr rfl fun v hv => by rw [hc i v hv, mul_smul], ← smul_sum, hsub' i, (hsum i).2]
  · rw [sum_congr rfl (hc i), ← mul_sum, hsub i, (hsum i).1]
    exact inv_mul_cancel₀ hβ0.ne'
  · exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hβ0).le
      (div_nonpos_of_nonneg_of_nonpos (sum_nonneg fun i _ => hx i v) (hneg v hv).le)
  · exact mul_nonneg (inv_pos.2 hβ0).le
      (div_nonneg (sum_nonneg fun i _ => hx i v) (hpos v hv).le)
  · rw [hc i v hv]
    have h0 : h (a v) * (x i v / h (a v)) = x i v := mul_div_cancel₀ _ (ha v)
    rw [mul_left_comm, h0]

end Algebra

section Separation

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the images of a face `μ` and of the complementary face are disjoint, some affine function is
negative on the first and positive on the second image. Both faces may be empty. -/
theorem exists_affineMap_neg_pos [DecidableEq V] (a : V → E) (μ : Finset V)
    (hsep : Disjoint (convexHull ℝ (a '' (μ : Set V))) (convexHull ℝ (a '' ((μᶜ : Finset V) :
      Set V)))) :
    ∃ h : E →ᵃ[ℝ] ℝ, (∀ v ∈ μ, h (a v) < 0) ∧ ∀ v ∉ μ, 0 < h (a v) := by
  have hc : ∀ s : Finset V, IsCompact (convexHull ℝ (a '' (s : Set V))) := fun s =>
    (s.finite_toSet.image a).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, w, hu, huw, hw⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (hc μ) (convex_convexHull ℝ _) (hc μᶜ).isClosed hsep
  refine ⟨f.toLinearMap.toAffineMap - AffineMap.const ℝ E u, fun v hv => ?_, fun v hv => ?_⟩
  · have := hu _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
    simpa using this
  · have := hw _ (subset_convexHull ℝ _ ⟨v, mem_coe.2 (mem_compl.2 hv), rfl⟩)
    simpa using huw.trans this

/-- **The transfer theorem** (Section 2 of arXiv:1905.07715). Let `A` be a property of tuples of
vertex sets of a simplex. Suppose that for every family `q` of points of `F`, that is, for every
affine map of the simplex to `F`, there are pairwise disjoint faces with the property `A` whose
images have a common point. Let `a` be a family of points of a space `E` of the same dimension, and
let `μ` be a face with fewer vertices than the number of faces in the tuples, whose image is
disjoint from the image of the complementary face. Then there are pairwise disjoint proper faces
with the property `A` that form a plus minus partition of the points `a v`. -/
theorem exists_isPlusMinusPartition [DecidableEq V] [FiniteDimensional ℝ E] [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E) [Fintype κ]
    [Nontrivial κ] (a : V → E) (μ : Finset V) (hμ : #μ < Fintype.card κ)
    (hsep : Disjoint (convexHull ℝ (a '' (μ : Set V))) (convexHull ℝ (a '' ((μᶜ : Finset V) :
      Set V)))) (A : (κ → Finset V) → Prop)
    (tv : ∀ q : V → F, ∃ σ : κ → Finset V, A σ ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (⋂ i, convexHull ℝ (q '' (σ i : Set V))).Nonempty) :
    ∃ (σ : κ → Finset V) (b : E) (c : V → ℝ), A σ ∧ IsPlusMinusPartition a μ σ b c := by
  obtain ⟨h, hneg, hpos⟩ := exists_affineMap_neg_pos a μ hsep
  obtain ⟨σ, -, b, c, hA, -, -, -, hσ, -⟩ := exists_isPlusMinusPartition_of_weights hF a μ hμ h hneg
    hpos (fun σ _ => A σ) fun q => by
      obtain ⟨σ, hA, hdisj, y, hy⟩ := tv q
      have hw : ∀ i, ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧
          (∀ v ∉ σ i, x v = 0) ∧ ∑ v, x v • q v = y := fun i => by
        obtain ⟨w, h0, hs, h1, hy'⟩ := (mem_convexHull_image_iff _ _ _).1
          (Set.mem_iInter.1 hy i)
        exact ⟨w, h0, h1, fun v hv => hs v hv, hy'⟩
      choose x hx hx1 hx0 hxy using hw
      exact ⟨σ, x, hA, hdisj, hx, hx1, hx0, fun i j => (hxy i).trans (hxy j).symm⟩
  exact ⟨σ, b, c, hA, hσ⟩

end Separation

end TopComb
