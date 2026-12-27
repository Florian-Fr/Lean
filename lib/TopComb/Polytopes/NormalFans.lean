module

public import TopComb.Convex.PolyhedralFans
public import TopComb.Polytopes.FaceLattice
public import TopComb.Polytopes.ProductFaces

/-!
# Normal fans of polytopes

For a polytope `P` and a nonempty face `F` of `P`, the *normal cone* `normalCone P F` consists of
the linear functionals `c` that are largest on `P` at all points of `F`. The normal cones of the
nonempty faces form the *normal fan* of `P`, a fan in the dual space.

* `TopComb.Polytopes.normalFan`, `TopComb.Polytopes.isComplete_normalFan`: **the normal cones form a
  complete fan** if `P` is nonempty.
* `TopComb.Polytopes.isInnerPoint_normalCone_iff`: a functional `c` lies in the relative interior of
  the normal cone of `F` if and only if `F` is the set of all points of `P` where `c` is largest.
* `TopComb.Polytopes.normalFanOrderIso`: the cones of the normal fan correspond to the nonempty
  faces with the opposite order.
* `TopComb.Polytopes.isPointed_normalFan_iff`: the normal fan of a nonempty polytope is pointed if
  and only if the polytope has the dimension of the space.
* `TopComb.Polytopes.normalFan_prod`, `TopComb.Polytopes.normalFan_image`,
  `TopComb.Polytopes.normalFan_add`, `TopComb.Polytopes.normalFan_sum`: **the normal fan of a
  product is the direct sum, the normal fan of an affine image is the preimage under the dual map,
  and the normal fan of a Minkowski sum is the common refinement** of the normal fans.

The set of the points of `P` where `c` is largest is written `c.toExposed P`. The empty polytope is
included; its normal fan has no cones.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Sections 7.1 and 7.2.
-/

@[expose] public section

open Set Module Convex
open scoped Pointwise

namespace TopComb.Polytopes

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E}
  {c : StrongDual ℝ E}

/-- The **normal cone** of a subset `F` of `P`: the functionals that are largest on `P` at all
points of `F` (G. M. Ziegler, *Lectures on Polytopes*, Example 7.3). -/
def normalCone (P F : Set E) : PointedCone ℝ (StrongDual ℝ E) where
  carrier := {c | ∀ x ∈ F, ∀ y ∈ P, c y ≤ c x}
  zero_mem' := fun _ _ _ _ => le_rfl
  add_mem' := fun ha hb x hx y hy => add_le_add (ha x hx y hy) (hb x hx y hy)
  smul_mem' := fun r _ hc x hx y hy => mul_le_mul_of_nonneg_left (hc x hx y hy) r.2

theorem mem_normalCone : c ∈ normalCone P F ↔ ∀ x ∈ F, ∀ y ∈ P, c y ≤ c x := Iff.rfl

theorem mem_toExposed {x : E} :
    x ∈ c.toExposed P ↔ x ∈ P ∧ ∀ y ∈ P, c y ≤ c x := Iff.rfl

theorem isFace_toExposed (P : Set E) (c : StrongDual ℝ E) : IsFace P (c.toExposed P) :=
  ContinuousLinearMap.toExposed.isExposed

theorem mem_normalCone_iff_subset (hF : F ⊆ P) : c ∈ normalCone P F ↔ F ⊆ c.toExposed P :=
  ⟨fun h x hx => ⟨hF hx, h x hx⟩, fun h _ hx => (h hx).2⟩

theorem self_mem_normalCone (P : Set E) (c : StrongDual ℝ E) :
    c ∈ normalCone P (c.toExposed P) := fun _ hx => hx.2

theorem normalCone_antitone (h : F ⊆ G) : normalCone P G ≤ normalCone P F :=
  fun _ hc x hx => hc x (h hx)

theorem exists_toExposed_eq (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ c : StrongDual ℝ E, c.toExposed P = F :=
  let ⟨c, hc⟩ := hF hne
  ⟨c, hc.symm⟩

theorem toExposed_nonempty (hP : IsPolytope P) (hne : P.Nonempty) (c : StrongDual ℝ E) :
    (c.toExposed P).Nonempty :=
  let ⟨x, hx, h⟩ := hP.isCompact.exists_isMaxOn hne c.continuous.continuousOn
  ⟨x, hx, fun _ hy => h hy⟩

/-- **The order on normal cones** is opposite to the order on the faces. -/
theorem normalCone_le_normalCone_iff (hF : F ⊆ P) (hG : IsFace P G) (hne : G.Nonempty) :
    normalCone P G ≤ normalCone P F ↔ F ⊆ G := by
  refine ⟨fun h => ?_, normalCone_antitone⟩
  obtain ⟨c, rfl⟩ := exists_toExposed_eq hG hne
  exact (mem_normalCone_iff_subset hF).1 (h (self_mem_normalCone P c))

/-- Two normal cones meet in a common face. -/
theorem normalCone_inf_isFaceOf (hF : F.Nonempty) (hFP : F ⊆ P) (hG : G ⊆ P) :
    (normalCone P F ⊓ normalCone P G).IsFaceOf (normalCone P F) := by
  refine .of_mem_of_add_mem_left inf_le_left fun {a b} ha hb hab => ⟨ha, fun x hx y hy => ?_⟩
  obtain ⟨z, hz⟩ := hF
  have h1 : a z + b z ≤ a x + b x := hab.2 x hx z (hFP hz)
  linarith [ha z hz y hy, hb z hz x (hG hx)]

theorem mem_normalCone_convexHull {S T : Set E} :
    c ∈ normalCone (convexHull ℝ S) (convexHull ℝ T) ↔ ∀ x ∈ T, ∀ y ∈ S, c y ≤ c x := by
  refine ⟨fun h x hx y hy => h x (subset_convexHull ℝ T hx) y (subset_convexHull ℝ S hy),
    fun h x hx y hy => ?_⟩
  have h1 : ∀ x ∈ T, ∀ y ∈ convexHull ℝ S, c y ≤ c x := fun x hx =>
    convexHull_min (t := {y | c y ≤ c x}) (h x hx) (convex_halfSpace_le c.toLinearMap.isLinear _)
  exact convexHull_min (t := {x | c y ≤ c x}) (fun x hx => h1 x hx y hy)
    (convex_halfSpace_ge c.toLinearMap.isLinear _) hx

variable [FiniteDimensional ℝ E]

/-- Normal cones of polytopes are finitely generated. -/
theorem fg_normalCone (hP : IsPolytope P) (hF : IsPolytope F) : (normalCone P F).FG := by
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, rfl⟩ := hF
  refine fg_of_forall_nonneg (ι := T × S) (fun p => (topDualPairing ℝ E).flip (p.1 - p.2))
    fun c => ?_
  rw [mem_normalCone_convexHull]
  simp [topDualPairing_apply]

omit [FiniteDimensional ℝ E] in
/-- A functional `c` is an inner point of the normal cone of the face where `c` is largest. -/
theorem isInnerPoint_normalCone_toExposed (hP : IsPolytope P) (c : StrongDual ℝ E) :
    IsInnerPoint (normalCone P (c.toExposed P)) c := by
  refine ⟨self_mem_normalCone P c, fun d hd => ?_⟩
  rcases (c.toExposed P).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · exact ⟨1, one_pos, by simp [h, mem_normalCone]⟩
  obtain ⟨S, rfl⟩ := hP
  have hS : ∀ y ∈ S, y ∈ convexHull ℝ (S : Set E) := fun y hy => subset_convexHull ℝ _ hy
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_mul_le S (g := fun y => d z - d y)
    (h := fun y => c z - c y) fun y hy => by
      rcases (hz.2 y (hS y hy)).eq_or_lt with h1 | h1
      · refine .inr ⟨by linarith, ?_⟩
        have h2 : y ∈ c.toExposed (convexHull ℝ (S : Set E)) :=
          ⟨hS y hy, fun x hx => (hz.2 x hx).trans h1.ge⟩
        linarith [hd y h2 z hz.1]
      · exact .inl (sub_pos.2 h1)
  refine ⟨ε, hε, fun x hx => convexHull_min (fun y hy => ?_)
    (convex_halfSpace_le (c - ε • d).toLinearMap.isLinear _)⟩
  have h1 : c x = c z := le_antisymm (hz.2 x hx.1) (hx.2 z hz.1)
  have h2 : d x = d z := le_antisymm (hd z hz x hx.1) (hd x hx z hz.1)
  change c y - ε * d y ≤ c x - ε * d x
  rw [h1, h2]
  linarith [h y hy]

omit [FiniteDimensional ℝ E] in
/-- **The linear programming problem of a polytope**: the functional `c` lies in the relative
interior of the normal cone of the face `F` if and only if `F` is the set of the points of `P` where
`c` is largest (G. M. Ziegler, *Lectures on Polytopes*, p. 193). -/
theorem isInnerPoint_normalCone_iff (hP : IsPolytope P) (hF : IsFace P F) (hne : F.Nonempty) :
    IsInnerPoint (normalCone P F) c ↔ c.toExposed P = F := by
  refine ⟨fun h => ?_, fun h => h ▸ isInnerPoint_normalCone_toExposed hP c⟩
  have h1 : F ⊆ c.toExposed P := (mem_normalCone_iff_subset hF.subset).1 h.1
  refine Subset.antisymm ?_ h1
  exact (normalCone_le_normalCone_iff (isFace_toExposed P c).subset hF hne).1
    (h.le_of_inf_isFaceOf (normalCone_inf_isFaceOf hne hF.subset (isFace_toExposed P c).subset)
      (self_mem_normalCone P c))

/-- **The normal fan** of a polytope `P`: the set of the normal cones of the nonempty faces of `P`,
a fan in the dual space (G. M. Ziegler, *Lectures on Polytopes*, Example 7.3). -/
def normalFan (hP : IsPolytope P) : PolyhedralFan (StrongDual ℝ E) :=
  .ofInnerPoints {N | ∃ F, IsFace P F ∧ F.Nonempty ∧ normalCone P F = N}
    ((hP.finite_faces.image (normalCone P)).subset (by
      rintro _ ⟨F, hF, -, rfl⟩
      exact ⟨F, hF, rfl⟩))
    (by rintro _ ⟨F, hF, -, rfl⟩; exact fg_normalCone hP (hP.of_isFace hF))
    (by
      rintro _ ⟨F, hF, hne, rfl⟩ _ ⟨G, hG, -, rfl⟩
      exact normalCone_inf_isFaceOf hne hF.subset hG.subset)
    (by
      rintro _ ⟨F, hF, hne, rfl⟩ c hc
      exact ⟨_, ⟨c.toExposed P, isFace_toExposed P c,
        hne.mono ((mem_normalCone_iff_subset hF.subset).1 hc), rfl⟩,
        isInnerPoint_normalCone_toExposed hP c⟩)

theorem mem_cones_normalFan {hP : IsPolytope P} {N : PointedCone ℝ (StrongDual ℝ E)} :
    N ∈ (normalFan hP).cones ↔ ∃ F, IsFace P F ∧ F.Nonempty ∧ normalCone P F = N := Iff.rfl

theorem normalCone_toExposed_mem_cones (hP : IsPolytope P) (hne : P.Nonempty)
    (c : StrongDual ℝ E) : normalCone P (c.toExposed P) ∈ (normalFan hP).cones :=
  ⟨_, isFace_toExposed P c, toExposed_nonempty hP hne c, rfl⟩

/-- **The normal fan of a nonempty polytope is complete.** -/
theorem isComplete_normalFan (hP : IsPolytope P) (hne : P.Nonempty) :
    (normalFan hP).IsComplete :=
  PolyhedralFan.isComplete_iff.2 fun c =>
    ⟨_, normalCone_toExposed_mem_cones hP hne c, self_mem_normalCone P c⟩

theorem nonempty_of_mem_support_normalFan {hP : IsPolytope P} (h : c ∈ (normalFan hP).support) :
    P.Nonempty := by
  obtain ⟨_, ⟨F, hF, hne, -⟩, -⟩ := PolyhedralFan.mem_support.1 h
  exact hne.mono hF.subset

/-- **Recognition of normal fans.** The normal fan of `P` is the fan `Φ` if `Φ` contains the normal
cones of the faces where a functional is largest, and `Φ` is empty for empty `P`. -/
theorem normalFan_eq {hP : IsPolytope P} {Φ : PolyhedralFan (StrongDual ℝ E)}
    (h : ∀ c : StrongDual ℝ E, P.Nonempty → normalCone P (c.toExposed P) ∈ Φ.cones)
    (h' : Φ.support.Nonempty → P.Nonempty) : normalFan hP = Φ := by
  refine PolyhedralFan.ext_of_isInnerPoint fun c hc => ?_
  have hne : P.Nonempty := hc.elim nonempty_of_mem_support_normalFan fun h1 => h' ⟨c, h1⟩
  exact ⟨_, normalCone_toExposed_mem_cones hP hne c, h c hne,
    isInnerPoint_normalCone_toExposed hP c⟩

/-- The normal fan depends only on the polytope. -/
theorem normalFan_congr {P Q : Set E} (h : P = Q) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    normalFan hP = normalFan hQ := by
  subst h
  rfl

/-- **The cones of the normal fan correspond to the nonempty faces**, with the opposite order. -/
noncomputable def normalFanOrderIso (hP : IsPolytope P) :
    {F : FaceLattice P // F ≠ ⊥} ≃o ((normalFan hP).cones)ᵒᵈ :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (β := ((normalFan hP).cones)ᵒᵈ)
      (fun F => OrderDual.toDual
        ⟨normalCone P F.1.1, F.1.1, F.1.2, FaceLattice.ne_bot_iff.1 F.2, rfl⟩)
      fun F G => normalCone_le_normalCone_iff F.1.2.subset G.1.2 (FaceLattice.ne_bot_iff.1 G.2))
    (by
      rintro ⟨_, F, hF, hne, rfl⟩
      exact ⟨⟨⟨F, hF⟩, FaceLattice.ne_bot_iff.2 hne⟩, rfl⟩)

@[simp] theorem coe_normalFanOrderIso (hP : IsPolytope P) (F : {F : FaceLattice P // F ≠ ⊥}) :
    ((OrderDual.ofDual (normalFanOrderIso hP F)).1 : PointedCone ℝ (StrongDual ℝ E)) =
      normalCone P F.1.1 := rfl

omit [FiniteDimensional ℝ E] in
/-- The normal cone of `P` itself consists of the functionals that are constant on `P`. -/
theorem mem_normalCone_self : c ∈ normalCone P P ↔ ∀ x ∈ P, ∀ y ∈ P, c x = c y :=
  ⟨fun h x hx y hy => le_antisymm (h y hy x hx) (h x hx y hy), fun h x hx y hy => (h y hy x hx).le⟩

/-- The normal cone of `P` is the lineality space of every cone of the normal fan. -/
theorem ofSubmodule_lineal_eq (hP : IsPolytope P) {N : PointedCone ℝ (StrongDual ℝ E)}
    (hN : N ∈ (normalFan hP).cones) : PointedCone.ofSubmodule N.lineal = normalCone P P := by
  obtain ⟨F, hF, hne, rfl⟩ := hN
  have hP' : normalCone P P ∈ (normalFan hP).cones :=
    ⟨P, isFace_self P, hne.mono hF.subset, rfl⟩
  rw [PolyhedralFan.lineal_eq (mem_cones_normalFan.2 ⟨F, hF, hne, rfl⟩) hP']
  ext c
  rw [PointedCone.mem_ofSubmodule_iff, PointedCone.mem_lineal, and_iff_left_iff_imp,
    mem_normalCone_self, mem_normalCone_self]
  exact fun h x hx y hy => congrArg Neg.neg (h x hx y hy)

/-- **The normal fan of a nonempty polytope is pointed if and only if the polytope has the dimension
of the space.** -/
theorem isPointed_normalFan_iff (hP : IsPolytope P) (hne : P.Nonempty) :
    (normalFan hP).IsPointed ↔ vectorSpan ℝ P = ⊤ := by
  have hP' : normalCone P P ∈ (normalFan hP).cones := ⟨P, isFace_self P, hne, rfl⟩
  have h1 : (normalFan hP).IsPointed ↔ ∀ c : StrongDual ℝ E, c ∈ normalCone P P → c = 0 := by
    constructor
    · intro h c hc
      exact (Submodule.mem_bot _).1 (PolyhedralFan.le_of_isInnerPoint hP' h
        (x := (0 : StrongDual ℝ E)) ⟨zero_mem _, fun y hy => ⟨1, one_pos, by
          rw [mem_normalCone_self] at hy ⊢
          intro x hx z hz
          simp [hy x hx z hz]⟩⟩ (zero_mem _) hc)
    · intro h
      have h2 : normalCone P P = ⊥ := (Submodule.eq_bot_iff _).2 h
      rwa [h2] at hP'
  rw [h1]
  constructor
  · intro h
    by_contra hne'
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne')
    refine hf0 (LinearMap.ext fun x => ?_)
    have h2 := h (LinearMap.toContinuousLinearMap f) (mem_normalCone_self.2 fun x hx y hy => by
      have h3 := hf (vsub_mem_vectorSpan ℝ hx hy)
      rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h3)
    exact congrArg (fun g : StrongDual ℝ E => g x) h2
  · intro h c hc
    rw [mem_normalCone_self] at hc
    have h2 : vectorSpan ℝ P ≤ LinearMap.ker c.toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simpa [sub_eq_zero] using hc x hx y hy)
    rw [h, top_le_iff, LinearMap.ker_eq_top] at h2
    exact ContinuousLinearMap.coe_injective h2

end Cone

/-! ### Products, projections and Minkowski sums -/

section Operations

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {P : Set E} {Q : Set E'}

/-- The dual map `c ↦ c ∘ f` of a linear map `f` of finite-dimensional spaces, on the continuous
dual spaces. -/
noncomputable def dualPullback [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E') :
    StrongDual ℝ E' →ₗ[ℝ] StrongDual ℝ E :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.dualMap f ∘ₗ
    ContinuousLinearMap.coeLM ℝ

@[simp] theorem dualPullback_apply [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E')
    (c : StrongDual ℝ E') (x : E) : dualPullback f c x = c (f x) := rfl

/-- The dual map of a surjective map is injective. -/
theorem injective_dualPullback [FiniteDimensional ℝ E] {f : E →ₗ[ℝ] E'}
    (hf : Function.Surjective f) : Function.Injective (dualPullback f) := by
  intro c d h
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun g : StrongDual ℝ E => g x) h

theorem apply_affineMap_le_iff [FiniteDimensional ℝ E] (π : E →ᵃ[ℝ] E') (c : StrongDual ℝ E')
    (x y : E) :
    c (π y) ≤ c (π x) ↔ dualPullback π.linear c y ≤ dualPullback π.linear c x := by
  have h : c (π x) - c (π y) = c (π.linear x) - c (π.linear y) := by
    rw [← map_sub c, ← map_sub c, ← map_sub π.linear, ← vsub_eq_sub (π x), ← π.linear_apply_vsub,
      vsub_eq_sub]
  rw [dualPullback_apply, dualPullback_apply, ← sub_nonneg, h, sub_nonneg]

theorem toExposed_image [FiniteDimensional ℝ E] (π : E →ᵃ[ℝ] E') (P : Set E)
    (c : StrongDual ℝ E') :
    c.toExposed (π '' P) = π '' (dualPullback π.linear c).toExposed P := by
  have h := apply_affineMap_le_iff π c
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    exact ⟨x, ⟨hx, fun y hy => (h x y).1 (hmax _ ⟨y, hy, rfl⟩)⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (h x y).2 (hx.2 y hy)

theorem normalCone_image [FiniteDimensional ℝ E] (π : E →ᵃ[ℝ] E') (P F : Set E) :
    normalCone (π '' P) (π '' F) = (normalCone P F).comap (dualPullback π.linear) := by
  ext c
  simp only [mem_normalCone, forall_mem_image, PointedCone.mem_comap, apply_affineMap_le_iff π c]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The normal fan of a projection** is the preimage of the normal fan under the dual map
(G. M. Ziegler, *Lectures on Polytopes*, Lemma 7.11). -/
theorem normalFan_image (hP : IsPolytope P) (π : E →ᵃ[ℝ] E') (hπ : IsPolytope (π '' P)) :
    normalFan hπ = .comap (dualPullback π.linear) (normalFan hP) := by
  refine normalFan_eq (fun c hne => ?_) fun ⟨c, hc⟩ => ?_
  · rw [toExposed_image, normalCone_image]
    exact ⟨_, normalCone_toExposed_mem_cones hP hne.of_image _, rfl⟩
  · rw [PolyhedralFan.support_comap] at hc
    exact (nonempty_of_mem_support_normalFan hc).image π

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem toExposed_prod (hP : P.Nonempty) (hQ : Q.Nonempty) (c : StrongDual ℝ E)
    (d : StrongDual ℝ E') :
    (c.coprod d).toExposed (P ×ˢ Q) = c.toExposed P ×ˢ d.toExposed Q := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  ext ⟨x, y⟩
  simp only [mem_toExposed, mem_prod, Prod.forall, ContinuousLinearMap.coprod_apply]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨⟨hx, fun x' hx' => by linarith [h x' y ⟨hx', hy⟩]⟩, hy,
      fun y' hy' => by linarith [h x y' ⟨hx, hy'⟩]⟩
  · rintro ⟨⟨hx, h⟩, hy, h'⟩
    exact ⟨⟨hx, hy⟩, fun x' y' hxy => add_le_add (h x' hxy.1) (h' y' hxy.2)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The normal cone of a product of faces is the product of the normal cones. -/
theorem coprod_mem_normalCone_iff {F : Set E} {G : Set E'} (hF : F.Nonempty) (hFP : F ⊆ P)
    (hG : G.Nonempty) (hGQ : G ⊆ Q) {c : StrongDual ℝ E} {d : StrongDual ℝ E'} :
    c.coprod d ∈ normalCone (P ×ˢ Q) (F ×ˢ G) ↔ c ∈ normalCone P F ∧ d ∈ normalCone Q G := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  simp only [mem_normalCone, mem_prod, Prod.forall, ContinuousLinearMap.coprod_apply]
  constructor
  · intro h
    exact ⟨fun x hx y hy => by linarith [h x b ⟨hx, hb⟩ y b ⟨hy, hGQ hb⟩],
      fun x hx y hy => by linarith [h a x ⟨ha, hx⟩ a y ⟨hFP ha, hy⟩]⟩
  · rintro ⟨h, h'⟩ x y hxy x' y' hxy'
    exact add_le_add (h x hxy.1 x' hxy'.1) (h' y hxy.2 y' hxy'.2)

/-- **The normal fan of a product is the direct sum of the normal fans** (G. M. Ziegler, *Lectures
on Polytopes*, Lemma 7.7). The pair `(c, d)` is identified with the functional
`(x, y) ↦ c x + d y`. -/
theorem normalFan_prod (hP : IsPolytope P) (hQ : IsPolytope Q) (hPQ : IsPolytope (P ×ˢ Q)) :
    .comap (ContinuousLinearMap.coprodEquiv (R := ℝ) (S := ℝ) (M := ℝ)).toLinearMap
      (normalFan hPQ) = (normalFan hP).prod (normalFan hQ) := by
  have key : ∀ {F : Set E} {G : Set E'}, F.Nonempty → F ⊆ P → G.Nonempty → G ⊆ Q →
      (normalCone (P ×ˢ Q) (F ×ˢ G)).comap
        (ContinuousLinearMap.coprodEquiv (R := ℝ) (S := ℝ) (M := ℝ)).toLinearMap =
      (normalCone P F).prod (normalCone Q G) := fun hF hFP hG hGQ => by
    ext ⟨c, d⟩
    exact coprod_mem_normalCone_iff hF hFP hG hGQ
  ext N
  constructor
  · rintro ⟨_, ⟨K, hK, hne, rfl⟩, rfl⟩
    obtain ⟨F, G, ⟨hF, hF'⟩, ⟨hG, hG'⟩, rfl⟩ := (isFace_prod_iff hne).1 hK
    exact ⟨_, ⟨F, hF, hF', rfl⟩, _, ⟨G, hG, hG', rfl⟩, (key hF' hF.subset hG' hG.subset).symm⟩
  · rintro ⟨_, ⟨F, hF, hF', rfl⟩, _, ⟨G, hG, hG', rfl⟩, rfl⟩
    exact ⟨_, ⟨F ×ˢ G, (isFace_prod_iff (hF'.prod hG')).2 ⟨F, G, ⟨hF, hF'⟩, ⟨hG, hG'⟩, rfl⟩,
      hF'.prod hG', rfl⟩, key hF' hF.subset hG' hG.subset⟩

/-- **The normal fan of a Minkowski sum is the common refinement of the normal fans** (G. M.
Ziegler, *Lectures on Polytopes*, Proposition 7.12). -/
theorem normalFan_add {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hPQ : IsPolytope (P + Q)) : normalFan hPQ = normalFan hP ⊓ normalFan hQ := by
  have hle : ∀ (c : StrongDual ℝ E) (x a y b : E), c (y + b) ≤ c (x + a) ↔
      c y + c b ≤ c x + c a := fun c x a y b => by rw [map_add, map_add]
  refine normalFan_eq (fun c hne => ?_) fun ⟨c, hc⟩ => ?_
  · have hPne := hne.of_add_left
    have hQne := hne.of_add_right
    refine ⟨_, normalCone_toExposed_mem_cones hP hPne c, _,
      normalCone_toExposed_mem_cones hQ hQne c, ?_⟩
    obtain ⟨x, hx⟩ := toExposed_nonempty hP hPne c
    obtain ⟨a, ha⟩ := toExposed_nonempty hQ hQne c
    ext d
    constructor
    · rintro ⟨h, h'⟩ z hz _ ⟨y, hy, b, hb, rfl⟩
      obtain ⟨x', hx', a', ha', rfl⟩ := hz.1
      have h1 := (hle c x' a' x a).1 (hz.2 _ ⟨x, hx.1, a, ha.1, rfl⟩)
      have h2 : x' ∈ c.toExposed P := ⟨hx', fun w hw => by
        linarith [hx.2 w hw, ha.2 a' ha']⟩
      have h3 : a' ∈ c.toExposed Q := ⟨ha', fun w hw => by
        linarith [ha.2 w hw, hx.2 x' hx']⟩
      exact (hle d x' a' y b).2 (add_le_add (h x' h2 y hy) (h' a' h3 b hb))
    · intro h
      have h1 : ∀ x ∈ c.toExposed P, ∀ a ∈ c.toExposed Q, x + a ∈ c.toExposed (P + Q) := by
        rintro x hx a ha
        refine ⟨⟨x, hx.1, a, ha.1, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, b, hb, rfl⟩
        exact (hle c x a y b).2 (add_le_add (hx.2 y hy) (ha.2 b hb))
      exact ⟨fun z hz y hy => by
          linarith [(hle d z a y a).1 (h _ (h1 z hz a ha) _ ⟨y, hy, a, ha.1, rfl⟩)],
        fun z hz y hy => by
          linarith [(hle d x z x y).1 (h _ (h1 x hx z hz) _ ⟨x, hx.1, y, hy, rfl⟩)]⟩
  · rw [PolyhedralFan.support_inf] at hc
    exact (nonempty_of_mem_support_normalFan hc.1).add (nonempty_of_mem_support_normalFan hc.2)

/-- A polytope with one point has the coarsest fan as normal fan. -/
theorem normalFan_singleton (x : E) (hx : IsPolytope ({x} : Set E)) : normalFan hx = ⊤ := by
  refine normalFan_eq (fun c _ => ?_) fun _ => singleton_nonempty x
  rw [PolyhedralFan.mem_cones_top, eq_top_iff]
  rintro d - y hy z rfl
  rw [hy.1]

/-- **The normal fan of a sum of finitely many polytopes is the common refinement of their normal
fans.** -/
theorem normalFan_sum {ι : Type*} (s : Finset ι) {P : ι → Set E} (hP : ∀ i, IsPolytope (P i))
    (h : IsPolytope (∑ i ∈ s, P i)) : normalFan h = s.inf fun i => normalFan (hP i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normalFan_singleton 0 h
  | insert a s ha ih =>
    have hs : IsPolytope (∑ i ∈ s, P i) := by
      clear ih h ha
      induction s using Finset.induction_on with
      | empty => exact isPolytope_singleton 0
      | insert b s hb ih =>
        rw [Finset.sum_insert hb]
        exact (hP b).add ih
    rw [Finset.inf_insert, ← ih hs, ← normalFan_add (hP a) hs (by rwa [← Finset.sum_insert ha])]
    congr 1
    exact Finset.sum_insert ha

end Operations

end TopComb.Polytopes
