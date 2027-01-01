module

public import TopComb.Convex.VPolyhedron
public import TopComb.FiberPolytopes.SpecialCases

/-!
# The graph of the fibrewise maximum of an affine function on a polytope

Let `Q` be a polytope, `p` a linear map and `l` an affine function. For a point `x` of the polytope
`p(Q)` let `h(x)` be the maximum of `l` on the points of `Q` over `x` (`fibreMax Q p l`), and let
`R = {(p w, l w) | w ∈ Q}` (`liftedImage Q p l`).

* `TopComb.PolytopeTverberg.isGreatest_fibreMax`, `concaveOn_fibreMax`, `continuousOn_fibreMax`: the
  maximum is attained, and `h` is a continuous concave function. It is the upper envelope of the
  polytope `R` (`fibreMax_eq_upperEnvelope`).
* `TopComb.PolytopeTverberg.fibreMaxSet Q p l`: the points `w ∈ Q` with `l w = h (p w)`.
  `fibreMaxSet_eq_preimage`: this is the preimage in `Q` of the graph of `h`, and
  `fibreMaxSet_eq_iUnion_isUpperFace`: it is the union of the preimages of the upper faces of `R`.
* `TopComb.PolytopeTverberg.HasMajorant Q p l F`: there is an affine function `γ` with `l ≤ γ ∘ p`
  on `Q` and equality on `F`. `fibreMaxSet_eq_iUnion_hasMajorant`: **the set `fibreMaxSet Q p l` is
  the union of the nonempty faces `F` with this property.**
* `TopComb.PolytopeTverberg.isClosed_setOf_hasMajorant`: if `l` depends linearly on a parameter,
  then the set of the parameters with `HasMajorant Q p l F` is closed, as a projection of a
  polyhedron.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 5.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes TopComb.FiberPolytopes

namespace TopComb.PolytopeTverberg

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The polytope `R = (p, l)(Q)`** in `E × ℝ`. -/
def liftedImage (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) : Set (E × ℝ) :=
  (fun w => (p w, l w)) '' Q

/-- **The fibrewise maximum** `h(x) = max {l w | w ∈ Q, p w = x}`. -/
noncomputable def fibreMax (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) (x : E) : ℝ :=
  sSup (l '' {w ∈ Q | p w = x})

/-- **The points of `Q` in which `l` is maximal over their image under `p`.** -/
def fibreMaxSet (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) : Set W :=
  {w ∈ Q | l w = fibreMax Q p l (p w)}

/-- **The condition (5.2) of arXiv:2609.12483**: there is an affine function `γ` with
`l w ≤ γ (p w)` for all `w ∈ Q` and equality for all `w ∈ F`. -/
def HasMajorant (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) (F : Set W) : Prop :=
  ∃ γ : E →ᵃ[ℝ] ℝ, (∀ w ∈ Q, l w ≤ γ (p w)) ∧ ∀ z ∈ F, l z = γ (p z)

variable {Q F : Set W} {p : W →ₗ[ℝ] E} {l : W →ᵃ[ℝ] ℝ}

theorem liftedImage_eq_image (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    liftedImage Q p l = p.toAffineMap.prod l '' Q := rfl

theorem fst_image_liftedImage (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    Prod.fst '' liftedImage Q p l = p '' Q := by
  rw [liftedImage, image_image]

theorem isPolytope_liftedImage (hQ : IsPolytope Q) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    IsPolytope (liftedImage Q p l) := by
  classical
  obtain ⟨S, rfl⟩ := hQ
  exact ⟨S.image (p.toAffineMap.prod l), by
    rw [Finset.coe_image, ← AffineMap.image_convexHull, liftedImage_eq_image]⟩

/-- The fibrewise maximum is the upper envelope of `R`. -/
theorem fibreMax_eq_upperEnvelope (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    fibreMax Q p l = upperEnvelope (liftedImage Q p l) := by
  funext x
  rw [fibreMax, upperEnvelope]
  congr 1
  ext y
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, ⟨hw, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩

/-- **The maximum is attained.** -/
theorem isGreatest_fibreMax (hQ : IsPolytope Q) {x : E} (hx : x ∈ p '' Q) :
    IsGreatest (l '' {w ∈ Q | p w = x}) (fibreMax Q p l x) := by
  have h := isGreatest_upperEnvelope (isPolytope_liftedImage hQ p l) (x := x)
    (by rwa [fst_image_liftedImage])
  rw [← fibreMax_eq_upperEnvelope] at h
  convert h using 1
  ext y
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, ⟨hw, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩

theorem le_fibreMax (hQ : IsPolytope Q) {w : W} (hw : w ∈ Q) : l w ≤ fibreMax Q p l (p w) :=
  (isGreatest_fibreMax hQ (mem_image_of_mem p hw)).2 ⟨w, ⟨hw, rfl⟩, rfl⟩

/-- **The fibrewise maximum is concave.** -/
theorem concaveOn_fibreMax (hQ : IsPolytope Q) : ConcaveOn ℝ (p '' Q) (fibreMax Q p l) := by
  refine ⟨hQ.convex.linear_image p, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨v, ⟨hv, hvx⟩, hv'⟩ := (isGreatest_fibreMax (l := l) hQ hx).1
  obtain ⟨w, ⟨hw, hwy⟩, hw'⟩ := (isGreatest_fibreMax (l := l) hQ hy).1
  have h := le_fibreMax (p := p) (l := l) hQ (hQ.convex hv hw ha hb hab)
  rwa [Convex.combo_affine_apply hab, map_add, map_smul, map_smul, hvx, hwy, hv', hw'] at h

/-- **The fibrewise maximum is continuous.** -/
theorem continuousOn_fibreMax [FiniteDimensional ℝ E] (hQ : IsPolytope Q) :
    ContinuousOn (fibreMax Q p l) (p '' Q) := by
  have h := continuousOn_upperEnvelope (isPolytope_liftedImage hQ p l)
  rwa [← fibreMax_eq_upperEnvelope, fst_image_liftedImage] at h

/-- Formula (5.1) of arXiv:2609.12483: the points with maximal value of `l` form the preimage of the
graph of the fibrewise maximum. -/
theorem fibreMaxSet_eq_preimage (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    fibreMaxSet Q p l =
      Q ∩ (fun w => (p w, l w)) ⁻¹' ((fun x => (x, fibreMax Q p l x)) '' (p '' Q)) := by
  ext w
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, p w, mem_image_of_mem p hw, Prod.ext rfl h.symm⟩
  · rintro ⟨hw, x, -, h⟩
    have h1 : x = p w := congrArg Prod.fst h
    subst h1
    exact ⟨hw, (congrArg Prod.snd h).symm⟩

/-- The points with maximal value of `l` form the union of the preimages of the upper faces of the
polytope `R`. -/
theorem fibreMaxSet_eq_iUnion_isUpperFace [FiniteDimensional ℝ E] (hQ : IsPolytope Q) :
    fibreMaxSet Q p l =
      ⋃ G ∈ {G | IsUpperFace (liftedImage Q p l) G}, Q ∩ (fun w => (p w, l w)) ⁻¹' G := by
  have h := graph_upperEnvelope (isPolytope_liftedImage hQ p l)
  rw [← fibreMax_eq_upperEnvelope, fst_image_liftedImage] at h
  rw [fibreMaxSet_eq_preimage, h, preimage_sUnion, inter_iUnion₂]

/-- The preimage in `Q` of a face of `R` is a face of `Q`. -/
theorem isFace_inter_preimage_liftedImage [FiniteDimensional ℝ W] {G : Set (E × ℝ)}
    (hG : IsFace (liftedImage Q p l) G) : IsFace Q (Q ∩ (fun w => (p w, l w)) ⁻¹' G) :=
  isFace_preimage_of_image (f := p.toAffineMap.prod l) hG

/-! ### Majorants -/

theorem HasMajorant.mono {F' : Set W} (h : HasMajorant Q p l F) (hF : F' ⊆ F) :
    HasMajorant Q p l F' :=
  let ⟨γ, h1, h2⟩ := h; ⟨γ, h1, fun z hz => h2 z (hF hz)⟩

/-- **Supporting affine functions**: over every point `x` of `p(Q)` there is an affine majorant that
agrees with the fibrewise maximum in `x`. -/
theorem exists_majorant (hQ : IsPolytope Q) {x : E} (hx : x ∈ p '' Q) :
    ∃ γ : E →ᵃ[ℝ] ℝ, (∀ w ∈ Q, l w ≤ γ (p w)) ∧ γ x = fibreMax Q p l x := by
  obtain ⟨γ, h1, w, hw, h2⟩ := exists_affineMap_le (isPolytope_liftedImage hQ p (-l)) (x := x)
    (by rwa [fst_image_liftedImage])
  have h3 : p w = x := congrArg Prod.fst h2
  have h4 : -l w = γ x := congrArg Prod.snd h2
  have h5 : ∀ v ∈ Q, l v ≤ (-γ) (p v) := fun v hv =>
    le_neg_of_le_neg (h1 _ (mem_image_of_mem _ hv))
  refine ⟨-γ, h5, ?_⟩
  have h6 := isGreatest_fibreMax (l := l) hQ hx
  have h7 : (-γ) x = l w := by
    change -γ x = l w
    rw [← h4, neg_neg]
  rw [h7]
  refine le_antisymm (h6.2 ⟨w, ⟨hw, h3⟩, rfl⟩) ?_
  obtain ⟨v, ⟨hv, hvx⟩, hv'⟩ := h6.1
  rw [← hv', ← h7, ← hvx]
  exact h5 v hv

/-- A set with a majorant that touches `l` in its points consists of points with maximal value. -/
theorem HasMajorant.subset_fibreMaxSet (hQ : IsPolytope Q) (hF : F ⊆ Q)
    (h : HasMajorant Q p l F) : F ⊆ fibreMaxSet Q p l := by
  obtain ⟨γ, h1, h2⟩ := h
  refine fun z hz => ⟨hF hz, le_antisymm (le_fibreMax hQ (hF hz)) ?_⟩
  obtain ⟨w, ⟨hw, hwz⟩, h3⟩ := (isGreatest_fibreMax (l := l) hQ (mem_image_of_mem p (hF hz))).1
  rw [← h3, h2 z hz, ← hwz]
  exact h1 w hw

/-- Every point with maximal value lies in a face with a majorant that touches `l` on the face. -/
theorem exists_isFace_hasMajorant [FiniteDimensional ℝ W]
    (hQ : IsPolytope Q) {z : W} (hz : z ∈ fibreMaxSet Q p l) :
    ∃ F, IsFace Q F ∧ z ∈ F ∧ HasMajorant Q p l F := by
  obtain ⟨γ, h1, h2⟩ := exists_majorant (l := l) hQ (mem_image_of_mem p hz.1)
  refine ⟨{w ∈ Q | (l - γ.comp p.toAffineMap) w = 0},
    isFace_setOf_affineMap_eq_zero _ fun w hw => sub_nonpos.2 (h1 w hw),
    ⟨hz.1, sub_eq_zero.2 (hz.2.trans h2.symm)⟩, γ, h1, fun w hw => sub_eq_zero.1 hw.2⟩

/-- **The points with maximal value form the union of the faces with a majorant** that touches `l`
on the face. -/
theorem fibreMaxSet_eq_iUnion_hasMajorant [FiniteDimensional ℝ W]
    (hQ : IsPolytope Q) : fibreMaxSet Q p l =
      ⋃ F ∈ {F | IsFace Q F ∧ F.Nonempty ∧ HasMajorant Q p l F}, F := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨F, hF, hzF, h⟩ := exists_isFace_hasMajorant hQ hz
    exact mem_biUnion (show F ∈ {F | IsFace Q F ∧ F.Nonempty ∧ HasMajorant Q p l F} from
      ⟨hF, ⟨z, hzF⟩, h⟩) hzF
  · exact iUnion₂_subset fun F hF => hF.2.2.subset_fibreMaxSet hQ hF.1.subset

/-- A point in which `l` is maximal on `Q` is maximal over its image. -/
theorem mem_fibreMaxSet_of_isMaxOn (hQ : IsPolytope Q) {z : W} (hz : z ∈ Q)
    (h : ∀ w ∈ Q, l w ≤ l z) : z ∈ fibreMaxSet Q p l :=
  HasMajorant.subset_fibreMaxSet (F := {z}) hQ (singleton_subset_iff.2 hz)
    ⟨AffineMap.const ℝ E (l z), h, fun w hw => by rw [mem_singleton_iff.1 hw]; rfl⟩ rfl

/-! ### Dependence on parameters -/

/-- An affine inequality that holds on a set of points holds on their convex hull. -/
theorem le_on_convexHull {S : Set W} {g : W →ᵃ[ℝ] ℝ} (h : ∀ w ∈ S, g w ≤ 0) :
    ∀ w ∈ convexHull ℝ S, g w ≤ 0 :=
  fun _ hw => convexHull_min (t := g ⁻¹' Iic 0) h ((convex_Iic (0 : ℝ)).affine_preimage g) hw

/-- **The parameters with a majorant form a polyhedron.** Let `F` be a face of the polytope `Q` and
let `l y` be affine functions that depend linearly on `y` in a finite-dimensional space `V`. Then
the set of all `y` for which there is an affine function `γ` with `l y ≤ γ ∘ p` on `Q` and equality
on `F` is a polyhedron, the projection of the polyhedron of all pairs `(y, γ)`. -/
theorem isConvexPolyhedron_setOf_hasMajorant [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hQ : IsPolytope Q) (hF : IsFace Q F) (p : W →ₗ[ℝ] E) (l : V →ₗ[ℝ] W →ᵃ[ℝ] ℝ) :
    TauCeti.IsConvexPolyhedron {y | HasMajorant Q p (l y) F} := by
  have hfin : Finite (Q.extremePoints ℝ) := hQ.extremePoints_finite
  have hfin' : Finite (F.extremePoints ℝ) := (hQ.of_isFace hF).extremePoints_finite
  -- the affine function with linear part `c.1` and constant part `c.2`
  let γ : StrongDual ℝ E × ℝ → E →ᵃ[ℝ] ℝ := fun c =>
    c.1.toLinearMap.toAffineMap + AffineMap.const ℝ E c.2
  have hγ : ∀ c x, γ c x = c.1 x + c.2 := fun c x => rfl
  -- the difference of the two sides as a linear function of the pair
  let g : W → (V × (StrongDual ℝ E × ℝ)) →ₗ[ℝ] ℝ := fun w =>
    { toFun := fun c => l c.1 w - γ c.2 (p w)
      map_add' := fun a b => by
        simp only [hγ, Prod.fst_add, Prod.snd_add, map_add, _root_.add_apply]
        ring
      map_smul' := fun a b => by
        simp only [hγ, Prod.smul_fst, Prod.smul_snd, map_smul, _root_.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let g' : W → (V × (StrongDual ℝ E × ℝ)) →ᴬ[ℝ] ℝ := fun w =>
    (g w).toContinuousLinearMap.toContinuousAffineMap
  have h1 := (TauCeti.isConvexPolyhedron_setOf_forall fun w : Q.extremePoints ℝ => g' w).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fun w : F.extremePoints ℝ => -g' w)
  convert h1.image_affineMap (LinearMap.fst ℝ V (StrongDual ℝ E × ℝ)).toAffineMap using 1
  ext y
  constructor
  · rintro ⟨γ₀, h2, h3⟩
    refine ⟨(y, γ₀.linear.toContinuousLinearMap, γ₀ 0), ⟨fun w => ?_, fun w => ?_⟩, rfl⟩
    · have h4 : γ (γ₀.linear.toContinuousLinearMap, γ₀ 0) (p w) = γ₀ (p w) := by
        have := γ₀.map_vadd 0 (p w)
        simpa [hγ] using this.symm
      change l y w - γ (γ₀.linear.toContinuousLinearMap, γ₀ 0) (p w) ≤ 0
      rw [h4]
      exact sub_nonpos.2 (h2 w (extremePoints_subset w.2))
    · have h4 : γ (γ₀.linear.toContinuousLinearMap, γ₀ 0) (p w) = γ₀ (p w) := by
        have := γ₀.map_vadd 0 (p w)
        simpa [hγ] using this.symm
      change -(l y w - γ (γ₀.linear.toContinuousLinearMap, γ₀ 0) (p w)) ≤ 0
      rw [h4, h3 w (extremePoints_subset w.2), sub_self, neg_zero]
  · rintro ⟨⟨y', c⟩, ⟨h2, h3⟩, rfl⟩
    have h4 : ∀ w ∈ Q, (l y' - (γ c).comp p.toAffineMap) w ≤ 0 := by
      rw [hQ.convexHull_extremePoints]
      exact le_on_convexHull fun w hw => h2 ⟨w, hw⟩
    have h5 : ∀ w ∈ F, ((γ c).comp p.toAffineMap - l y') w ≤ 0 := by
      rw [(hQ.of_isFace hF).convexHull_extremePoints]
      refine le_on_convexHull fun w hw => ?_
      have h6 : -(l y' w - γ c (p w)) ≤ 0 := h3 ⟨w, hw⟩
      rwa [neg_sub] at h6
    exact ⟨γ c, fun w hw => sub_nonpos.1 (h4 w hw), fun w hw =>
      le_antisymm (sub_nonpos.1 (h4 w (hF.subset hw))) (sub_nonpos.1 (h5 w hw))⟩

/-- **The parameters with a majorant form a closed set.** -/
theorem isClosed_setOf_hasMajorant [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hQ : IsPolytope Q) (hF : IsFace Q F) (p : W →ₗ[ℝ] E) (l : V →ₗ[ℝ] W →ᵃ[ℝ] ℝ) :
    IsClosed {y | HasMajorant Q p (l y) F} :=
  (isConvexPolyhedron_setOf_hasMajorant hQ hF p l).isClosed

/-! ### The dimension of the lifted polytope -/

/-- **The dimension of `R`** is larger by one than that of its projection if `l` is not of the form
`β ∘ p` on `Q` with an affine function `β`. -/
theorem affineDim_liftedImage [FiniteDimensional ℝ E]
    (h : ¬∃ β : E →ᵃ[ℝ] ℝ, ∀ w ∈ Q, l w = β (p w)) :
    affineDim (liftedImage Q p l) = affineDim (p '' Q) + 1 := by
  set R := liftedImage Q p l
  let f : vectorSpan ℝ R →ₗ[ℝ] E := (LinearMap.fst ℝ E ℝ).domRestrict (vectorSpan ℝ R)
  have hrange : LinearMap.range f = vectorSpan ℝ (p '' Q) := by
    rw [← fst_image_liftedImage Q p l, LinearMap.range_domRestrict]
    exact AffineMap.map_vectorSpan (LinearMap.fst ℝ E ℝ).toAffineMap
  have hker : finrank ℝ (LinearMap.ker f) = 1 := by
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => h ?_)
    · let s : LinearMap.ker f →ₗ[ℝ] ℝ :=
        LinearMap.snd ℝ E ℝ ∘ₗ (vectorSpan ℝ R).subtype ∘ₗ (LinearMap.ker f).subtype
      have hs : Function.Injective s := fun v w hvw => by
        have h1 : v.1.1.1 = 0 := v.2
        have h2 : w.1.1.1 = 0 := w.2
        exact Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) hvw))
      simpa using LinearMap.finrank_le_finrank_of_injective hs
    · have hinj : Function.Injective f := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
      have h1 : InjOn (LinearMap.fst ℝ E ℝ).toAffineMap (affineSpan ℝ R) := by
        intro x hx y hy hxy
        have hv : x - y ∈ vectorSpan ℝ R := by
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hx hy
        have h2 : f ⟨x - y, hv⟩ = 0 := sub_eq_zero.2 hxy
        exact sub_eq_zero.1 (congrArg Subtype.val (hinj (h2.trans (map_zero f).symm)))
      obtain ⟨g, hg⟩ := exists_affineMap_leftInvOn h1
      refine ⟨(LinearMap.snd ℝ E ℝ).toAffineMap.comp g, fun w hw => ?_⟩
      have h2 : g (p w) = (p w, l w) := hg (subset_affineSpan ℝ R (mem_image_of_mem _ hw))
      exact (congrArg Prod.snd h2).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at h1
  exact h1.symm

end TopComb.PolytopeTverberg
