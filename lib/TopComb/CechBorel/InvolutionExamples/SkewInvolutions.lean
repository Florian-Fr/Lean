module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth involutions on products of two spheres given by families of isometries

Let `E` and `V` be Euclidean spaces, `τ : E → E` and `φ : E × V → V` smooth maps which preserve the
norm of unit vectors, with `τ (τ x) = x` and `φ(τ x, φ(x, y)) = y` for unit vectors `x`, `y`. Then
`T(x, y) = (τ x, φ(x, y))` is a smooth involution on `S(E) × S(V)`, equivariant for the projection
to `S(E)`. Its fixed points are the pairs with `τ x = x` and `φ(x, y) = y`.

* `TopComb.SkewInvolution`: the data `(τ, φ)`; `TopComb.SkewInvolution.toMap`: the involution `T`.
* `TopComb.SkewInvolution.contMDiff_toMap`, `TopComb.SkewInvolution.involutive_toMap`.
* `TopComb.SkewInvolution.congr`: the involution on `S(F) × S(W)` for isometries `F ≅ E` and
  `W ≅ V`.
* `TopComb.signIsometry`, `TopComb.initialIncl`: changes of signs of coordinates of `ℝᵏ`, and the
  inclusion of `ℝᵏ` in `ℝˡ` as the subspace of the first coordinates.
* `TopComb.homeomorphRangeEq`: a compact space is homeomorphic to its image under an injective map.;
  `TopComb.quotientHomeomorphRangeEq`: the form for maps which are not injective.

Examples of such involutions on `Sⁿ × Sᵐ` are given by G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 411–415.
-/

@[expose] public section

noncomputable section

open Metric Module Topology
open scoped Manifold ContDiff

namespace TopComb

/-- **The image of a compact space.** An injective map from a compact space to a Hausdorff space is
a homeomorphism onto its image `F`. -/
def homeomorphRangeEq {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f) {F : Set Y}
    (hF : Set.range f = F) : X ≃ₜ F :=
  (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hF)

/-- **The image of a compact space modulo the fibres of the map.** Let `π : X → Q` be a quotient map
of a compact space and `f : X → Y` a map to a Hausdorff space such that `f x = f x'` if and only if
`π x = π x'`. Then `Q` is homeomorphic to the image `F` of `f`. -/
def quotientHomeomorphRangeEq {X Q Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Q] [TopologicalSpace Y] [T2Space Y] {π : X → Q} (hπ : IsQuotientMap π)
    (f : X → Y) (hf : Continuous f) (h : ∀ x x', f x = f x' ↔ π x = π x') {F : Set Y}
    (hF : Set.range f = F) : Q ≃ₜ F :=
  have : CompactSpace Q := hπ.surjective.compactSpace hπ.continuous
  have hg : (f ∘ Function.surjInv hπ.surjective) ∘ π = f := funext fun x =>
    (h _ _).2 (Function.surjInv_eq hπ.surjective _)
  homeomorphRangeEq (f ∘ Function.surjInv hπ.surjective) (hπ.continuous_iff.2 (hg.symm ▸ hf))
    (fun y y' hy => by
      rw [← Function.surjInv_eq hπ.surjective y, ← Function.surjInv_eq hπ.surjective y']
      exact (h _ _).1 hy)
    (by rw [← hF, ← hπ.surjective.range_comp, hg])

/-! ### Signs of coordinates and initial coordinates -/

section Coordinates

variable {k l : ℕ}

/-- The isometry of `ℝᵏ` which fixes the coordinates with `P i` and changes the signs of all other
coordinates. -/
def signIsometry (P : Fin k → Prop) [DecidablePred P] :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if P i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem signIsometry_apply (P : Fin k → Prop) [DecidablePred P] (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : signIsometry P x i = if P i then x i else -x i := by
  rw [signIsometry, LinearIsometryEquiv.piLpCongrRight_apply]
  change (if P i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (x i) = _
  split_ifs <;> rfl

theorem signIsometry_signIsometry (P : Fin k → Prop) [DecidablePred P]
    (x : EuclideanSpace ℝ (Fin k)) : signIsometry P (signIsometry P x) = x := by
  ext i
  rw [signIsometry_apply, signIsometry_apply]
  split_ifs
  exacts [rfl, neg_neg _]

theorem signIsometry_eq_self_iff (P : Fin k → Prop) [DecidablePred P]
    (x : EuclideanSpace ℝ (Fin k)) : signIsometry P x = x ↔ ∀ i, ¬ P i → x i = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [signIsometry_apply]
  split_ifs with h
  · exact ⟨fun _ hn => absurd h hn, fun _ => rfl⟩
  · exact ⟨fun hx _ => self_eq_neg.1 hx.symm, fun hx => by rw [hx h, neg_zero]⟩

/-- The inclusion `ℝᵏ → ℝˡ`, `k ≤ l`, as the subspace of the first `k` coordinates. -/
def initialIncl (h : k ≤ l) : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l) where
  toFun x := WithLp.toLp 2 fun i => if hi : (i : ℕ) < k then x ⟨i, hi⟩ else 0
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    symm
    refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (fun _ _ => by simp)
      (fun i _ hi => ?_) fun i _ => ?_
    · change (dite _ _ _ : ℝ) ^ 2 = 0
      rw [dite_eq_right fun hk => hi ⟨⟨i, hk⟩, by simp, rfl⟩, zero_pow two_ne_zero]
    · change _ = (dite _ _ _ : ℝ) ^ 2
      have hi : ((Fin.castLE h i : Fin l) : ℕ) < k := i.2
      rw [dite_eq_left hi]
      rfl

theorem initialIncl_apply_of_lt (h : k ≤ l) (x : EuclideanSpace ℝ (Fin k)) {i : Fin l}
    (hi : (i : ℕ) < k) : initialIncl h x i = x ⟨i, hi⟩ := dite_eq_left hi

theorem initialIncl_apply_of_le (h : k ≤ l) (x : EuclideanSpace ℝ (Fin k)) {i : Fin l}
    (hi : k ≤ i) : initialIncl h x i = 0 := dite_eq_right hi.not_gt

/-- The image of `ℝᵏ → ℝˡ` consists of the vectors whose last `l - k` coordinates vanish. -/
theorem mem_range_initialIncl_iff (h : k ≤ l) (y : EuclideanSpace ℝ (Fin l)) :
    y ∈ Set.range (initialIncl h) ↔ ∀ i : Fin l, k ≤ i → y i = 0 := by
  refine ⟨?_, fun hy => ⟨WithLp.toLp 2 fun i => y (Fin.castLE h i), ?_⟩⟩
  · rintro ⟨x, rfl⟩ i hi
    exact initialIncl_apply_of_le h x hi
  · ext i
    rcases lt_or_ge (i : ℕ) k with hi | hi
    · rw [initialIncl_apply_of_lt h _ hi]
      rfl
    · rw [initialIncl_apply_of_le h _ hi, hy i hi]

end Coordinates

/-! ### The involutions -/

/-- **Families of isometries with an involution on the base**: smooth maps `τ : E → E` and
`φ : E × V → V` which preserve the norm of unit vectors, with `τ (τ x) = x` and
`φ(τ x, φ(x, y)) = y` for all unit vectors `x` and `y`. -/
structure SkewInvolution (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The involution on the first factor. -/
  base : E → E
  /-- The family of maps of the second factor. -/
  fibre : E → V → V
  contDiff_base : ContDiff ℝ ∞ base
  contDiff_fibre : ContDiff ℝ ∞ fun p : E × V => fibre p.1 p.2
  norm_base : ∀ x, ‖x‖ = 1 → ‖base x‖ = 1
  norm_fibre : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖fibre x y‖ = 1
  base_base : ∀ x, ‖x‖ = 1 → base (base x) = x
  fibre_fibre : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → fibre (base x) (fibre x y) = y

namespace SkewInvolution

variable {E F V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (D : SkewInvolution E V)

/-- The map `T(x, y) = (τ x, φ(x, y))` of `S(E) × S(V)`. -/
def toMap (p : sphere (0 : E) 1 × sphere (0 : V) 1) : sphere (0 : E) 1 × sphere (0 : V) 1 :=
  (⟨D.base p.1, mem_sphere_zero_iff_norm.2 (D.norm_base _ (norm_eq_of_mem_sphere p.1))⟩,
    ⟨D.fibre p.1 p.2, mem_sphere_zero_iff_norm.2
      (D.norm_fibre _ _ (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2))⟩)

@[simp]
theorem coe_toMap_fst (p : sphere (0 : E) 1 × sphere (0 : V) 1) :
    ((D.toMap p).1 : E) = D.base p.1 := rfl

@[simp]
theorem coe_toMap_snd (p : sphere (0 : E) 1 × sphere (0 : V) 1) :
    ((D.toMap p).2 : V) = D.fibre p.1 p.2 := rfl

/-- `T(x, y) = (τ x, φ(x, y))` is an involution. -/
theorem involutive_toMap : Function.Involutive D.toMap := fun p =>
  Prod.ext (Subtype.ext (D.base_base _ (norm_eq_of_mem_sphere p.1)))
    (Subtype.ext (D.fibre_fibre _ _ (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)))

/-- The fixed points of `T` are the pairs `(x, y)` with `τ x = x` and `φ(x, y) = y`. -/
theorem toMap_eq_self_iff (p : sphere (0 : E) 1 × sphere (0 : V) 1) :
    D.toMap p = p ↔ D.base p.1 = p.1 ∧ D.fibre p.1 p.2 = p.2 := by
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff, coe_toMap_fst, coe_toMap_snd]

/-- `T(x, y) = (τ x, φ(x, y))` is smooth. -/
theorem contMDiff_toMap {n m : ℕ} [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ V = m + 1)] :
    ContMDiff ((𝓡 n).prod (𝓡 m)) ((𝓡 n).prod (𝓡 m)) ∞ D.toMap := by
  have h1 : ContMDiff ((𝓡 n).prod (𝓡 m)) 𝓘(ℝ, E) ∞
      fun p : sphere (0 : E) 1 × sphere (0 : V) 1 => (p.1 : E) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 n).prod (𝓡 m)) 𝓘(ℝ, V) ∞
      fun p : sphere (0 : E) 1 × sphere (0 : V) 1 => (p.2 : V) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  exact ((D.contDiff_base.contMDiff.comp h1).codRestrict_sphere fun p =>
    (D.toMap p).1.2).prodMk
      ((D.contDiff_fibre.contMDiff.comp (h1.prodMk_space h2)).codRestrict_sphere
      fun p => (D.toMap p).2.2)

/-- The maps `d⁻¹ τ d` and `(x, y) ↦ e⁻¹(φ(d(x), e(y)))` for isometries `d : F ≅ E` and
`e : W ≅ V`. -/
def congr (d : F ≃ₗᵢ[ℝ] E) (e : W ≃ₗᵢ[ℝ] V) : SkewInvolution F W where
  base x := d.symm (D.base (d x))
  fibre x y := e.symm (D.fibre (d x) (e y))
  contDiff_base := d.symm.contDiff.comp (D.contDiff_base.comp d.contDiff)
  contDiff_fibre := e.symm.contDiff.comp (D.contDiff_fibre.comp
    ((d.contDiff.comp contDiff_fst).prodMk (e.contDiff.comp contDiff_snd)))
  norm_base x hx := by rw [d.symm.norm_map, D.norm_base _ (by rwa [d.norm_map])]
  norm_fibre x y hx hy := by
    rw [e.symm.norm_map, D.norm_fibre _ _ (by rwa [d.norm_map]) (by rwa [e.norm_map])]
  base_base x hx := by
    rw [d.apply_symm_apply, D.base_base _ (by rwa [d.norm_map]), d.symm_apply_apply]
  fibre_fibre x y hx hy := by
    rw [e.apply_symm_apply, d.apply_symm_apply,
      D.fibre_fibre _ _ (by rwa [d.norm_map]) (by rwa [e.norm_map]), e.symm_apply_apply]

/-- The homeomorphism of `S(W)` and `S(V)` for an isometry `W ≅ V`. -/
def sphereCongr (e : W ≃ₗᵢ[ℝ] V) : sphere (0 : W) 1 ≃ₜ sphere (0 : V) 1 :=
  e.toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (e.norm_map x).symm ▸ Iff.rfl

@[simp]
theorem coe_sphereCongr (e : W ≃ₗᵢ[ℝ] V) (y : sphere (0 : W) 1) :
    (sphereCongr e y : V) = e y := rfl

/-- The fixed point sets of `T` on `S(E) × S(V)` and of the corresponding involution on
`S(F) × S(W)` are homeomorphic. -/
def fixedCongr (d : F ≃ₗᵢ[ℝ] E) (e : W ≃ₗᵢ[ℝ] V) :
    {p | (D.congr d e).toMap p = p} ≃ₜ {p | D.toMap p = p} :=
  ((sphereCongr d).prodCongr (sphereCongr e)).subtype fun _ =>
    ((toMap_eq_self_iff _ _).trans (and_congr d.symm_apply_eq e.symm_apply_eq)).trans
      (toMap_eq_self_iff _ _).symm

end SkewInvolution

end TopComb
