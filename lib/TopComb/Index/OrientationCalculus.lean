module

public import TopComb.Obstruction.DegreeCalculus
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue

@[expose] public section

/-!
# Calculus of orientations and local degrees

Rules for TauCeti's homological orientations, local degrees and local indices, used to compute
local degrees in charts:

* `localDegree_comp_of_fiber`: the local degree of `h ∘ g` at `h y` is the product of the local
  degrees of `g` at `y` and of `h` at `h y`, for `h` injective over `y` (the three manifolds may be
  modelled on different spaces; `TopComb.HomologicalOrientation.localDegree_comp_of_fiber` is the
  case of a self-map `h`);
* `localDegree_homeomorph_eq_one_or`: a homeomorphism has local degree `±1`;
* `localDegree_comp_homeomorph`: composing with a homeomorphism of the target multiplies the local
  degree by the local degree of the homeomorphism;
* `comap_eq_self_of_localIndex`, `comap_eq_neg_of_localIndex`: on a connected manifold, the
  pullback of an orientation along a self-embedding `h` is the orientation or its reversal,
  according to the local index of `h` at any point;
* `comap_continuousLinearEquiv_of_det_pos`, `comap_continuousLinearEquiv_of_det_neg`: a linear
  automorphism of a finite-dimensional real normed space preserves or reverses every orientation
  according to the sign of its determinant.
-/

noncomputable section

open CategoryTheory Module Set Topology Filter TauCeti TauCeti.HomologicalOrientation

namespace TopComb.OrientationCalculus

section Composition

variable {M N P E F G : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (o'' : HomologicalOrientation P G n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
  (hG : finrank ℝ G = n)

include hG in
/-- **Composition with a map injective over a point.** For `h : N → P` with `h⁻¹(h y) = {y}` and
a compact fibre `g⁻¹(y)`, the local degree of `h ∘ g` at `h y` is the local degree of `g` at `y`
times the local degree of `h` at `h y`. -/
theorem localDegree_comp_of_fiber (g : C(M, N)) (h : C(N, P)) {y : N}
    (hfib : h ⁻¹' {h y} = {y}) (hK : IsCompact (g ⁻¹' {y})) :
    o.localDegree o'' hE (h.comp g) (h y) =
      o.localDegree o' hE g y * o'.localDegree o'' hF h (h y) := by
  set T := h ⁻¹' {h y} with hTdef
  have hT : IsCompact T := hfib ▸ isCompact_singleton
  have hgT : IsCompact (g ⁻¹' T) := by rw [hfib]; exact hK
  have hcls : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g subset_rfl n
      (o.fundamentalClassOn hE hgT) = o.localDegree o' hE g y • o'.fundamentalClassOn hF hT := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_localHomologyRestriction_eq_zero _ hF hT _ fun x hx => ?_
    have hxy : x = y := by
      have : x ∈ ({y} : Set N) := hfib ▸ hx
      exact this
    subst hxy
    rw [map_sub, map_zsmul, o.localHomologyRestriction_localHomologyMap_fundamentalClassOn o' hE
      g hgT hx, o'.localHomologyRestriction_fundamentalClassOn hF hT hx, sub_self]
  have hK' : IsCompact ((h.comp g) ⁻¹' {h y}) := hgT
  rw [localDegree_eq_iff o o'' hE hG _ hK', mul_zsmul,
    ← localHomologyMap_fundamentalClassOn_preimage_singleton o' o'' hF h hT, ← map_zsmul,
    ← hcls, ← ConcreteCategory.comp_apply, localHomologyMap_comp]

include hG in
/-- **A homeomorphism has local degree `±1`.** -/
theorem localDegree_homeomorph_eq_one_or (T : N ≃ₜ P) (y : N) :
    o'.localDegree o'' hF (T : C(N, P)) (T y) = 1 ∨
      o'.localDegree o'' hF (T : C(N, P)) (T y) = -1 := by
  have hfib : (T.symm : C(P, N)) ⁻¹' {(T.symm : C(P, N)) (T y)} = {T y} := by
    ext z
    simp [Homeomorph.eq_symm_apply, eq_comm]
  have hK : IsCompact ((T : C(N, P)) ⁻¹' {T y}) := by
    have : (T : C(N, P)) ⁻¹' {T y} = {y} := by
      ext z
      simp [T.injective.eq_iff]
    rw [this]
    exact isCompact_singleton
  have h1 := localDegree_comp_of_fiber o' o'' o' hF hG hF (T : C(N, P)) (T.symm : C(P, N)) hfib hK
  have hid : (T.symm : C(P, N)).comp (T : C(N, P)) = ContinuousMap.id N :=
    ContinuousMap.ext fun z => T.symm_apply_apply z
  have hy : (T.symm : C(P, N)) (T y) = y := T.symm_apply_apply y
  rw [hid, hy, localDegree_id] at h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1.symm

include hG in
/-- **Composition with a homeomorphism of the target**: it multiplies the local degree by the
local degree of the homeomorphism. -/
theorem localDegree_comp_homeomorph (f : C(M, N)) (T : N ≃ₜ P) (y : N) :
    o.localDegree o'' hE ((T : C(N, P)).comp f) (T y) =
      o.localDegree o' hE f y * o'.localDegree o'' hF (T : C(N, P)) (T y) := by
  have hfib : (T : C(N, P)) ⁻¹' {(T : C(N, P)) y} = {y} := by
    ext z
    simp [T.injective.eq_iff]
  by_cases hK : IsCompact (f ⁻¹' {y})
  · exact localDegree_comp_of_fiber o o' o'' hE hF hG f (T : C(N, P)) hfib hK
  · have hK' : ¬ IsCompact (((T : C(N, P)).comp f) ⁻¹' {T y}) := by
      have : ((T : C(N, P)).comp f) ⁻¹' {T y} = f ⁻¹' {y} := by
        ext z
        simp [T.injective.eq_iff]
      rwa [this]
    rw [localDegree_of_not_isCompact _ _ hE _ hK', localDegree_of_not_isCompact _ _ hE _ hK,
      zero_mul]

end Composition

section Comap

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n)

include hE in
/-- The local index of the identity from `o` to the pullback of `o` along an open embedding
`h : M → M` is the local index of `h` for `o` on both sides. -/
theorem localIndex_id_comap {h : M → M} (hh : IsOpenEmbedding h) (x : M) :
    o.localIndex (o.comap hh) (ContinuousMap.id M) x = o.localIndex o ⟨h, hh.continuous⟩ x := by
  have := localIndex_comap hE o o IsOpenEmbedding.id hh (f := ContinuousMap.id M)
    (g := ⟨h, hh.continuous⟩) (x := x) (Eventually.of_forall fun _ => rfl)
  rwa [HomologicalOrientation.comap_id] at this

include hE in
/-- On a connected manifold, a self-embedding with local index `1` at some point preserves the
orientation. -/
theorem comap_eq_self_of_localIndex [ConnectedSpace M] {h : M → M} (hh : IsOpenEmbedding h)
    (x : M) (hx : o.localIndex o ⟨h, hh.continuous⟩ x = 1) : o.comap hh = o := by
  rcases eq_or_eq_neg hE o (o.comap hh) with h1 | h1
  · exact h1
  · rw [← localIndex_id_comap o hE hh, h1, localIndex_neg_right o o hE, localIndex_id o hE] at hx
    norm_num at hx

include hE in
/-- On a connected manifold, a self-embedding with local index `-1` at some point reverses the
orientation. -/
theorem comap_eq_neg_of_localIndex [ConnectedSpace M] {h : M → M} (hh : IsOpenEmbedding h)
    (x : M) (hx : o.localIndex o ⟨h, hh.continuous⟩ x = -1) : o.comap hh = -o := by
  rcases eq_or_eq_neg hE o (o.comap hh) with h1 | h1
  · rw [← localIndex_id_comap o hE hh, h1, localIndex_id o hE] at hx
    norm_num at hx
  · exact h1

end Comap

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (O : HomologicalOrientation E E n) (hE : finrank ℝ E = n)

include hE in
theorem localIndex_continuousLinearEquiv (L : E ≃L[ℝ] E) (x : E) :
    O.localIndex O ⟨L, L.continuous⟩ x = SignType.sign (L : E →L[ℝ] E).det := by
  have hdet : (L : E →L[ℝ] E).det ≠ 0 := by
    show LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  exact O.localIndex_eq_sign_det hE (f := ⟨L, L.continuous⟩) (L : E →L[ℝ] E).hasFDerivAt hdet

include hE in
/-- **A linear automorphism of positive determinant preserves the orientation.** -/
theorem comap_continuousLinearEquiv_of_det_pos (L : E ≃L[ℝ] E)
    (hL : 0 < (L : E →L[ℝ] E).det) : O.comap L.toHomeomorph.isOpenEmbedding = O := by
  refine comap_eq_self_of_localIndex O hE _ 0 ?_
  have := localIndex_continuousLinearEquiv O hE L 0
  rw [sign_pos hL] at this
  exact this

include hE in
/-- **A linear automorphism of negative determinant reverses the orientation.** -/
theorem comap_continuousLinearEquiv_of_det_neg (L : E ≃L[ℝ] E)
    (hL : (L : E →L[ℝ] E).det < 0) : O.comap L.toHomeomorph.isOpenEmbedding = -O := by
  refine comap_eq_neg_of_localIndex O hE _ 0 ?_
  have := localIndex_continuousLinearEquiv O hE L 0
  rw [sign_neg hL] at this
  exact this

end Linear

end TopComb.OrientationCalculus
