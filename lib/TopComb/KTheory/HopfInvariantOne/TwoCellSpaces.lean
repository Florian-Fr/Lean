module

public import TopComb.KTheory.HopfInvariantOne.PinchHomotopies

/-!
# Spaces with one cell attached to a sphere

Let `S^V` be the one-point compactification of a finite-dimensional real vector space `V`, let `D`
be the closed unit ball of a Euclidean space `E`, and let `T` be the compact Hausdorff space which
is obtained from `S^V` by attaching the ball `D` along a map `b : ∂D → S^V`.

* `TopComb.KTheory.TwoCellSpace`: these data.
* `TopComb.KTheory.TwoCellSpace.exists_desc`: maps on a product `P × T`.
* `TopComb.KTheory.TwoCellSpace.exists_collapse`: if `dim E = dim W`, the map `T → S^W` which
  collapses `S^V`.
* `TopComb.KTheory.TwoCellSpace.exists_of_sphere`: the data for a space `S(F) ∪_b D`, where `S(F)`
  is the unit sphere of a Euclidean space.
* `TopComb.KTheory.exists_sphere_pinch`: the identity of a sphere is homotopic to two maps such that
  for every point one of its two images is the base point.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set Metric
open scoped OnePoint unitInterval

namespace TopComb.KTheory

/-- **A sphere with one cell attached**: a space `T` with maps `S^V → T` and `D → T`, where `D` is
the closed unit ball of `E`, such that `T` is obtained from `S^V` by attaching `D` along a map
`b : ∂D → S^V`. A point `e₀` of the sphere `∂D` with `b(e₀) = ∞` is part of the data. -/
structure TwoCellSpace (V E T : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T] where
  /-- The inclusion of the sphere `S^V`. -/
  base : C(OnePoint V, T)
  /-- The characteristic map of the cell. -/
  cell : C(closedBall (0 : E) 1, T)
  /-- The attaching map. -/
  attach : C(sphere (0 : E) 1, OnePoint V)
  /-- The point over the point at infinity. -/
  pt : sphere (0 : E) 1
  attach_pt : attach pt = ∞
  base_injective : Function.Injective base
  cell_coe : ∀ x : sphere (0 : E) 1, cell ⟨x, sphere_subset_closedBall x.2⟩ = base (attach x)
  cell_injective : ∀ x y : closedBall (0 : E) 1, ‖(x : E)‖ < 1 → cell x = cell y → x = y
  cell_ne_base : ∀ (x : closedBall (0 : E) 1) v, ‖(x : E)‖ < 1 → cell x ≠ base v
  exists_or : ∀ t, (∃ v, base v = t) ∨ ∃ x, cell x = t

namespace TwoCellSpace

variable {V E T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T]

variable (E) in
/-- The polar coordinates `(ρ, θ) ↦ ρ θ` of the unit ball. -/
def polar : C(I × sphere (0 : E) 1, closedBall (0 : E) 1) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : E), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  continuous_toFun := by fun_prop

theorem coe_polar (r : I) (x : sphere (0 : E) 1) : (polar E (r, x) : E) = (r : ℝ) • (x : E) := rfl

theorem norm_polar (r : I) (x : sphere (0 : E) 1) : ‖(polar E (r, x) : E)‖ = r := by
  rw [coe_polar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg r.2.1]

theorem exists_polar_eq (e : sphere (0 : E) 1) (y : closedBall (0 : E) 1) :
    ∃ r x, polar E (r, x) = y := by
  have hy : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
  by_cases h : (y : E) = 0
  · exact ⟨0, e, Subtype.ext (by rw [coe_polar, h, Icc.coe_zero, zero_smul])⟩
  · refine ⟨⟨‖(y : E)‖, norm_nonneg _, hy⟩, ⟨‖(y : E)‖⁻¹ • (y : E), ?_⟩, Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) _

theorem polar_eq_iff {r s : I} {x y : sphere (0 : E) 1} (h : polar E (r, x) = polar E (s, y)) :
    r = s ∧ ((r : ℝ) = 0 ∨ x = y) := by
  have h1 : r = s := Subtype.ext (by rw [← norm_polar r x, h, norm_polar])
  refine ⟨h1, or_iff_not_imp_left.2 fun h2 ↦ Subtype.ext ?_⟩
  subst h1
  exact smul_right_injective E h2 (congrArg Subtype.val h)

variable (X : TwoCellSpace V E T)

theorem cell_polar_one (x : sphere (0 : E) 1) : X.cell (polar E (1, x)) = X.base (X.attach x) := by
  rw [← X.cell_coe]
  exact congrArg X.cell (Subtype.ext (one_smul ℝ (x : E)))

/-- Every point of `T` lies in `S^V` or in the open cell. -/
theorem base_or_polar (t : T) :
    (∃ v, X.base v = t) ∨ ∃ (r : I) (x : _), (r : ℝ) < 1 ∧ X.cell (polar E (r, x)) = t := by
  rcases X.exists_or t with h | ⟨y, rfl⟩
  · exact .inl h
  · obtain ⟨r, x, rfl⟩ := exists_polar_eq X.pt y
    rcases r.2.2.lt_or_eq with h | h
    · exact .inr ⟨r, x, h, rfl⟩
    · obtain rfl : r = 1 := Subtype.ext h
      exact .inl ⟨_, (X.cell_polar_one x).symm⟩

section Descent

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space T]

/-- **Maps on `P × T`.** A map on `P × S^V` and a map on `P × (I × ∂D)` define a map on `P × T` if
the second one is compatible with the attaching map for the radius `1` and does not depend on the
angle for the radius `0`. -/
theorem exists_desc {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    (g : C(P × OnePoint V, Z)) (k : C(P × (I × sphere (0 : E) 1), Z))
    (h₁ : ∀ p x, k (p, (1, x)) = g (p, X.attach x))
    (h₀ : ∀ p x y, k (p, (0, x)) = k (p, (0, y))) :
    ∃ F : C(P × T, Z), (∀ p v, F (p, X.base v) = g (p, v)) ∧
      ∀ p r x, F (p, X.cell (polar E (r, x))) = k (p, (r, x)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ _
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  let π : P × OnePoint V ⊕ P × (I × sphere (0 : E) 1) → P × T :=
    Sum.elim (Prod.map id X.base) (Prod.map id (X.cell ∘ polar E))
  have hπ : Continuous π := by
    refine Continuous.sumElim (by fun_prop) ?_
    exact continuous_id.prodMap (X.cell.continuous.comp (polar E).continuous)
  have hc : IsClosedMap π := by
    refine IsClosedMap.sumElim ?_ ?_
    · exact (isProperMap_id.prodMap X.base.continuous.isProperMap).isClosedMap
    · exact (isProperMap_id.prodMap
        (X.cell.continuous.comp (polar E).continuous).isProperMap).isClosedMap
  have hs : Function.Surjective π := by
    rintro ⟨p, t⟩
    rcases X.base_or_polar t with ⟨v, rfl⟩ | ⟨r, x, -, rfl⟩
    · exact ⟨.inl (p, v), rfl⟩
    · exact ⟨.inr (p, (r, x)), rfl⟩
  let π' : C(P × OnePoint V ⊕ P × (I × sphere (0 : E) 1), P × T) := ⟨π, hπ⟩
  have hq : IsQuotientMap π' := hc.isQuotientMap hπ hs
  let f : C(P × OnePoint V ⊕ P × (I × sphere (0 : E) 1), Z) :=
    ⟨Sum.elim g k, g.continuous.sumElim k.continuous⟩
  have key (p : P) (r : I) (x : sphere (0 : E) 1) (v : OnePoint V)
      (h : X.base v = X.cell (polar E (r, x))) : g (p, v) = k (p, (r, x)) := by
    rcases r.2.2.lt_or_eq with hr | hr
    · exact absurd h.symm (X.cell_ne_base _ _ (by rwa [norm_polar]))
    · obtain rfl : r = 1 := Subtype.ext hr
      rw [h₁, X.base_injective (h.trans (X.cell_polar_one x))]
  have hf : Function.FactorsThrough f π' := by
    rintro (⟨p, v⟩ | ⟨p, r, x⟩) (⟨p', v'⟩ | ⟨p', r', x'⟩) h
    · obtain rfl : p = p' := congrArg Prod.fst h
      have h : X.base v = X.base v' := congrArg Prod.snd h
      exact congrArg (fun v ↦ g (p, v)) (X.base_injective h)
    · obtain rfl : p = p' := congrArg Prod.fst h
      exact key _ _ _ _ (congrArg Prod.snd h)
    · obtain rfl : p = p' := congrArg Prod.fst h
      exact (key _ _ _ _ (congrArg Prod.snd h).symm).symm
    · obtain rfl : p = p' := congrArg Prod.fst h
      have h : X.cell (polar E (r, x)) = X.cell (polar E (r', x')) := congrArg Prod.snd h
      change k (p, (r, x)) = k (p, (r', x'))
      rcases r.2.2.lt_or_eq with hr | hr
      · obtain ⟨rfl, h2⟩ := polar_eq_iff (X.cell_injective _ _ (by rwa [norm_polar]) h)
        rcases h2 with h2 | rfl
        · obtain rfl : r = 0 := Subtype.ext h2
          exact h₀ _ _ _
        · rfl
      · obtain rfl : r = 1 := Subtype.ext hr
        rw [h₁]
        exact key _ _ _ _ ((X.cell_polar_one x).symm.trans h)
  refine ⟨hq.lift f hf, fun p v ↦ ?_, fun p r x ↦ ?_⟩
  · exact congrArg (fun φ : C(_, Z) ↦ φ (.inl (p, v))) (hq.lift_comp f hf)
  · exact congrArg (fun φ : C(_, Z) ↦ φ (.inr (p, (r, x)))) (hq.lift_comp f hf)

end Descent

section Collapse

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space T] [CompactSpace T]

/-- **The collapse of `S^V`**: a map `T → S^W` which identifies `T / S^V` with `S^W`, where
`dim W = dim E`. -/
theorem exists_collapse (h : finrank ℝ E = finrank ℝ W) :
    ∃ c : C(T, OnePoint W), IsCollapse c (range X.base) ∞ := by
  have : ProperSpace W := FiniteDimensional.proper ℝ _
  let e : E ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq h
  have he (x : sphere (0 : E) 1) : 0 < ‖e x‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have h1 : (x : E) = 0 := e.injective (h.trans (map_zero e).symm)
    have h2 := norm_eq_of_mem_sphere x
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  let k : C(Unit × (I × sphere (0 : E) 1), OnePoint W) :=
    ⟨fun p ↦ homPoint (e ((p.2.1 : ℝ) • (p.2.2 : E))) (1 - (p.2.1 : ℝ)),
      continuous_homPoint (by fun_prop) (by fun_prop) (fun p ↦ by
        rw [map_smul, norm_smul, Real.norm_of_nonneg p.2.1.2.1]
        rcases p.2.1.2.1.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · have := mul_pos h (he p.2.2)
          positivity) fun p ↦ sub_nonneg.2 p.2.1.2.2⟩
  obtain ⟨F, h1, h2⟩ := X.exists_desc (.const (Unit × OnePoint V) ∞) k (fun p x ↦ by
    change homPoint _ (1 - ((1 : I) : ℝ)) = ∞
    rw [Icc.coe_one, sub_self, homPoint_zero]) fun p x y ↦ by
      change homPoint (e (((0 : I) : ℝ) • (x : E))) _ = homPoint (e (((0 : I) : ℝ) • (y : E))) _
      rw [Icc.coe_zero, zero_smul, zero_smul]
  have h2' (r : I) (x : sphere (0 : E) 1) (hr : (r : ℝ) < 1) :
      F ((), X.cell (polar E (r, x))) = ((1 - (r : ℝ))⁻¹ • (r : ℝ) • e x : W) := by
    rw [h2]
    change homPoint (e ((r : ℝ) • (x : E))) _ = _
    rw [homPoint_of_ne _ (sub_pos.2 hr).ne', map_smul]
  refine ⟨⟨fun t ↦ F ((), t), by fun_prop⟩,
    PointedGSpace.isCollapse_of_compact (by fun_prop) ?_ ?_ ?_⟩
  · intro w
    induction w using OnePoint.rec with
    | infty => exact ⟨X.base ∞, h1 _ _⟩
    | coe w =>
      by_cases hw : w = 0
      · refine ⟨X.cell (polar E (0, X.pt)), (h2' 0 X.pt zero_lt_one).trans ?_⟩
        rw [Icc.coe_zero, zero_smul, smul_zero, hw]
      · have h3 : e.symm w ≠ 0 := fun h ↦ hw (e.symm.injective (h.trans (map_zero _).symm))
        have h4 : 0 < ‖e.symm w‖ := norm_pos_iff.2 h3
        have h5 : ‖e.symm w‖ / (1 + ‖e.symm w‖) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        refine ⟨X.cell (polar E (⟨‖e.symm w‖ / (1 + ‖e.symm w‖), by positivity, h5.le⟩,
          ⟨‖e.symm w‖⁻¹ • e.symm w, ?_⟩)), (h2' _ _ h5).trans (congrArg _ ?_)⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne']
        · change (1 - ‖e.symm w‖ / (1 + ‖e.symm w‖))⁻¹ • (‖e.symm w‖ / (1 + ‖e.symm w‖)) •
            e (‖e.symm w‖⁻¹ • e.symm w) = w
          rw [map_smul, e.apply_symm_apply, smul_smul, smul_smul]
          have h6 : (1 - ‖e.symm w‖ / (1 + ‖e.symm w‖))⁻¹ * (‖e.symm w‖ / (1 + ‖e.symm w‖)) *
              ‖e.symm w‖⁻¹ = 1 := by
            have h7 : 1 - ‖e.symm w‖ / (1 + ‖e.symm w‖) = (1 + ‖e.symm w‖)⁻¹ := by
              field_simp
              ring
            rw [h7]
            field_simp
          rw [h6, one_smul]
  · rintro _ ⟨v, rfl⟩
    exact h1 _ _
  · intro t t' h3 ht
    rcases X.base_or_polar t with ht' | ⟨r, x, hr, rfl⟩
    · exact absurd ht' ht
    rcases X.base_or_polar t' with ⟨v, rfl⟩ | ⟨s, y, hs, rfl⟩
    · exact absurd (((h2' r x hr).symm.trans h3).trans (h1 _ _)) (OnePoint.coe_ne_infty _)
    have h4 := OnePoint.coe_injective ((h2' r x hr).symm.trans (h3.trans (h2' s y hs)))
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul] at h4
    have h5 := e.injective h4
    have hr' := sub_pos.2 hr
    have hs' := sub_pos.2 hs
    have h6 := congrArg norm h5
    rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg r.2.1, Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (inv_nonneg.2 hr'.le), Real.norm_of_nonneg (inv_nonneg.2 hs'.le)] at h6
    have h7 : r = s := by
      refine Subtype.ext ?_
      field_simp at h6
      linarith
    subst h7
    exact congrArg X.cell (Subtype.ext
      (smul_right_injective E (inv_ne_zero hr'.ne') h5))

end Collapse

/-- **Spaces `S(F) ∪_b D(E)`.** Let `b : ∂D → S(F)` be a map to the unit sphere of a Euclidean space
`F` with `dim F = dim V + 1`, and let `T` be a space with maps `j : S(F) → T` and `Φ : D → T` which
describe `T` as the space which is obtained from `S(F)` by attaching `D` along `b`. Then `T` is a
`TopComb.KTheory.TwoCellSpace` for a homeomorphism `S^V ≅ S(F)`. -/
theorem exists_of_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] (hVF : finrank ℝ F = finrank ℝ V + 1)
    (j : C(sphere (0 : F) 1, T)) (Φ : C(closedBall (0 : E) 1, T))
    (b : C(sphere (0 : E) 1, sphere (0 : F) 1)) (e₀ : sphere (0 : E) 1)
    (hj : Function.Injective j)
    (hb : ∀ x : sphere (0 : E) 1, Φ ⟨x, sphere_subset_closedBall x.2⟩ = j (b x))
    (hΦ : ∀ x y : closedBall (0 : E) 1, ‖(x : E)‖ < 1 → Φ x = Φ y → x = y)
    (hΦj : ∀ (x : closedBall (0 : E) 1) v, ‖(x : E)‖ < 1 → Φ x ≠ j v)
    (hT : ∀ t, (∃ v, j v = t) ∨ ∃ x, Φ x = t) :
    ∃ (X : TwoCellSpace V E T) (h : OnePoint V ≃ₜ sphere (0 : F) 1), X.cell = Φ ∧
      ∀ v, X.base v = j (h v) := by
  let w : F := b e₀
  have hw : ‖w‖ = 1 := norm_eq_of_mem_sphere (b e₀)
  have hw' : finrank ℝ V = finrank ℝ (ℝ ∙ w)ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton (by rw [← norm_ne_zero_iff, hw]; exact one_ne_zero)] at h1
    omega
  let τ : OnePoint V ≃ₜ sphere (0 : F) 1 :=
    (ContinuousLinearEquiv.ofFinrankEq hw').toHomeomorph.onePointCongr.trans
      (onePointHyperplaneHomeoUnitSphere hw)
  have hw₀ : onePointHyperplaneHomeoUnitSphere hw ∞ = b e₀ :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _
  have hτ : τ ∞ = b e₀ := hw₀
  exact ⟨{
    base := ⟨fun v ↦ j (τ v), by fun_prop⟩
    cell := Φ
    attach := ⟨fun x ↦ τ.symm (b x), by fun_prop⟩
    pt := e₀
    attach_pt := by
      change τ.symm (b e₀) = ∞
      rw [← hτ, τ.symm_apply_apply]
    base_injective := hj.comp τ.injective
    cell_coe := fun x ↦ (hb x).trans (congrArg j (τ.apply_symm_apply (b x)).symm)
    cell_injective := hΦ
    cell_ne_base := fun x v hx ↦ hΦj x (τ v) hx
    exists_or := fun t ↦ (hT t).imp_left fun ⟨v, hv⟩ ↦
      ⟨τ.symm v, (congrArg j (τ.apply_symm_apply v)).trans hv⟩ }, τ, rfl, fun _ ↦ rfl⟩

end TwoCellSpace

/-- **Two homotopies of a sphere.** The identity of the unit sphere of `E`, `dim E ≥ 2`, is
homotopic to two maps such that for every point `x` one of its two images is the base point. -/
theorem exists_sphere_pinch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E) (e₀ : sphere (0 : E) 1) :
    ∃ H₁ H₂ : C(I × sphere (0 : E) 1, sphere (0 : E) 1), (∀ x, H₁ (0, x) = x) ∧
      (∀ x, H₂ (0, x) = x) ∧ ∀ x, H₁ (1, x) = e₀ ∨ H₂ (1, x) = e₀ := by
  have h0 : (e₀ : E) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere]
    exact one_ne_zero
  have hU : 0 < finrank ℝ (ℝ ∙ (e₀ : E))ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e₀ : E))
    rw [finrank_span_singleton h0] at h1
    omega
  have := Module.nontrivial_of_finrank_pos hU
  obtain ⟨H₁, H₂, h₁, h₂, h₃⟩ := exists_pinch_homotopies (ℝ ∙ (e₀ : E))ᗮ
  let τ : OnePoint (ℝ ∙ (e₀ : E))ᗮ ≃ₜ sphere (0 : E) 1 :=
    onePointHyperplaneHomeoUnitSphere (norm_eq_of_mem_sphere e₀)
  have hτ : τ ∞ = e₀ := OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _
  refine ⟨⟨fun p ↦ τ (H₁ (p.1, τ.symm p.2)), by fun_prop⟩,
    ⟨fun p ↦ τ (H₂ (p.1, τ.symm p.2)), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (congrArg τ (h₁ _)).trans (τ.apply_symm_apply x)
  · exact (congrArg τ (h₂ _)).trans (τ.apply_symm_apply x)
  · exact (h₃ (τ.symm x)).imp (fun h ↦ (congrArg τ h).trans hτ) fun h ↦ (congrArg τ h).trans hτ

end TopComb.KTheory
