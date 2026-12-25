module

public import TopComb.ChernClasses.ThomPair

/-!
# Line bundles of free circle spaces

Let `p : P → B` be the orbit map of a free circle space and `f : P → V` a map to the unit sphere of
a complex inner product space such that `f(g x)` is a multiple of `f(x)`. The lines `ℂ f(x)` form a
line bundle `ComplexProjectionBundle.orbitLine` over `B`.

* `chernClass_orbitLine_inv`: if `f(g x) = g⁻¹ f(x)`, then `(x, z) ↦ z f(x)` identifies the bundle
  with `P ×_{S¹} ℂ`, where the circle acts diagonally, with weight one on `ℂ`
  (`isOrbitMap_orbitLineMap`), and **`c_1(P ×_{S¹} ℂ)` is the class of the circle space `P`**;
* `chernClass_orbitLine`: if `f(g x) = g f(x)`, then `c_1` is the negative of the class of `P`;
* `sphereLine`: the bundle `P ×_{S¹} ℂ` for a circle space `P` with an equivariant map to the sphere
  `S(ℂⁿ⁺¹)`, for example `P = S²ⁿ⁺¹ × X` with the diagonal action;
* `tautLine`: the tautological line bundle over `P(E)`, with `c_1 = -x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module MulAction Topology
open scoped ComplexConjugate InnerProductSpace

namespace TopComb.ComplexProjectionBundle

variable {P B V : Type} [TopologicalSpace P] [TopologicalSpace B] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The bundle of the lines spanned by a family of unit vectors. -/
def unitLine (f : C(P, V)) (hf : ∀ x, ‖f x‖ = 1) : ComplexProjectionBundle P V where
  pr := ⟨fun x ↦ (innerSL ℂ (f x)).smulRight (f x),
    ((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
      ((innerSL ℂ).continuous.comp f.continuous)).clm_apply f.continuous⟩
  idem x v := by
    change ⟪f x, ⟪f x, v⟫_ℂ • f x⟫_ℂ • f x = ⟪f x, v⟫_ℂ • f x
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
    simp
  symm x v w := by
    change ⟪⟪f x, v⟫_ℂ • f x, w⟫_ℂ = ⟪v, ⟪f x, w⟫_ℂ • f x⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem mem_unitLine {f : C(P, V)} {hf : ∀ x, ‖f x‖ = 1} {x : P} {v : V} :
    v ∈ (unitLine f hf).fiber x ↔ ∃ c : ℂ, c • f x = v := by
  rw [mem_fiber]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  change ⟪f x, c • f x⟫_ℂ • f x = c • f x
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
  simp

theorem fiber_unitLine (f : C(P, V)) (hf : ∀ x, ‖f x‖ = 1) (x : P) :
    (unitLine f hf).fiber x = Submodule.span ℂ {f x} :=
  Submodule.ext fun _ ↦ mem_unitLine.trans Submodule.mem_span_singleton.symm

theorem hasRank_unitLine (f : C(P, V)) (hf : ∀ x, ‖f x‖ = 1) :
    (unitLine f hf).HasRank 1 := fun x ↦ by
  rw [fiber_unitLine]
  exact finrank_span_singleton fun h ↦ by simpa [h] using hf x

section Orbit

variable [MulAction Circle P] {p : C(P, B)} (hp : IsOrbitSpaceMap Circle p) (f : C(P, V))
  (hf : ∀ x, ‖f x‖ = 1) (h : ∀ (g : Circle) x, ∃ c : Circle, f (g • x) = (c : ℂ) • f x)

include hp h in
theorem fiber_unitLine_eq (x x' : P) (hx : p x = p x') :
    (unitLine f hf).fiber x = (unitLine f hf).fiber x' := by
  obtain ⟨g, rfl⟩ := (hp.eq_iff x x').1 hx
  obtain ⟨c, hc⟩ := h g x'
  rw [fiber_unitLine, fiber_unitLine, hc]
  exact Submodule.span_singleton_smul_eq (Circle.coe_ne_zero c).isUnit _

/-- **The line bundle** over the orbit space of a free circle space `P` with the lines `ℂ f(x)`. -/
def orbitLine : ComplexProjectionBundle B V :=
  (unitLine f hf).descend hp.isQuotientMap (fiber_unitLine_eq hp f hf h)

theorem hasRank_orbitLine : (orbitLine hp f hf h).HasRank 1 :=
  (hasRank_unitLine f hf).descend _ _

theorem mem_orbitLine {x : P} {v : V} :
    v ∈ (orbitLine hp f hf h).fiber (p x) ↔ ∃ c : ℂ, c • f x = v := by
  rw [orbitLine, fiber_descend]
  exact mem_unitLine

/-- The map `f` as a map to the unit sphere bundle. -/
def orbitLineSection : C(P, (orbitLine hp f hf h).Sph) :=
  ⟨fun x ↦ .of (p x) (f x) ((mem_orbitLine hp f hf h).2 ⟨1, one_smul _ _⟩) (hf x),
    Sph.continuous_iff.2 ⟨p.continuous, f.continuous⟩⟩

variable [FiniteDimensional ℂ V] (l : C(P, MilnorJoin Circle))
  (hl : ∀ (g : Circle) x, l (g • x) = g • l x) (K : Type) [CommRing K]

/-- If `f(g x) = g f(x)`, the first Chern class of the bundle of the lines `ℂ f(x)` is the negative
of the class of the circle space. -/
theorem chernClass_orbitLine (h' : ∀ (g : Circle) x, f (g • x) = (g : ℂ) • f x) :
    (hasRank_orbitLine hp f hf h).chernClass K 1 = -circleOrbitClass K hp l hl := by
  rw [HasRank.chernClass_one_of_line]
  exact congrArg _ ((cohomologyMap_id 2 _).symm.trans (cohomologyMap_orbitClass K hp l hl
    (hasRank_orbitLine hp f hf h).isOrbitMap_pt _ _ (orbitLineSection hp f hf h) (.id B)
      (fun _ ↦ rfl) fun g x ↦ Sph.ext (hp.map_smul g x) (h' g x)))

/-- **The first Chern class of** `P ×_{S¹} ℂ`: if `f(g x) = g⁻¹ f(x)`, the first Chern class of the
bundle of the lines `ℂ f(x)` is the class of the circle space. -/
theorem chernClass_orbitLine_inv (h' : ∀ (g : Circle) x, f (g • x) = ((g⁻¹ : Circle) : ℂ) • f x) :
    (hasRank_orbitLine hp f hf h).chernClass K 1 = circleOrbitClass K hp l hl := by
  rw [HasRank.chernClass_one_of_line]
  refine (congrArg _ ((cohomologyMap_id 2 _).symm.trans (cohomologyMap_orbitClass_inv K hp l hl
    (hasRank_orbitLine hp f hf h).isOrbitMap_pt _ _ (orbitLineSection hp f hf h) (.id B)
      (fun _ ↦ rfl) fun g x ↦ Sph.ext (hp.map_smul g x) (h' g x)))).trans (neg_neg _)

end Orbit

/-! ### The total space of `P ×_{S¹} ℂ` -/

section Total

variable [MulAction Circle P] {p : C(P, B)}
  (hp : IsOrbitSpaceMap Circle p) (f : C(P, V)) (hf : ∀ x, ‖f x‖ = 1)
  (h : ∀ (g : Circle) x, ∃ c : Circle, f (g • x) = (c : ℂ) • f x)

/-- The map `(x, z) ↦ z f(x)` from `P × ℂ` to the total space of the bundle of the lines
`ℂ f(x)`. -/
def orbitLineMap : C(P × ℂ, (orbitLine hp f hf h).Tot) :=
  ⟨fun a ↦ .of (p a.1) (a.2 • f a.1) ((mem_orbitLine hp f hf h).2 ⟨a.2, rfl⟩),
    Tot.continuous_iff.2 ⟨p.continuous.comp continuous_fst,
      continuous_snd.smul (f.continuous.comp continuous_fst)⟩⟩

/-- **The total space of the bundle is** `P ×_{S¹} ℂ`: if `f(g x) = g⁻¹ f(x)`, then
`(x, z) ↦ z f(x)` is an orbit map of the diagonal action of the circle on `P × ℂ`. -/
theorem isOrbitMap_orbitLineMap
    (h' : ∀ (g : Circle) x, f (g • x) = ((g⁻¹ : Circle) : ℂ) • f x) :
    IsOrbitSpaceMap Circle (orbitLineMap hp f hf h) where
  isOpenQuotientMap := by
    have hin (x : P) (c : ℂ) : ⟪f x, c • f x⟫_ℂ = c := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
      simp
    refine ⟨?_, (orbitLineMap hp f hf h).continuous, fun U hU ↦ ?_⟩
    · intro t
      obtain ⟨x, hx⟩ := hp.surjective t.pt
      obtain ⟨c, hc⟩ := (mem_orbitLine hp f hf h (x := x) (v := t.vec)).1 (hx ▸ t.vec_mem)
      exact ⟨(x, c), Tot.ext hx hc⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨⟨x, c⟩, hxc, rfl⟩
      obtain ⟨A, D, hA, hD, hxA, hcD, hAD⟩ := isOpen_prod_iff.1 hU x c hxc
      have hO : IsOpen {q : (orbitLine hp f hf h).Tot × P | ⟪f q.2, q.1.vec⟫_ℂ ∈ D} :=
        hD.preimage ((f.continuous.comp continuous_snd).inner
          (Tot.continuous_vec.comp continuous_fst))
      obtain ⟨N, A', hN, hA', htN, hxA', hNA⟩ := isOpen_prod_iff.1 hO
        (orbitLineMap hp f hf h (x, c)) x (by
          change ⟪f x, c • f x⟫_ℂ ∈ D
          rwa [hin])
      refine Filter.mem_of_superset ((hN.inter ((hp.isOpenQuotientMap.isOpenMap _
        (hA.inter hA')).preimage Tot.continuous_pt)).mem_nhds ⟨htN, x, ⟨hxA, hxA'⟩, rfl⟩) ?_
      rintro t ⟨ht, y, ⟨hy, hy'⟩, hyt⟩
      obtain ⟨c', hc'⟩ := (mem_orbitLine hp f hf h (x := y) (v := t.vec)).1 (hyt ▸ t.vec_mem)
      refine ⟨(y, c'), hAD ⟨hy, ?_⟩, Tot.ext hyt hc'⟩
      have h₁ : ⟪f y, t.vec⟫_ℂ ∈ D := hNA (Set.mk_mem_prod ht hy')
      rwa [← hc', hin] at h₁
  eq_iff a b := by
    constructor
    · intro hab
      obtain ⟨g, hg⟩ := (hp.eq_iff a.1 b.1).1 (congrArg Tot.pt hab)
      have h₁ : a.2 • f a.1 = b.2 • f b.1 := congrArg Tot.vec hab
      rw [← hg, h', smul_smul] at h₁
      have h₂ := smul_left_injective ℂ (fun h0 ↦ by simpa [h0] using hf b.1 : f b.1 ≠ 0) h₁
      refine ⟨g, Prod.ext hg ?_⟩
      change (g : ℂ) * b.2 = a.2
      rw [← h₂, Circle.coe_inv, mul_left_comm, mul_inv_cancel₀ (Circle.coe_ne_zero g), mul_one]
    · rintro ⟨g, rfl⟩
      refine Tot.ext (hp.map_smul g b.1) ?_
      change ((g : ℂ) * b.2) • f (g • b.1) = b.2 • f b.1
      rw [h', smul_smul, Circle.coe_inv, mul_right_comm, mul_inv_cancel₀ (Circle.coe_ne_zero g),
        one_mul]

end Total

/-! ### The conjugation of `ℂⁿ` -/

/-- The conjugation of the coordinates, a conjugate linear isometry of `ℂⁿ`. -/
def conjEuclidean (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 fun i ↦ conj (v i)
  invFun v := WithLp.toLp 2 fun i ↦ conj (v i)
  map_add' v w := by ext i; exact map_add _ _ _
  map_smul' c v := by ext i; exact map_mul _ _ _
  left_inv v := by ext i; exact Complex.conj_conj _
  right_inv v := by ext i; exact Complex.conj_conj _
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (Complex.norm_conj _))

/-! ### Circle spaces over a sphere -/

section Sphere

variable [MulAction Circle P] {p : C(P, B)} (hp : IsOrbitSpaceMap Circle p) {n : ℕ}
  (q : C(P, ScalarSphere n)) (hq : ∀ (g : Circle) x, q (g • x) = g • q x)

/-- The conjugate `x ↦ conj q(x)` of a map to the sphere `S(ℂⁿ⁺¹)`. -/
def conjVec : C(P, EuclideanSpace ℂ (Fin (n + 1))) :=
  ⟨fun x ↦ conjEuclidean (n + 1) (q x).vec, (conjEuclidean (n + 1)).continuous.comp
    (ScalarSphere.continuous_vec.comp q.continuous)⟩

omit [MulAction Circle P] in
theorem norm_conjVec (x : P) : ‖conjVec q x‖ = 1 :=
  ((conjEuclidean (n + 1)).norm_map _).trans (q x).norm_vec

include hq in
theorem conjVec_smul (g : Circle) (x : P) :
    conjVec q (g • x) = ((g⁻¹ : Circle) : ℂ) • conjVec q x := by
  change conjEuclidean (n + 1) (q (g • x)).vec = _
  rw [hq, ScalarSphere.vec_smul, map_smulₛₗ, Circle.coe_inv_eq_conj]
  rfl

/-- **The line bundle** `P ×_{S¹} ℂ` of a free circle space `P` with an equivariant map
`q : P → S(ℂⁿ⁺¹)`, with weight one on `ℂ`; the class of `(x, z)` is the vector `z conj q(x)` of
`ℂⁿ⁺¹`. For `P = S(ℂⁿ⁺¹) × X` with the diagonal action this is `S²ⁿ⁺¹ ×_{S¹} ℂ`, pulled back to
`S²ⁿ⁺¹ ×_{S¹} X`. -/
def sphereLine : ComplexProjectionBundle B (EuclideanSpace ℂ (Fin (n + 1))) :=
  orbitLine hp (conjVec q) (norm_conjVec q) fun g x ↦ ⟨g⁻¹, conjVec_smul q hq g x⟩

theorem hasRank_sphereLine : (sphereLine hp q hq).HasRank 1 := hasRank_orbitLine _ _ _ _

/-- The total space of the line bundle is the orbit space of the diagonal action on `P × ℂ`. -/
theorem isOrbitMap_sphereLine : IsOrbitSpaceMap Circle (orbitLineMap hp (conjVec q)
    (norm_conjVec q) fun g x ↦ ⟨g⁻¹, conjVec_smul q hq g x⟩) :=
  isOrbitMap_orbitLineMap _ _ _ _ (conjVec_smul q hq)

/-- **The first Chern class of** `P ×_{S¹} ℂ` is the class of the circle space `P`. -/
theorem chernClass_sphereLine (K : Type) [CommRing K] :
    (hasRank_sphereLine hp q hq).chernClass K 1 =
      circleOrbitClass K hp ((ScalarSphere.toJoin n).comp q) fun g x ↦
        (congrArg _ (hq g x)).trans (ScalarSphere.toJoin_smul n g _) :=
  chernClass_orbitLine_inv _ _ _ _ _ _ K (conjVec_smul q hq)

end Sphere

/-! ### The tautological line bundle -/

section Taut

variable {X : Type} [TopologicalSpace X] (E : ComplexProjectionBundle X V)

/-- The tautological line bundle over `P(E)`, whose fibre over a line is the line. -/
def tautLine : ComplexProjectionBundle E.Projective V :=
  orbitLine E.isOrbitMap_line ⟨Sph.vec, Sph.continuous_vec⟩ Sph.norm_vec fun g _ ↦ ⟨g, rfl⟩

theorem hasRank_tautLine : E.tautLine.HasRank 1 := hasRank_orbitLine _ _ _ _

/-- The first Chern class of the tautological line bundle over `P(E)` is `-x`. -/
theorem chernClass_tautLine [FiniteDimensional ℂ V] (K : Type) [CommRing K] :
    E.hasRank_tautLine.chernClass K 1 = -E.taut K :=
  chernClass_orbitLine _ _ _ _ _ _ K fun _ _ ↦ rfl

end Taut

end TopComb.ComplexProjectionBundle
