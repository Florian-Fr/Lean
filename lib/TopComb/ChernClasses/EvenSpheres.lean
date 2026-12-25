module

public import TopComb.ChernClasses.KTheoryBundles
public import TopComb.ChernClasses.LineBundles
public import TopComb.Cech.OrientationCovering
public import TopComb.KTheory.ComplexProjective
public import TopComb.KTheory.EquivariantPairs.CollapseExactness
public import TopComb.KTheory.HopfInvariant.BottClasses
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Complex vector bundles over even spheres

Let `V` be a complex vector space of dimension `m ≥ 1` and `S^V` its one-point compactification, a
sphere of dimension `2m`. The power sum `s_m(E) ∈ H^{2m}(S^V; R)`, `R` a field of characteristic
zero, of a complex vector bundle `E` over `S^V` determines the class of `E` in `K(S^V)` up to the
rank: if it vanishes, then `E` is stably trivial.

The elements of `K(S^V)` of rank zero are the integral multiples of the Bott class, and it remains
to see that `s_m` is not zero on all of them. Let `L` be the tautological line bundle on `ℂP^m`. The
element `(L - 1)^m` restricts to zero on the hyperplane `ℂP^{m-1}`, and it is therefore the pullback
of an element of `K(S^V)` along the map `ℂP^m → S^V` which collapses the hyperplane. Its power sum
is `s_m((L - 1)^m) = ∑_j (-1)^{m-j} binom(m, j) (j c_1(L))^m = m! c_1(L)^m`, which is not zero.

* `KTheory.exists_pull_eq_of_collapse`: the exact sequence of a collapse for K-theory;
* `KTheory.evenClass_kPowerSum_sub_one_pow`: `s_m((L - 1)^m) = m! c_1(L)^m` for a line bundle `L`;
* `KTheory.kPowerSum_sphereBottK_ne_zero`: **the power sum of the Bott class is not zero**;
* `ComplexProjectionBundle.stably_trivial_of_powerSum_eq_zero`: **a bundle over `S^V` with
  `s_m(E) = 0` is stably trivial**; `ComplexProjectionBundle.stably_trivial_of_sphere` is the
  statement for the unit sphere of `ℝ^{2m+1}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function Matrix Metric Module Topology
open scoped OnePoint

namespace TopComb

namespace KTheory

open BurnsideRing ComplexProjectionBundle

/-! ### The exact sequence of a collapse -/

/-- A space with the action of the group with one element. -/
abbrev UnitAction (Y : Type) : Type := TrivialGSpace OneElementGroup Y

/-- **Exactness for a collapse**: let `q : X → Y` collapse the closed subspace `A` of the compact
Hausdorff space `X` to the point `y₀`. An element of `K(X)` that restricts to zero on `A` is the
pullback of an element of `K(Y)` of rank zero at `y₀`. -/
theorem exists_pull_eq_of_collapse {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace A] [CompactSpace X] [T2Space X] [CompactSpace Y]
    [Nonempty A] {i : C(A, X)} (hi : IsClosedEmbedding i) {q : C(X, Y)} {y₀ : Y}
    (hq : IsCollapse q (Set.range i) y₀) {x : K X} (hx : pull i x = 0) :
    ∃ y : K Y, pull q y = x ∧ K.rankAt y₀ y = 0 := by
  let i' : UnitAction A →[OneElementGroup] UnitAction X := ⟨i, fun _ _ ↦ rfl⟩
  let q' : UnitAction X →[OneElementGroup] UnitAction Y := ⟨q, fun _ _ ↦ rfl⟩
  have hi' : IsClosedEmbedding i' := hi
  have hq' : IsCollapse q' (Set.range i') y₀ := hq
  have hqc : Continuous q' := q.continuous
  have : Nonempty (UnitAction A) := ‹Nonempty A›
  have : ContinuousConstSMul OneElementGroup (UnitAction X) := ⟨fun _ ↦ continuous_id⟩
  let e := unitKEquiv OneElementGroup (UnitAction X)
  have h : pullContinuousK i' hi'.continuous (e.symm x) = 0 :=
    (unitKEquiv OneElementGroup (UnitAction A)).injective
      ((unitKEquiv_pull i' hi'.continuous _).trans
        ((congrArg (pull i) (e.apply_symm_apply x)).trans (hx.trans (map_zero _).symm)))
  obtain ⟨y, hy, -⟩ := exists_pull_collapse_eq.{0, 0, 0, 0, 0} hi' hq' h
  have h₁ : pull q (unitKEquiv OneElementGroup (UnitAction Y) y) = x :=
    (unitKEquiv_pull q' hqc y).symm.trans ((congrArg e hy).trans (e.apply_symm_apply x))
  obtain ⟨z, h₂⟩ : ∃ z : K Y, pull q z = x := ⟨_, h₁⟩
  refine ⟨z, h₂, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  rw [← hq.map_eq (i a) ⟨a, rfl⟩, ← K.rankAt_pull, h₂, ← K.rankAt_pull, hx, map_zero]

/-! ### Powers of a line bundle -/

section Lines

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] (R : Type) [CommRing R] {N : ℕ}
  {L : Proj X N} (hL : L.toBundle.HasRank 1)

omit [ConnectedSpace X] in
/-- The powers of the class of a line bundle are classes of line bundles, with first Chern class
`j c_1(L)`. -/
theorem exists_line_pow (j : ℕ) : ∃ (M : ℕ) (P : Proj X M) (h : P.toBundle.HasRank 1),
    P.toK = L.toK ^ j ∧ h.evenChern R 1 = j * hL.evenChern R 1 := by
  induction j with
  | zero =>
    have h : (Proj.one X 1).toBundle.HasRank 1 := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_one]
    refine ⟨1, Proj.one X 1, h, by rw [Proj.toK_one, Nat.cast_one, pow_zero], ?_⟩
    rw [HasRank.evenChern, h.chernClass_of_trivialization R
      (FiberMap.toTrivial _ (.const X (.id ℂ _)) fun _ _ _ h ↦ h)
        (finrank_euclideanSpace_fin (𝕜 := ℂ)) one_ne_zero, map_zero, Nat.cast_zero, zero_mul]
  | succ j ih =>
    obtain ⟨M, P, h, h₁, h₂⟩ := ih
    have h' : (P.kron L).toBundle.HasRank 1 := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_kron, ← Proj.finrank_fiber_toBundle,
        ← Proj.finrank_fiber_toBundle, h x, hL x]
    refine ⟨_, P.kron L, h', by rw [Proj.toK_kron, h₁, pow_succ], ?_⟩
    rw [HasRank.evenChern, (P.kronTwisting L).chernClass_one_eq hL R h h', map_add]
    change h.evenChern R 1 + hL.evenChern R 1 = _
    rw [h₂, Nat.cast_succ, add_mul, one_mul]

/-- **The power sum of `(L - 1)^m`** for a line bundle `L`: `s_m((L - 1)^m) = m! c_1(L)^m`. -/
theorem evenClass_kPowerSum_sub_one_pow {m : ℕ} (hm : 0 < m) :
    evenClass (even_two_mul m) (kPowerSum X R hm ((L.toK - 1) ^ m)) =
      (m.factorial : EvenCohomology R (TopCat.of X)) * hL.evenChern R 1 ^ m := by
  have h (j : ℕ) : evenClass (even_two_mul m) (kPowerSum X R hm (L.toK ^ j)) =
      (j : EvenCohomology R (TopCat.of X)) ^ m * hL.evenChern R 1 ^ m := by
    obtain ⟨M, P, h, h₁, h₂⟩ := exists_line_pow R hL j
    rw [← h₁, kPowerSum_toK R hm P h, h.evenClass_powerSum R, h.evenPowerSum_of_line R, h₂,
      mul_pow]
  have h' := congrFun (fwdDiff_iter_eq_factorial (R := EvenCohomology R (TopCat.of X)) (n := m)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h'
  have h₃ : (L.toK - 1) ^ m =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - j) * m.choose j) • L.toK ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h₃, map_sum, map_sum, show (m.factorial : EvenCohomology R (TopCat.of X)) = _ from h'.symm,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, h, zero_add, nsmul_one, smul_mul_assoc]

end Lines

/-! ### The projective space and its top cell -/

section Projective

open TauCeti.ComplexProjectiveSpace

variable (k : ℕ)

/-- The bundle of a family of projections onto lines has rank one. -/
theorem hasRank_of_isLine {X : Type} [TopologicalSpace X] {N : ℕ} {P : Proj X N}
    (hP : P.IsLine) : P.toBundle.HasRank 1 := fun x ↦ by
  obtain ⟨w, hw, h⟩ := hP x
  have h₁ : P.toBundle.fiber x = Submodule.span ℂ {WithLp.toLp 2 w} := by
    ext v
    rw [Proj.mem_fiber_toBundle, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨star w ⬝ᵥ WithLp.ofLp v, WithLp.ofLp_injective 2 ?_⟩
      refine Eq.trans ?_ (congrArg WithLp.ofLp hv)
      rw [ofLp_matrixOp, h, rankOne_mulVec]
      rfl
    · rintro ⟨c, rfl⟩
      refine WithLp.ofLp_injective 2 ?_
      rw [ofLp_matrixOp, h]
      change rankOne w *ᵥ (c • w) = c • w
      rw [Matrix.mulVec_smul, rankOne_mulVec_self hw]
  rw [h₁, finrank_span_singleton]
  intro h0
  rw [show w = 0 from congrArg WithLp.ofLp h0, zero_dotProduct] at hw
  exact zero_ne_one hw

theorem hasRank_cpLine : (cpLine k).toBundle.HasRank 1 := hasRank_of_isLine fun x ↦ by
  obtain ⟨z, rfl⟩ := mk_surjective k x
  exact ⟨_, dotProduct_star_of_mem_sphere z, cpLine_mk k z⟩

/-- The unit vectors of `ℂ^{k+1}` as points of the metric sphere. -/
def modelToSphere : C((modelBundle (k + 1)).Sph, sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
  ⟨fun z ↦ ⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩, Sph.continuous_vec.subtype_mk _⟩

theorem modelToSphere_smul (g : Circle) (z : (modelBundle (k + 1)).Sph) :
    modelToSphere k (g • z) =
      (⟨(g : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe g)⟩ : sphere (0 : ℂ) 1) •
        modelToSphere k z := Subtype.ext (Sph.vec_smul g z)

/-- The map from the projective bundle of `ℂ^{k+1}` over a point to the projective space. -/
def modelToCP : C((modelBundle (k + 1)).Projective, TauCeti.ComplexProjectiveSpace k) :=
  (modelBundle (k + 1)).isOrbitMap_line.lift
    ((⟨mk k, continuous_mk k⟩ : C(_, TauCeti.ComplexProjectiveSpace k)).comp (modelToSphere k))
      fun g z ↦ (congrArg (mk k) (modelToSphere_smul k g z)).trans (mk_smul k _ _)

theorem modelToCP_line (z : (modelBundle (k + 1)).Sph) :
    modelToCP k ((modelBundle (k + 1)).line z) = mk k (modelToSphere k z) :=
  (modelBundle (k + 1)).isOrbitMap_line.lift_apply _ _ z

/-- The tautological line bundle over the projective bundle is the pullback of the one over the
projective space. -/
def tautToCpLine : FiberMap (modelToCP k) (modelBundle (k + 1)).tautLine (cpLine k).toBundle where
  op := .const _ (.id ℂ _)
  mem y v hv := by
    obtain ⟨z, rfl⟩ := (modelBundle (k + 1)).isOrbitMap_line.surjective y
    obtain ⟨c, rfl⟩ := (mem_orbitLine _ _ _ _).1 hv
    refine (Proj.mem_fiber_toBundle _).2 (WithLp.ofLp_injective 2 ?_)
    rw [modelToCP_line, cpLine_mk]
    change rankOne (WithLp.ofLp (modelToSphere k z).1) *ᵥ
      (c • WithLp.ofLp (modelToSphere k z).1) = c • WithLp.ofLp (modelToSphere k z).1
    rw [Matrix.mulVec_smul, rankOne_mulVec_self (dotProduct_star_of_mem_sphere _)]
  inj _ _ _ h := h

variable (R : Type) [CommRing R]

/-- The multiples of the power `c_1(L)^k` of the first Chern class of the tautological bundle over
`ℂP^k` are not zero. -/
theorem smul_evenChern_cpLine_pow_ne_zero {a : R} (ha : a ≠ 0) :
    a • (hasRank_cpLine k).evenChern R 1 ^ k ≠ 0 := by
  intro h
  have h₁ : evenMap (TopCat.ofHom (modelToCP k)) ((hasRank_cpLine k).evenChern R 1) =
      -evenClass even_two ((modelBundle (k + 1)).taut R) := by
    refine (evenMap_evenClass _ _ _).trans ?_
    rw [← (tautToCpLine k).chernClass_eq R (hasRank_tautLine _) (hasRank_cpLine k) 1,
      chernClass_tautLine, map_neg]
  have h₂ := congrArg (evenMap (TopCat.ofHom (modelToCP k))) h
  rw [map_smul, map_pow, h₁, map_zero, neg_pow, ← mul_smul_comm] at h₂
  have h₃ : a • evenClass even_two ((modelBundle (k + 1)).taut R) ^ k = 0 := by
    have h₄ := congrArg ((-1) ^ k * ·) h₂
    simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_zero] using h₄
  have h₄ := congrArg (fun y ↦ EvenCohomology.val y (2 * k)) h₃
  simp only [EvenCohomology.val_smul, map_pow, val_evenClass, ← cohomologyOf_degreePow, map_zero]
    at h₄
  rw [← map_smul, cohomologyOf_apply_same] at h₄
  exact ha ((bijective_smul_modelTaut k R le_rfl).1 (h₄.trans (zero_smul R _).symm))

theorem injective_cpHyperplane : Injective (cpHyperplane k) := by
  intro x y h
  obtain ⟨w, rfl⟩ := mk_surjective k x
  obtain ⟨w', rfl⟩ := mk_surjective k y
  rw [cpHyperplane_mk, cpHyperplane_mk, mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  refine (mk_eq_mk_iff k _ _).2 ⟨c, Subtype.ext ?_⟩
  exact (snocE_eq_smul (congrArg Subtype.val hc).symm).1.symm

/-- The hyperplane is the complement of the affine chart. -/
theorem range_cpHyperplane : Set.range (cpHyperplane k) = (affineOpen (Fin.last (k + 1)))ᶜ := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective (k + 1) x
  rw [Set.mem_compl_iff, mk_mem_affineOpen_iff, not_not]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := mk_surjective k y
    rw [cpHyperplane_mk, mk_eq_mk_iff] at hy
    obtain ⟨c, hc⟩ := hy
    have h := congrArg (fun v ↦ v.1 (Fin.last (k + 1))) hc
    have h₁ : (c : ℂ) * z.1 (Fin.last (k + 1)) = 0 :=
      h.trans (snocE_last w.1 0)
    exact (mul_eq_zero.1 h₁).resolve_left (ne_zero_of_mem_unit_sphere c)
  · intro h
    have h₁ : snocE (initE z.1) 0 = z.1 := by
      have := snocE_initE z.1
      rwa [show WithLp.ofLp z.1 (Fin.last (k + 1)) = 0 from h] at this
    have h₂ : ‖initE z.1‖ = 1 := by
      have h₃ := norm_snocE_sq (initE z.1) 0
      rw [h₁, norm_eq_of_mem_sphere z, norm_zero] at h₃
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h₃.symm)
    refine ⟨mk k ⟨initE z.1, mem_sphere_zero_iff_norm.2 h₂⟩, ?_⟩
    rw [cpHyperplane_mk]
    exact congrArg _ (Subtype.ext h₁)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (hV : finrank ℂ V = k + 1)

/-- The affine chart of `ℂP^{k+1}`, as a map of a vector space `V` of dimension `k + 1`. -/
def cellMap : V → TauCeti.ComplexProjectiveSpace (k + 1) :=
  affineParam (Fin.last (k + 1)) ∘ (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℂ)
    (hV.trans (finrank_fin_fun ℂ).symm) : V ≃L[ℂ] (Fin (k + 1) → ℂ))

theorem isOpenEmbedding_cellMap : IsOpenEmbedding (cellMap k hV) := by
  have h := (affineChart (Fin.last (k + 1))).symm.isOpenEmbedding (affineChart_target _)
  rw [show ⇑(affineChart (Fin.last (k + 1))).symm = affineParam (Fin.last (k + 1)) from
    funext (affineChart_symm_apply _)] at h
  exact h.comp (ContinuousLinearEquiv.toHomeomorph (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℂ)
    (hV.trans (finrank_fin_fun ℂ).symm))).isOpenEmbedding

theorem range_cellMap : Set.range (cellMap k hV) = affineOpen (Fin.last (k + 1)) := by
  rw [cellMap, Set.range_comp, (ContinuousLinearEquiv.surjective _).range_eq, Set.image_univ]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have h := (affineChart (Fin.last (k + 1))).map_target
      (show z ∈ (affineChart (Fin.last (k + 1))).target by rw [affineChart_target]; trivial)
    rwa [affineChart_source, affineChart_symm_apply] at h
  · exact fun hx ↦ ⟨_, affineParam_ratio _ hx⟩

/-- The map `ℂP^{k+1} → S^V` that collapses the hyperplane. -/
def cellCollapse : C(TauCeti.ComplexProjectiveSpace (k + 1), OnePoint V) :=
  ⟨Cech.openCollapse (cellMap k hV), Cech.continuous_openCollapse (isOpenEmbedding_cellMap k hV)⟩

theorem isCollapse_cellCollapse :
    IsCollapse (cellCollapse k hV) (Set.range (cpHyperplane k)) (∞ : OnePoint V) := by
  have hj := (isOpenEmbedding_cellMap k hV).injective
  have h₀ : Set.range (cpHyperplane k) = (Set.range (cellMap k hV))ᶜ := by
    rw [range_cpHyperplane, range_cellMap]
  have hn (x) (hx : x ∉ Set.range (cellMap k hV)) : cellCollapse k hV x = ∞ :=
    Cech.openCollapse_of_notMem hx
  have hc (v : V) : cellCollapse k hV (cellMap k hV v) = v := Cech.openCollapse_apply hj v
  have hs : Surjective (cellCollapse k hV) := fun y ↦ by
    induction y using OnePoint.rec with
    | infty => exact ⟨cpHyperplane k (Classical.arbitrary _),
        hn _ (h₀ ▸ Set.mem_range_self _ : _ ∈ (Set.range (cellMap k hV))ᶜ)⟩
    | coe v => exact ⟨_, hc v⟩
  have hd (p p') (h : cellCollapse k hV p = cellCollapse k hV p')
      (hp : p ∈ Set.range (cellMap k hV)) : p = p' := by
    obtain ⟨v, rfl⟩ := hp
    by_cases hp' : p' ∈ Set.range (cellMap k hV)
    · obtain ⟨v', rfl⟩ := hp'
      rw [hc, hc, OnePoint.coe_eq_coe] at h
      rw [h]
    · rw [hc, hn _ hp'] at h
      exact absurd h (OnePoint.coe_ne_infty v)
  refine ⟨(cellCollapse k hV).continuous.isClosedMap.isQuotientMap (cellCollapse k hV).continuous
    hs, fun p hp ↦ hn p (h₀ ▸ hp : p ∈ (Set.range (cellMap k hV))ᶜ), fun p p' h ↦ ?_⟩
  rw [h₀]
  by_cases hp : p ∈ Set.range (cellMap k hV)
  · exact .inl (hd p p' h hp)
  · by_cases hp' : p' ∈ Set.range (cellMap k hV)
    · exact .inl (hd p' p h.symm hp').symm
    · exact .inr ⟨hp, hp'⟩

end Projective

/-! ### The Bott class -/

section Bott

variable (R : Type) [Field R] [CharZero R] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The sphere `S^V` of a complex vector space `V ≠ 0` is connected. -/
theorem connectedSpace_onePoint [Nontrivial V] : ConnectedSpace (OnePoint V) := by
  have : NormedSpace ℝ V := NormedSpace.complexToReal
  have : NoncompactSpace V := NormedSpace.noncompactSpace ℝ V
  infer_instance

/-- **The power sum of the Bott class** in `H^{2m}(S^V; R)`, `m = dim V ≥ 1`, is not zero for a
field `R` of characteristic zero. -/
theorem kPowerSum_sphereBottK_ne_zero [ConnectedSpace (OnePoint V)] {m : ℕ} (hm : 0 < m)
    (hV : finrank ℂ V = m) : kPowerSum (OnePoint V) R hm (sphereBottK V) ≠ 0 := by
  intro h0
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hi : IsClosedEmbedding (cpHyperplane k) :=
    (cpHyperplane k).continuous.isClosedEmbedding (injective_cpHyperplane k)
  have hx : pull (cpHyperplane k) (((cpLine (k + 1)).toK - 1) ^ (k + 1)) = 0 := by
    rw [map_pow]
    exact (congrArg (· ^ (k + 1)) (pull_cpHyperplane_cpY k)).trans (cpY_pow_eq_zero k)
  obtain ⟨y, hy, hr⟩ := exists_pull_eq_of_collapse hi (isCollapse_cellCollapse k hV) hx
  obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK hr
  have h₁ : kPowerSum _ R hm (((cpLine (k + 1)).toK - 1) ^ (k + 1)) = 0 := by
    rw [← hy, kPowerSum_pull, map_zsmul, h0, smul_zero, map_zero]
  have h₂ := evenClass_kPowerSum_sub_one_pow R (hasRank_cpLine (k + 1)) hm
  rw [h₁, map_zero] at h₂
  refine smul_evenChern_cpLine_pow_ne_zero (k + 1) R
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + 1))) ?_
  rw [Algebra.smul_def, map_natCast]
  exact h₂.symm

/-- An element of `K(S^V)` of rank zero is determined by its power sum `s_m`, `m = dim V ≥ 1`. -/
theorem eq_zero_of_kPowerSum_eq_zero [ConnectedSpace (OnePoint V)] {m : ℕ} (hm : 0 < m)
    (hV : finrank ℂ V = m) {x : K (OnePoint V)} (hx : K.rankAt (∞ : OnePoint V) x = 0)
    (h : kPowerSum (OnePoint V) R hm x = 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK hx
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul R, smul_eq_zero] at h
  rw [Int.cast_eq_zero.1 (h.resolve_right (kPowerSum_sphereBottK_ne_zero R hm hV)), zero_smul]

end Bott

end KTheory

namespace ComplexProjectionBundle

open KTheory

variable (R : Type) [Field R] [CharZero R] {V W : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {r : ℕ}

/-- **Complex vector bundles over even spheres.** Let `X` be homeomorphic to the one-point
compactification `S^V` of a complex vector space of dimension `m ≥ 1`, a sphere of dimension `2m`,
and let `E` be a complex vector bundle of rank `r` over `X`. If the power sum `s_m(E)` vanishes in
`H^{2m}(X; R)`, `R` a field of characteristic zero, then `E` is stably trivial: `E ⊕ ℂ^n` is
isomorphic to the trivial bundle `ℂ^{r+n}` for some `n`. -/
theorem stably_trivial_of_homeomorph {X : Type} [TopologicalSpace X] (e : X ≃ₜ OnePoint V)
    {E : ComplexProjectionBundle X W} (hr : E.HasRank r) {m : ℕ} (hm : 0 < m)
    (hV : finrank ℂ V = m) (h : hr.powerSum R m = 0) : ∃ n : ℕ, Nonempty (FiberMap (.id X)
      (E.sum (trivial X (EuclideanSpace ℂ (Fin n))))
        (trivial X (EuclideanSpace ℂ (Fin (r + n))))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (hV ▸ hm)
  have : ConnectedSpace (OnePoint V) := connectedSpace_onePoint
  have : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  have : CompactSpace X := e.symm.compactSpace
  have : T2Space X := e.symm.t2Space
  let b := stdOrthonormalBasis ℂ W
  let g : C(X, OnePoint V) := ⟨e, e.continuous⟩
  let g' : C(OnePoint V, X) := ⟨e.symm, e.symm.continuous⟩
  have h₁ : kPowerSum X R hm ((E.toProj b).toK - r) = 0 := by
    rw [map_sub, kPowerSum_natCast, sub_zero, kPowerSum_toK R hm _ (hr.toProj b)]
    have h₂ := (E.toProjMap b).powerSum_eq R hr (hr.toProj b) m
    rw [h] at h₂
    exact (h₂.trans (cohomologyMap_id _ _)).symm
  have h₃ : pull g' ((E.toProj b).toK - r) = 0 := by
    refine eq_zero_of_kPowerSum_eq_zero R hm hV ?_ ?_
    · rw [K.rankAt_pull, map_sub, K.rankAt_toK, map_natCast, ← Proj.finrank_fiber_toBundle,
        hr.toProj b, sub_self]
    · rw [kPowerSum_pull, h₁, map_zero]
  refine E.exists_stable_trivialization b (sub_eq_zero.1 ?_)
  have h₄ := congrArg (pull g) h₃
  rwa [← RingHom.comp_apply, ← pull_comp, show g'.comp g = .id X from
    ContinuousMap.ext e.symm_apply_apply, pull_id, map_zero] at h₄

/-- **Complex vector bundles over `S^V`**: a complex vector bundle `E` over the one-point
compactification of a complex vector space of dimension `m ≥ 1` with `s_m(E) = 0` in
`H^{2m}(S^V; R)`, `R` a field of characteristic zero, is stably trivial. -/
theorem stably_trivial_of_powerSum_eq_zero {E : ComplexProjectionBundle (OnePoint V) W}
    (hr : E.HasRank r) {m : ℕ} (hm : 0 < m) (hV : finrank ℂ V = m) (h : hr.powerSum R m = 0) :
    ∃ n : ℕ, Nonempty (FiberMap (.id _)
      (E.sum (trivial (OnePoint V) (EuclideanSpace ℂ (Fin n))))
        (trivial (OnePoint V) (EuclideanSpace ℂ (Fin (r + n))))) :=
  stably_trivial_of_homeomorph R (.refl _) hr hm hV h

/-- **Complex vector bundles over the unit sphere** `S^{2m}` of `ℝ^{2m+1}`, `m ≥ 1`: if
`s_m(E) = 0` in `H^{2m}(S^{2m}; R)`, `R` a field of characteristic zero, then `E` is stably
trivial. -/
theorem stably_trivial_of_sphere {ι : Type} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (hι : Fintype.card ι = 2 * m + 1)
    {E : ComplexProjectionBundle (sphere (0 : EuclideanSpace ℝ ι) 1) W} (hr : E.HasRank r)
    (h : hr.powerSum R m = 0) : ∃ n : ℕ, Nonempty (FiberMap (.id _)
      (E.sum (trivial (sphere (0 : EuclideanSpace ℝ ι) 1) (EuclideanSpace ℂ (Fin n))))
        (trivial (sphere (0 : EuclideanSpace ℝ ι) 1) (EuclideanSpace ℂ (Fin (r + n))))) := by
  have h₁ : finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := finrank_euclideanSpace_fin
  have h₂ : finrank ℝ (EuclideanSpace ℂ (Fin m)) + 1 = Fintype.card ι := by
    rw [finrank_real_of_complex, h₁, hι]
  exact stably_trivial_of_homeomorph R (onePointEquivSphereOfFinrankEq h₂).symm hr hm h₁ h

end ComplexProjectionBundle

end TopComb
