module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TopComb.KTheory.HopfInvariant.SphereProductActions
public import TopComb.SemifreeCorollaries.RotationReduction

@[expose] public section

/-!
# Families of rotations over `S⁵`

* `TopComb.SemifreeCorollaries.sphereDegree_comp_prodMk`: for a map `h : Sⁿ × Sⁿ → Sⁿ`, the degree
  of `x ↦ h(f(x), g(x))` is `d₁ deg f + d₂ deg g`, where `d₁` and `d₂` are the degrees of `h` on the
  axes;
* `TopComb.SemifreeCorollaries.stablyConstant_of_isometries`: a continuous family over `S⁵` of
  isometries with determinant one of a Euclidean space of dimension at least six is stably constant;
* `TopComb.SemifreeCorollaries.nullhomotopic_specialOrthogonal`: `π₅(SO(N)) = 0` for `N ≥ 7`.

**Proof.** Let `f : S⁵ → SO(6)`. The degree `d` of `x ↦ f(x) e` is even, since `(x, y) ↦ f(x) y` has
the degrees `d` and `1` on the axes and there are no maps `S⁵ × S⁵ → S⁵` with two odd degrees. The
products of two reflections `T(y) = r_y r_e` define a map `S⁵ → SO(6)` whose orbit map
`y ↦ T(y) e = r_y(-e)` has degree two. So, for a map `φ` of degree `-d/2`, the orbit map of
`T(φ(x)) f(x)` is null-homotopic, and this family is homotopic to a family in `SO(5)`. The families
`T(φ(x))` and the families in `SO(5)` are stably constant.
-/

noncomputable section

open Set Topology Function Module
open Metric (sphere)
open scoped unitInterval Matrix

namespace TopComb.SemifreeCorollaries

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-! ### Degrees -/

/-- **The degree of a composition with a map `Sⁿ × Sⁿ → Sⁿ`**, `n ≥ 2`. -/
theorem sphereDegree_comp_prodMk {n : ℕ} (hn : 2 ≤ n) (h : C(𝕊 n × 𝕊 n, 𝕊 n)) (s : 𝕊 n)
    (f g : C(𝕊 n, 𝕊 n)) : (h.comp (f.prodMk g)).sphereDegree =
      (h.comp ((ContinuousMap.id _).prodMk (.const _ s))).sphereDegree * f.sphereDegree +
        (h.comp ((ContinuousMap.const _ s).prodMk (.id _))).sphereDegree * g.sphereDegree := by
  obtain ⟨u, hu⟩ : ∃ u : Cech.CohomologyGroup ℤ (𝕊 n) n, u ≠ 0 := by
    obtain ⟨e⟩ := Cech.isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1)))
      (m := n) (by omega) (by simp) n
    refine ⟨e.symm fun _ => 1, fun h0 => ?_⟩
    have h1 := congrFun ((e.symm.map_eq_zero_iff).1 h0) ⟨0, by simp [show n ≠ 0 by omega]⟩
    exact one_ne_zero h1
  have h1 := KTheory.groupMap_eq_sphereDegree_smul hn (h.comp (f.prodMk g)) u
  rw [show Cech.groupMap (h.comp (f.prodMk g)).continuous n u =
      Cech.groupMap (f.prodMk g).continuous n (Cech.groupMap h.continuous n u) from
        Cech.groupMap_comp (f.prodMk g).continuous h.continuous _ u,
    KTheory.groupMap_sphereProduct hn h s u, map_add, map_zsmul, map_zsmul] at h1
  have h2 := (Cech.groupMap_comp (f.prodMk g).continuous continuous_fst f.continuous u).symm.trans
    (KTheory.groupMap_eq_sphereDegree_smul hn f u)
  have h3 := (Cech.groupMap_comp (f.prodMk g).continuous continuous_snd g.continuous u).symm.trans
    (KTheory.groupMap_eq_sphereDegree_smul hn g u)
  rw [h2, h3, smul_smul, smul_smul] at h1
  have h4 := (sub_zsmul u _ _).trans
    ((sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 ((add_zsmul u _ _).trans h1)))
  exact (sub_eq_zero.1 ((KTheory.eq_zero_or_eq_zero_of_zsmul_sphere (by omega) h4).resolve_right
    hu)).symm

/-- A continuous family of isometries of `V` over `X` gives a map `X × S(V) → S(V)`. -/
def familyMap {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : X → V ≃ₗᵢ[ℝ] V) (hF : IsContinuousFamily fun x => (F x).toLinearEquiv) :
    C(X × sphere (0 : V) 1, sphere (0 : V) 1) where
  toFun p := ⟨F p.1 p.2, by
    rw [mem_sphere_zero_iff_norm, (F p.1).norm_map, mem_sphere_zero_iff_norm.1 p.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (hF.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- The products of two reflections `r_y r_e`. -/
def twoReflections (e y : 𝕊 5) :
    EuclideanSpace ℝ (Fin (5 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5 + 1)) :=
  (hyperReflection (e : EuclideanSpace ℝ (Fin (5 + 1)))).trans (hyperReflection y)

theorem coe_sphere_ne_zero {V : Type} [NormedAddCommGroup V] (y : sphere (0 : V) 1) :
    (y : V) ≠ 0 := ne_zero_of_mem_unit_sphere y

theorem isContinuousFamily_hyperReflection :
    IsContinuousFamily fun y : 𝕊 5 => (hyperReflection
      (y : EuclideanSpace ℝ (Fin (5 + 1)))).toLinearEquiv :=
  continuous_hyperReflection (continuous_subtype_val.comp continuous_fst) continuous_snd
    fun _ => coe_sphere_ne_zero _

theorem isContinuousFamily_twoReflections (e : 𝕊 5) :
    IsContinuousFamily fun y => (twoReflections e y).toLinearEquiv :=
  (isContinuousFamily_const (hyperReflection
    (e : EuclideanSpace ℝ (Fin (5 + 1)))).toLinearEquiv).trans isContinuousFamily_hyperReflection

/-- **The orbit map of `y ↦ r_y r_e` has degree two.** -/
theorem sphereDegree_twoReflections (e : 𝕊 5) :
    ((familyMap _ (isContinuousFamily_twoReflections e)).comp
      ((ContinuousMap.id _).prodMk (.const _ e))).sphereDegree = 2 := by
  let h := familyMap _ isContinuousFamily_hyperReflection
  have h1 := sphereDegree_comp_prodMk (n := 5) (by norm_num) h (-e) (.id _) (.id _)
  have h2 : h.comp ((ContinuousMap.id (𝕊 5)).prodMk (.id _)) =
      ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin (5 + 1))) :=
    ContinuousMap.ext fun y => Subtype.ext (by
      rw [ContinuousMap.sphereAntipodal_apply]
      exact hyperReflection_self _)
  have h3 : (h.comp ((ContinuousMap.const _ (-e)).prodMk (.id _))).sphereDegree = -1 := by
    rw [← ContinuousMap.sphereDegree_reflection (coe_sphere_ne_zero (-e))]
    refine congrArg _ (ContinuousMap.ext fun y => Subtype.ext ?_)
    change hyperReflection _ _ = _
    unfold hyperReflection
    exact (LinearIsometry.coe_unitSphereMap_apply
      ((ℝ ∙ ((-e : 𝕊 5) : EuclideanSpace ℝ (Fin (5 + 1))))ᗮ.reflection.toLinearIsometry) y).symm
  rw [h2, h3, ContinuousMap.sphereDegree_sphereAntipodal, ContinuousMap.sphereDegree_id,
    finrank_euclideanSpace_fin] at h1
  have h4 : (familyMap _ (isContinuousFamily_twoReflections e)).comp
      ((ContinuousMap.id _).prodMk (.const _ e)) =
        h.comp ((ContinuousMap.id _).prodMk (.const _ (-e))) :=
    ContinuousMap.ext fun y => Subtype.ext (congrArg (hyperReflection _) (hyperReflection_self _))
  rw [h4]
  norm_num at h1
  linarith

/-- **The orbit maps of families of isometries of `ℝ⁶` over `S⁵` have even degrees.** -/
theorem even_sphereDegree_orbit {f : 𝕊 5 →
      EuclideanSpace ℝ (Fin (5 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5 + 1))}
    (hf : IsContinuousFamily fun x => (f x).toLinearEquiv) (e : 𝕊 5) :
    Even ((familyMap f hf).comp ((ContinuousMap.id _).prodMk (.const _ e))).sphereDegree := by
  have h := KTheory.not_odd_sphereDegree (n := 5) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (familyMap f hf) e
  rw [← Int.not_odd_iff_even]
  refine fun h1 => h ⟨h1, ?_⟩
  have hi (y : 𝕊 5) : (f e).symm y ∈ 𝕊 5 := by
    rw [mem_sphere_zero_iff_norm, (f e).symm.norm_map, mem_sphere_zero_iff_norm.1 y.2]
  let s : 𝕊 5 ≃ₜ 𝕊 5 :=
    { toFun := fun y => familyMap f hf (e, y)
      invFun := fun y => ⟨(f e).symm y, hi y⟩
      left_inv := fun y => Subtype.ext ((f e).symm_apply_apply _)
      right_inv := fun y => Subtype.ext ((f e).apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := ((f e).symm.continuous.comp continuous_subtype_val).subtype_mk hi }
  have h2 : (familyMap f hf).comp ((ContinuousMap.const _ e).prodMk (.id _)) =
    ⟨s, s.continuous⟩ := rfl
  rw [h2]
  rcases s.sphereDegree_eq_one_or_neg_one with h3 | h3 <;> rw [h3] <;> decide

/-! ### Reduction of the dimension -/

/-- The reduction of the dimension for families whose orbit map is null-homotopic. -/
theorem stablyConstant_of_nullhomotopic {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
      finrank ℝ W = k → ∀ g : 𝕊 5 → W ≃ₗᵢ[ℝ] W, IsContinuousFamily (fun x => (g x).toLinearEquiv) →
        (∀ x, LinearMap.det (g x).toLinearEquiv.toLinearMap = 1) →
          StablyConstant fun x => (g x).toLinearEquiv)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = k + 1) {f : 𝕊 5 → V ≃ₗᵢ[ℝ] V}
    (hf : IsContinuousFamily fun x => (f x).toLinearEquiv)
    (hdet : ∀ x, LinearMap.det (f x).toLinearEquiv.toLinearMap = 1) (e : sphere (0 : V) 1)
    (h : ((familyMap f hf).comp ((ContinuousMap.id _).prodMk (.const _ e))).Nullhomotopic) :
    StablyConstant fun x => (f x).toLinearEquiv := by
  obtain ⟨c, hc⟩ := h
  have : PathConnectedSpace (sphere (0 : V) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, hV]
    exact_mod_cast (by omega : 1 < k + 1)
  obtain ⟨F⟩ := hc.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined c e))
  obtain ⟨f', hf', h1, h2, h3⟩ := exists_family_of_homotopy hf (e := (e : V))
    (a := fun p => (F (p.2, p.1) : V)) (by fun_prop) (fun p => mem_sphere_zero_iff_norm.1
      (F (p.2, p.1)).2) fun x => congrArg Subtype.val (F.apply_zero x)
  refine h3 (stablyConstant_of_fixed hf' (e := (e : V))
    (fun x => (h1 x).trans (congrArg Subtype.val (F.apply_one x))) fun g hg h4 =>
      ih _ ?_ g hg fun x => (h4 x).trans ((h2 x).trans (hdet x)))
  have h5 := (ℝ ∙ (e : V)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (coe_sphere_ne_zero e), hV] at h5
  omega

/-- The case of dimension six. -/
theorem stablyConstant_of_isometries_six {f : 𝕊 5 →
      EuclideanSpace ℝ (Fin (5 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5 + 1))}
    (hf : IsContinuousFamily fun x => (f x).toLinearEquiv)
    (hdet : ∀ x, LinearMap.det (f x).toLinearEquiv.toLinearMap = 1) :
    StablyConstant fun x => (f x).toLinearEquiv := by
  obtain ⟨e⟩ : Nonempty (𝕊 5) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨m, hm⟩ := even_sphereDegree_orbit hf e
  obtain ⟨φ, hφ⟩ := ContinuousMap.surjective_sphereDegree
    (E := EuclideanSpace ℝ (Fin (5 + 1))) (by simp) (-m)
  let T : 𝕊 5 → EuclideanSpace ℝ (Fin (5 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5 + 1)) :=
    fun x => twoReflections e (φ x)
  have hT : IsContinuousFamily fun x => (T x).toLinearEquiv :=
    (isContinuousFamily_twoReflections e).comp φ.continuous
  have hT1 : StablyConstant fun x => (T x).toLinearEquiv :=
    stablyConstant_hyperReflection (continuous_subtype_val.comp φ.continuous)
      (fun _ => coe_sphere_ne_zero _) _
  have hdetT (x) : LinearMap.det (T x).toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det ((hyperReflection _).toLinearEquiv.toLinearMap ∘ₗ
      (hyperReflection _).toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, det_hyperReflection (coe_sphere_ne_zero _),
      det_hyperReflection (coe_sphere_ne_zero _)]
    norm_num
  have hg : IsContinuousFamily fun x => ((f x).trans (T x)).toLinearEquiv := hf.trans hT
  have h1 : StablyConstant fun x => ((f x).trans (T x)).toLinearEquiv := by
    refine stablyConstant_of_nullhomotopic (k := 5) (by norm_num) (fun W _ _ _ hW g hg hd =>
      stablyConstant_of_rotation hW (fun w => hg.continuous.comp
        (continuous_id.prodMk continuous_const)) hd) (by simp) hg (fun x => ?_) e ?_
    · change LinearMap.det ((T x).toLinearEquiv.toLinearMap ∘ₗ
        (f x).toLinearEquiv.toLinearMap) = 1
      rw [LinearMap.det_comp, hdetT, hdet, one_mul]
    · rw [ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero (by simp)]
      have h2 := sphereDegree_comp_prodMk (n := 5) (by norm_num)
        (familyMap _ (isContinuousFamily_twoReflections e)) e φ
        ((familyMap f hf).comp ((ContinuousMap.id _).prodMk (.const _ e)))
      have h3 : (familyMap _ (isContinuousFamily_twoReflections e)).comp
          ((ContinuousMap.const _ e).prodMk (.id _)) = .id _ :=
        ContinuousMap.ext fun y => Subtype.ext (hyperReflection_hyperReflection _ _)
      rw [h3, sphereDegree_twoReflections, ContinuousMap.sphereDegree_id, hm, hφ] at h2
      refine Eq.trans (congrArg _ ?_) (h2.trans (by ring))
      rfl
  have h2 := h1.trans hT1.symm hT.symm
  have h3 : (fun x => ((f x).trans (T x)).toLinearEquiv.trans (T x).toLinearEquiv.symm) =
      fun x => (f x).toLinearEquiv :=
    funext fun x => LinearEquiv.ext fun w => (T x).symm_apply_apply _
  rwa [h3] at h2

/-- **Families of isometries over `S⁵`**: a continuous family over `S⁵` of isometries with
determinant one of a Euclidean space of dimension at least six is stably constant. -/
theorem stablyConstant_of_isometries (n : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = n + 6)
    (f : 𝕊 5 → V ≃ₗᵢ[ℝ] V) (hf : IsContinuousFamily fun x => (f x).toLinearEquiv)
    (hdet : ∀ x, LinearMap.det (f x).toLinearEquiv.toLinearMap = 1) :
    StablyConstant fun x => (f x).toLinearEquiv := by
  induction n generalizing V with
  | zero =>
    let e : EuclideanSpace ℝ (Fin (5 + 1)) ≃ₗᵢ[ℝ] V := ((stdOrthonormalBasis ℝ V).reindex
      (finCongr hV)).repr.symm
    have hc : IsContinuousFamily fun x => ((e.trans (f x)).trans e.symm).toLinearEquiv :=
      e.symm.continuous.comp (hf.continuous.comp (continuous_fst.prodMk
        (e.continuous.comp continuous_snd)))
    refine (stablyConstant_of_isometries_six hc fun x => ?_).conj e.toContinuousLinearEquiv
      fun x w => (e.apply_symm_apply _).symm
    exact (LinearMap.det_conj (f x).toLinearEquiv.toLinearMap e.symm.toLinearEquiv).trans (hdet x)
  | succ n ih =>
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨e⟩ : Nonempty (sphere (0 : V) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact stablyConstant_of_nullhomotopic (k := n + 6) (by omega) ih (by omega) hf hdet e
      (nullhomotopic_sphere_of_lt (n := 5) (m := n + 6) (by norm_num) (by omega) (by simp)
        (by omega) _)

/-- **`π₅(SO(N)) = 0`** for `N ≥ 7`, with the statement for maps of `S⁵`: every map `S⁵ → SO(N)` is
null-homotopic. -/
theorem nullhomotopic_specialOrthogonal {N : ℕ} (hN : 7 ≤ N)
    (g : C(𝕊 5, Matrix.specialOrthogonalGroup (Fin N) ℝ)) : g.Nullhomotopic := by
  -- the isometries of the Euclidean space given by `g`
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm
  let l : 𝕊 5 → (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := fun x => Matrix.UnitaryGroup.toLinearEquiv
    (⟨g x, (g x).2.1⟩ : Matrix.unitaryGroup (Fin N) ℝ)
  have hl (x w) : l x w = (g x).1 *ᵥ w := rfl
  have hlc : IsContinuousFamily l := by
    refine Continuous.congr (f := fun q : 𝕊 5 × (Fin N → ℝ) => (g q.1).1 *ᵥ q.2) ?_ fun _ => rfl
    exact Continuous.matrix_mulVec (continuous_subtype_val.comp (g.continuous.comp continuous_fst))
      continuous_snd
  let f : 𝕊 5 → EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := fun x =>
    { toLinearEquiv := (e.symm.toLinearEquiv.trans (l x)).trans e.toLinearEquiv
      norm_map' := fun w => by
        exact (congrArg norm (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply
          (⟨g x, (g x).2.1⟩ : Matrix.unitaryGroup (Fin N) ℝ) w).symm).trans
            (LinearIsometryEquiv.norm_map _ w) }
  have hf : IsContinuousFamily fun x => (f x).toLinearEquiv :=
    e.continuous.comp (hlc.continuous.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))
  have h1 : StablyConstant l := by
    refine (stablyConstant_of_isometries (N - 6) _ (by simp; omega) f hf fun x => ?_).conj e.symm
      fun x w => ?_
    · refine (LinearMap.det_conj (l x).toLinearMap e.toLinearEquiv).trans ?_
      refine (LinearMap.det_toLin' (g x).1).trans (g x).2.2
    · change l x (e.symm w) = e.symm (e (l x (e.symm w)))
      rw [e.symm_apply_apply]
  obtain ⟨m, H, L, h⟩ := h1
  exact nullhomotopic_orthogonalGroup_of_family (by simpa using hN) g ⟨H, L, h⟩

end TopComb.SemifreeCorollaries
