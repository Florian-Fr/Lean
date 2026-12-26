module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.PolyhedralProducts.OrthantCone
public import TopComb.QuasitoricManifolds.Space

/-!
# The orbit space for a triangulated sphere

If the polyhedron of `K` is homeomorphic to the unit sphere of a normed space `F`, the orbit space
`orbitCube K` of the action of `G^d` on `M(K, Λ)` is homeomorphic to the closed unit ball of `F`.
For the boundary complex `K` of the dual of a simple polytope `P` this ball is a model of `P`; the
facet of the vertex `i` corresponds to the set `{r | r i = 0}`.

* `orbitCubeBallHomeomorph`: the homeomorphism of `orbitCube K` with the closed unit ball.
* `nonempty_orbitSpace_homeomorph_closedBall`: **the orbit space of a quasitoric manifold or of a
  small cover is a ball.**
-/

@[expose] public section

open Set Topology Metric MulAction PreAbstractSimplicialComplex TopComb.PolyhedralProducts
open scoped NNReal

namespace TopComb.QuasitoricManifolds

variable {ι : Type*} [Fintype ι] {K : PreAbstractSimplicialComplex ι}

/-- The point `1 - r` of the cone over `K` in the orthant for a point `r` of the cube. -/
noncomputable def cubeCone (r : orbitCube K) : orthantCone K :=
  ⟨fun i => (1 - r.1 i).toNNReal, by
    obtain ⟨σ, hσ, h⟩ := r.2.2
    refine ⟨σ, hσ, fun i hi => ?_⟩
    change (1 - r.1 i).toNNReal = 0
    rw [h i hi, sub_self, Real.toNNReal_zero]⟩

omit [Fintype ι] in
theorem coe_cubeCone (r : orbitCube K) (i : ι) : ((cubeCone r).1 i : ℝ) = 1 - r.1 i :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (r.2.1 i).2)

omit [Fintype ι] in
theorem continuous_cubeCone : Continuous (cubeCone (K := K)) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_real_toNNReal.comp
    (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val))) _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : Nerve.Poly K ≃ₜ sphere (0 : F) 1)

/-- The norm of `1 - r` in the maximum norm. -/
noncomputable def cubeNorm (r : orbitCube K) : ℝ := ‖fun i => 1 - r.1 i‖

theorem continuous_cubeNorm : Continuous (cubeNorm (K := K)) :=
  have h : Continuous fun (r : orbitCube K) (i : ι) => 1 - r.1 i :=
    continuous_pi fun i => continuous_const.sub
      ((continuous_apply i).comp continuous_subtype_val)
  h.norm

theorem cubeNorm_le_one (r : orbitCube K) : cubeNorm r ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (r.2.1 i).2)]
  linarith [(r.2.1 i).1]

theorem cubeNorm_eq_zero_iff (r : orbitCube K) : cubeNorm r = 0 ↔ (cubeCone r).1 = 0 := by
  rw [cubeNorm, norm_eq_zero, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  change 1 - r.1 i = 0 ↔ (cubeCone r).1 i = 0
  rw [← NNReal.coe_eq_zero, coe_cubeCone]

open Classical in
/-- The radial map of the cube to the unit ball: the point `r` is mapped to the vector of length
`‖1 - r‖` in the direction of the point of the polyhedron with the coordinates proportional to
`1 - r`. -/
noncomputable def cubeBallMap (r : orbitCube K) : F :=
  if h : (cubeCone r).1 = 0 then 0 else
    cubeNorm r • (e (rayPoint ⟨(cubeCone r).1, (cubeCone r).2, h⟩)).1

theorem norm_cubeBallMap (r : orbitCube K) : ‖cubeBallMap e r‖ = cubeNorm r := by
  by_cases h : (cubeCone r).1 = 0
  · rw [cubeBallMap, dite_eq_left h, norm_zero, (cubeNorm_eq_zero_iff r).mpr h]
  · rw [cubeBallMap, dite_eq_right h, norm_smul, mem_sphere_zero_iff_norm.mp (e _).2, mul_one]
    exact Real.norm_of_nonneg (norm_nonneg _)

theorem continuous_cubeBallMap : Continuous (cubeBallMap e) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  by_cases h : (cubeCone r).1 = 0
  · have h₀ : cubeBallMap e r = 0 := dite_eq_left h
    rw [ContinuousAt, h₀, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cubeBallMap]
    rw [← (cubeNorm_eq_zero_iff r).mpr h]
    exact continuous_cubeNorm.continuousAt
  · let U : Set (orbitCube K) := {r | (cubeCone r).1 ≠ 0}
    have hU : IsOpen U :=
      isOpen_ne.preimage (continuous_subtype_val.comp continuous_cubeCone)
    refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : U.domRestrict (cubeBallMap e) = fun r : U => cubeNorm r.1 •
        (e (rayPoint ⟨(cubeCone r.1).1, (cubeCone r.1).2, r.2⟩)).1 :=
      funext fun r => dite_eq_right r.2
    rw [h₁]
    refine (continuous_cubeNorm.comp continuous_subtype_val).smul (continuous_subtype_val.comp
      (e.continuous.comp (continuous_rayPoint.comp ?_)))
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_cubeCone.comp continuous_subtype_val)) _

theorem injective_cubeBallMap : Function.Injective (cubeBallMap e) := by
  intro r s h
  have hn : cubeNorm r = cubeNorm s := by rw [← norm_cubeBallMap e, h, norm_cubeBallMap]
  have hrs : cubeCone r = cubeCone s → r = s := fun h' => Subtype.ext (funext fun i => by
    have := coe_cubeCone r i
    rw [h', coe_cubeCone] at this
    linarith)
  apply hrs
  by_cases hr : (cubeCone r).1 = 0
  · have hs : (cubeCone s).1 = 0 :=
      (cubeNorm_eq_zero_iff s).mp (hn ▸ (cubeNorm_eq_zero_iff r).mpr hr)
    exact Subtype.ext (hr.trans hs.symm)
  · have hr' : cubeNorm r ≠ 0 := fun h' => hr ((cubeNorm_eq_zero_iff r).mp h')
    have hs : (cubeCone s).1 ≠ 0 := fun h' => hr' (hn.trans ((cubeNorm_eq_zero_iff s).mpr h'))
    rw [cubeBallMap, cubeBallMap, dite_eq_right hr, dite_eq_right hs, ← hn] at h
    have h₁ := e.injective (Subtype.ext (smul_right_injective F hr' h))
    -- the vectors are proportional
    have hsr : (0 : ℝ) < ∑ j, ((cubeCone r).1 j : ℝ) := by exact_mod_cast sum_pos_of_ne_zero hr
    have hss : (0 : ℝ) < ∑ j, ((cubeCone s).1 j : ℝ) := by exact_mod_cast sum_pos_of_ne_zero hs
    set A := ∑ j, ((cubeCone r).1 j : ℝ)
    set B := ∑ j, ((cubeCone s).1 j : ℝ)
    have h₂ (i : ι) : 1 - r.1 i = (A / B) * (1 - s.1 i) := by
      have h₃ : ((cubeCone r).1 i : ℝ) / A = ((cubeCone s).1 i : ℝ) / B :=
        congrArg (fun x : Nerve.Poly K => x.1.1 i) h₁
      rw [coe_cubeCone, coe_cubeCone] at h₃
      field_simp at h₃ ⊢
      linarith
    have h₄ : A / B = 1 := by
      have h₅ : cubeNorm r = A / B * cubeNorm s := by
        have h₆ : (fun i => 1 - r.1 i) = (A / B) • fun i => 1 - s.1 i := funext h₂
        rw [cubeNorm, h₆, norm_smul, Real.norm_of_nonneg (div_pos hsr hss).le, cubeNorm]
      rw [← hn] at h₅
      exact (mul_right_cancel₀ hr' ((one_mul _).trans h₅)).symm
    refine Subtype.ext (funext fun i => NNReal.coe_injective ?_)
    rw [coe_cubeCone, coe_cubeCone, h₂ i, h₄, one_mul]

theorem exists_cubeBallMap_eq {v : F} (hv : ‖v‖ ≤ 1) : ∃ r : orbitCube K, cubeBallMap e r = v := by
  by_cases h : v = 0
  · refine ⟨⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, ∅, empty_mem_augFaces, fun _ _ => rfl⟩, ?_⟩
    rw [h]
    refine dite_eq_left (funext fun i => NNReal.coe_injective ?_)
    rw [coe_cubeCone]
    simp
  · let x := e.symm (unitVector ⟨v, h⟩)
    let u : ι → ℝ := fun i => x.1.1 i
    have hu (i : ι) : 0 ≤ u i := AbstractSimplicialComplex.Realization.nonneg _ _ i
    have hsum : ∑ i, u i = 1 := by
      have := AbstractSimplicialComplex.Realization.sum_eq_one _ x.1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr fun h' => by
      rw [h'] at hsum
      simp at hsum
    have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr h
    let c := ‖v‖ / ‖u‖
    have hc : 0 < c := div_pos hv₀ hu₀
    have hcu (i : ι) : c * u i ≤ 1 := by
      have h₁ : u i ≤ ‖u‖ := (le_abs_self _).trans (norm_le_pi_norm u i)
      calc c * u i ≤ c * ‖u‖ := mul_le_mul_of_nonneg_left h₁ hc.le
        _ = ‖v‖ := div_mul_cancel₀ _ hu₀.ne'
        _ ≤ 1 := hv
    let r : orbitCube K := ⟨fun i => 1 - c * u i, fun i =>
      ⟨sub_nonneg.mpr (hcu i), sub_le_self _ (mul_nonneg hc.le (hu i))⟩,
      x.1.1.support, .inr x.2, fun i hi => by
        change 1 - c * x.1.1 i = 1
        rw [Finsupp.notMem_support_iff.mp hi, mul_zero, sub_zero]⟩
    have hr (i : ι) : ((cubeCone r).1 i : ℝ) = c * u i := by
      rw [coe_cubeCone]
      exact sub_sub_cancel _ _
    have hn : cubeNorm r = ‖v‖ := by
      have h₁ : (fun i => 1 - r.1 i) = c • u := funext fun i => sub_sub_cancel _ _
      rw [cubeNorm, h₁, norm_smul, Real.norm_of_nonneg hc.le]
      exact div_mul_cancel₀ _ hu₀.ne'
    have hr₀ : (cubeCone r).1 ≠ 0 := fun h' =>
      hv₀.ne' (hn.symm.trans ((cubeNorm_eq_zero_iff r).mpr h'))
    refine ⟨r, ?_⟩
    have hx : rayPoint ⟨(cubeCone r).1, (cubeCone r).2, hr₀⟩ = x := by
      refine poly_ext fun i => ?_
      change ((cubeCone r).1 i : ℝ) / ∑ j, ((cubeCone r).1 j : ℝ) = u i
      simp only [hr]
      rw [← Finset.mul_sum, hsum, mul_one, mul_div_cancel_left₀ _ hc.ne']
    rw [cubeBallMap, dite_eq_right hr₀, hx, e.apply_symm_apply, hn]
    change ‖v‖ • ‖v‖⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ hv₀.ne', one_smul]

theorem isCompact_orbitCube (K : PreAbstractSimplicialComplex ι) : IsCompact (orbitCube K) := by
  refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun r hr i _ => hr.1 i
  have h : orbitCube K = (⋂ i, {r | r i ∈ Icc (0 : ℝ) 1}) ∩
      ⋃ σ ∈ augFaces K, ⋂ i ∈ {i | i ∉ σ}, {r | r i = 1} := by
    ext r
    simp [orbitCube]
  rw [h]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter ?_
  exact (toFinite _).isClosed_biUnion fun σ _ => isClosed_biInter fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem isHomeomorph_cubeBall [CompactSpace (orbitCube K)] :
    IsHomeomorph fun r : orbitCube K => (⟨cubeBallMap e r, by
      rw [mem_closedBall_zero_iff, norm_cubeBallMap]
      exact cubeNorm_le_one r⟩ : closedBall (0 : F) 1) :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨(continuous_cubeBallMap e).subtype_mk _,
    fun _ _ h => injective_cubeBallMap e (congrArg Subtype.val h), fun v =>
      let ⟨r, hr⟩ := exists_cubeBallMap_eq e (mem_closedBall_zero_iff.mp v.2)
      ⟨r, Subtype.ext hr⟩⟩

/-- **The orbit space for a triangulated sphere**: if the polyhedron of `K` is homeomorphic to the
unit sphere of `F`, then `orbitCube K` is homeomorphic to the closed unit ball of `F`. -/
noncomputable def orbitCubeBallHomeomorph : orbitCube K ≃ₜ closedBall (0 : F) 1 :=
  have : CompactSpace (orbitCube K) := isCompact_iff_compactSpace.mp (isCompact_orbitCube K)
  (isHomeomorph_cubeBall e).homeomorph

/-- **The orbit space of a quasitoric manifold or of a small cover is a ball**: if the polyhedron of
`K` is a sphere of dimension `d`, the orbit space of the action of `G^{d + 1}` on `M(K, Λ)` is
homeomorphic to the closed ball of dimension `d + 1`. -/
theorem nonempty_orbitSpace_homeomorph_closedBall {S G E : Type*} [CommRing S] [CommGroup G]
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
    [SphereAction G E] [PowerGroup S G] [IsTopologicalGroup G] {d : ℕ}
    {Λ : Matrix (Fin (d + 1)) ι S} (h : Function.Surjective (matrixHom G Λ))
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    letI := residualAction (E := E) (K := K) h
    Nonempty (orbitRel.Quotient (Fin (d + 1) → G) (toricSpace G E K Λ) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  letI := residualAction (E := E) (K := K) h
  ⟨(orbitCubeHomeomorph h).trans (orbitCubeBallHomeomorph e)⟩

end TopComb.QuasitoricManifolds
