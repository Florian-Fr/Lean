module

public import TopComb.TransformationGroups.CodimensionTwo

/-!
# Corners of the orbit space in codimension two

The sentence after Proposition IV.8.3 and Lemma IV.8.4 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 207. For a compact Lie group `G` acting locally
smoothly on a Hausdorff space `X` with principal orbits of codimension `2` (the points of `X/G`
with a neighbourhood homeomorphic to `ℝ²` are dense), `C*` is the set of points `x*` of the
boundary of the `2`-manifold `X/G` near which the orbit type of the boundary points is not
constant (`TopComb.orbitTypeCorners`).

Near `x*` the orbit space is the open cone on `S/K`, `S` the unit sphere of a linear slice `ℝᵐ`
at `x` and `K = G_x`. When `S/K` is an arc `[0, 1]`, the cone is the half-plane
`[t, r] ↦ (r sin πt, r cos πt)`, whose boundary is the vertex and the two rays through the
endpoints of the arc; the orbit type is constant along each ray, so `C*` is discrete. For
Lemma IV.8.4, a vector `w ≠ 0` of the slice with finite `K`-orbit has an isotropy group `L` of
finite index; a small ball about `w` is a slice, so `ℝᵐ/L` has dimension `2`, and splitting off
the fixed vectors, `ℝᵐ/L ≅ W/L × ℝ` with `L` transitive on the unit sphere of `W = w^⊥`. If `K`
fixes `w`, the points off the line `ℝw` are on principal orbits, and the orbit type is constant
on the boundary near `x*`; otherwise `K` acts on `ℝw` by `±1`, and the points of `W − 0` are on
exceptional orbits that are boundary points, so `x* ∈ cl(SE*)`.

## Main results

* `TopComb.orthogonal_codimTwo_boundary`: the boundary of the local model `ℝᵐ/K` away from the
  vertex consists of the rays through the nonprincipal points of the sphere, and near a boundary
  point it is the ray through that point;
* `TopComb.orthogonal_fixed_line`: an orthogonal action in codimension two with a fixed vector
  `w ≠ 0` fixes exactly the line `ℝw` and is transitive on the spheres of `w^⊥`;
* `TopComb.exists_mem_nhds_inter_orbitTypeCorners_subset`,
  `TopComb.discreteTopology_orbitTypeCorners`: `C*` is discrete (p. 207);
* `TopComb.not_finiteIndex_of_mem_orbitTypeCorners`: at a singular orbit with
  `x* ∈ C* − cl(SE*)`, no nonzero vector of the slice has a finite orbit;
* `TopComb.coveringDim_orbit_lt_of_mem_orbitTypeCorners`: Lemma IV.8.4.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module
open scoped NNReal

namespace TopComb

/-! ### Vectors orthogonal to a given vector -/

section Perp

variable {m : ℕ}

/-- **A common orthogonal vector.** In `ℝᵐ`, `m ≥ 3`, there is a nonzero vector orthogonal to
two given vectors. -/
theorem exists_ne_zero_inner_eq_zero (hm : 3 ≤ m) (a b : EuclideanSpace ℝ (Fin m)) :
    ∃ u ≠ 0, inner ℝ a u = 0 ∧ inner ℝ b u = 0 := by
  set V := Submodule.span ℝ (range ![a, b])
  have h1 := V.finrank_add_finrank_orthogonal
  have h2 := finrank_range_le_card (R := ℝ) ![a, b]
  rw [Fintype.card_fin] at h2
  change finrank ℝ V ≤ 2 at h2
  rw [finrank_euclideanSpace_fin] at h1
  obtain ⟨⟨u, hu⟩, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank ℝ Vᗮ)
  refine ⟨u, fun h0 => hu0 (Subtype.ext h0), Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show a ∈ range ![a, b] from ⟨0, rfl⟩)) hu,
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show b ∈ range ![a, b] from ⟨1, rfl⟩)) hu⟩

/-- **Spheres of an orthogonal complement are infinite.** In `ℝᵐ`, `m ≥ 3`, the sphere of radius
`‖u‖ > 0` in the orthogonal complement of `w` is infinite: it contains the circle through `u` and
a vector orthogonal to `w` and `u`. -/
theorem infinite_setOf_inner_eq_zero_norm_eq (hm : 3 ≤ m) {w u : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) (hwu : inner ℝ w u = 0) :
    {z : EuclideanSpace ℝ (Fin m) | inner ℝ w z = 0 ∧ ‖z‖ = ‖u‖}.Infinite := by
  obtain ⟨u', hu'0, hwu', huu'⟩ := exists_ne_zero_inner_eq_zero hm w u
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hn' : 0 < ‖u'‖ := norm_pos_iff.2 hu'0
  set v := (‖u‖ / ‖u'‖) • u'
  have hv : ‖v‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hn hn'), div_mul_cancel₀ _ hn'.ne']
  have hwv : inner ℝ w v = 0 := by rw [inner_smul_right, hwu', mul_zero]
  have huv : inner ℝ u v = 0 := by rw [inner_smul_right, huu', mul_zero]
  let F : Ioo 0 Real.pi → EuclideanSpace ℝ (Fin m) := fun θ =>
    Real.cos θ • u + Real.sin θ • v
  have hF : ∀ θ, inner ℝ u (F θ) = Real.cos θ * (‖u‖ * ‖u‖) := fun θ => by
    rw [inner_add_right, inner_smul_right, inner_smul_right, huv, mul_zero, add_zero,
      real_inner_self_eq_norm_mul_norm]
  have : Infinite (Ioo 0 Real.pi) := (Set.Ioo_infinite Real.pi_pos).to_subtype
  refine Set.infinite_of_injective_forall_mem (f := F) (fun θ θ' hθ => ?_) fun θ => ⟨?_, ?_⟩
  · have hc := congrArg (inner ℝ u) hθ
    rw [hF, hF] at hc
    exact Subtype.ext (Real.injOn_cos (Ioo_subset_Icc_self θ.2) (Ioo_subset_Icc_self θ'.2)
      (mul_right_cancel₀ (mul_pos hn hn).ne' hc))
  · rw [inner_add_right, inner_smul_right, inner_smul_right, hwu, hwv, mul_zero, mul_zero,
      add_zero]
  · have h0 : inner ℝ (Real.cos θ • u) (Real.sin θ • v) = 0 := by
      rw [inner_smul_left, inner_smul_right, huv, mul_zero, mul_zero]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv] at this
    refine (mul_self_inj (norm_nonneg _) hn.le).1 ?_
    change ‖Real.cos θ • u + Real.sin θ • v‖ * ‖Real.cos θ • u + Real.sin θ • v‖ = _
    rw [this]
    nlinarith [abs_mul_abs_self (Real.cos θ), abs_mul_abs_self (Real.sin θ),
      Real.sin_sq_add_cos_sq (θ : ℝ)]

end Perp

/-! ### Orbits of larger dimension -/

section Dimension

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Orbits of larger dimension.** For closed subgroups `L ≤ K` of a compact Lie group `G` with
`K/L` infinite, `dim G/K < dim G/L`. -/
theorem coveringDim_quotient_lt_of_not_finiteIndex
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K L : Subgroup G}
    (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hLK : L ≤ K)
    (hfin : ¬(L.subgroupOf K).FiniteIndex) :
    coveringDim (G ⧸ K) < coveringDim (G ⧸ L) := by
  obtain ⟨b, c, hb, -, hbc, hloc⟩ := exists_coveringDim_quotient_eq_add hG hL hK hLK
  rw [hb, hbc]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hc : c ≠ 0 := by
    rintro rfl
    have := finite_of_forall_isLocallyEuclideanAt_zero hloc
    exact hfin Subgroup.finiteIndex_of_finite_quotient
  exact_mod_cast (show b < b + c by omega)

end Dimension

section Orthogonal

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **The boundary of the local model in codimension two** (Bredon, *Introduction to Compact
Transformation Groups*, p. 207). Let a compact Lie group `K` act orthogonally on `ℝᵐ` with the
points of `ℝᵐ/K` with a neighbourhood homeomorphic to `ℝ²` dense. If a point `s` of the unit
sphere is not on a principal orbit of the sphere, the orbits of the ray through `s` are boundary
points of `ℝᵐ/K`; and near a boundary point `K(v)`, `v ≠ 0`, every boundary point is on the ray
through `v`. -/
theorem orthogonal_codimTwo_boundary (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    Dense {q : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      (∀ s : (isLinearIsometricAction_orthogonalMulAction ρ).sphere, ¬IsPrincipalOrbit K s →
        ∀ t : ℝ, 0 < t → Quotient.mk _ (t • (s : EuclideanSpace ℝ (Fin m))) ∈
          manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1) ∧
      ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 →
        Quotient.mk _ v ∈ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 →
        ∃ N ∈ 𝓝 (Quotient.mk (orbitRel K (EuclideanSpace ℝ (Fin m))) v), ∀ q ∈ N,
          q ∈ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 →
            ∃ t : ℝ, 0 < t ∧ q = Quotient.mk _ (t • v) := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  intro hD
  by_cases htriv : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), k • v = v
  · let E := homeomorphOrbitRelQuotientOfTrivial htriv
    have : Nonempty (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) := ⟨Quotient.mk _ 0⟩
    obtain ⟨q, hq⟩ := hD.nonempty
    have hqm : IsLocallyEuclideanAt q m := by
      simpa using (isLocallyEuclideanAt_euclideanSpace (E q)).map E.symm.isOpenEmbedding
    have hm : m = 1 + 1 := hqm.eq hq
    have hno : ∀ q, q ∉ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 :=
      fun q => by
        have h0 : IsLocallyEuclideanAt q (1 + 1) := hm ▸ (by
          simpa using (isLocallyEuclideanAt_euclideanSpace (E q)).map E.symm.isOpenEmbedding)
        exact h0.notMem_manifoldBoundary
    exact ⟨fun s hs => (hs (isPrincipalOrbit_sphere_of_forall_smul_eq ρ s fun k _ w =>
      htriv k w)).elim, fun v _ hb => (hno _ hb).elim⟩
  push Not at htriv
  obtain ⟨k₀, v₀, hk₀⟩ := htriv
  have hv₀ : v₀ ≠ 0 := fun hv => hk₀ (by rw [hv, h.smul_zero])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have := preconnectedSpace_sphere_quotient ρ k₀ v₀ hk₀
  have : ConnectedSpace (orbitRel.Quotient K h.sphere) :=
    { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  have : SecondCountableTopology (orbitRel.Quotient K h.sphere) :=
    MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology
  have hXS := isLocallySmooth_orthogonalSphere ρ hK hρ
  have hDS1 := dense_isLocallyEuclideanAt_one_orthogonalSphere ρ hK hρ hD k₀ v₀ hk₀
  have hB := mk_mem_manifoldBoundary_iff hK hXS hDS1
  rcases classification_oneManifold_of_compactSpace
      (isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one hK hXS hDS1) with
    ⟨e, he⟩ | ⟨⟨e⟩, h0⟩
  swap
  · let E := h.coneHomeomorph.trans ((OpenCone.congr e).trans OpenCone.circleHomeomorph)
    have hno : ∀ q, q ∉ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 :=
      fun q => by
        have hloc : IsLocallyEuclideanAt q (1 + 1) := by
          simpa using (isLocallyEuclideanAt_euclideanSpace (E q)).map E.symm.isOpenEmbedding
        exact hloc.notMem_manifoldBoundary
    refine ⟨fun s hs => ?_, fun v _ hb => (hno _ hb).elim⟩
    have := (hB s).2 hs
    rw [h0] at this
    exact this.elim
  let E := h.coneHomeomorph.trans ((OpenCone.congr e).trans OpenCone.arcHomeomorph)
  have hE : ∀ (s : h.sphere) (r : ℝ≥0), E (Quotient.mk _ ((r : ℝ) • (s : _))) =
      arcConePoint (e (Quotient.mk _ s)) r := fun s r => by
    change OpenCone.arcToHalfPlane (OpenCone.congr e (h.coneFun _)) = _
    rw [h.coneFun_coe_smul, OpenCone.congr_mk]
    rfl
  have hbd : ∀ q, q ∈ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 ↔
      (E q).1 0 = 0 := fun q => by
    rw [← preimage_manifoldBoundary_of_homeomorph E, mem_preimage,
      mem_manifoldBoundary_euclideanHalfSpace]
  have hend : ∀ a : Icc (0 : ℝ) 1, Real.sin (Real.pi * a) = 0 → (a : ℝ) = 0 ∨ (a : ℝ) = 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    have h1 : 0 < (a : ℝ) := lt_of_le_of_ne a.2.1 (Ne.symm hc.1)
    have h2 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 hc.2
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne' ha
  have hcos : ∀ a a' : Icc (0 : ℝ) 1, ((a : ℝ) = 0 ∨ (a : ℝ) = 1) →
      ((a' : ℝ) = 0 ∨ (a' : ℝ) = 1) → 0 < Real.cos (Real.pi * a) * Real.cos (Real.pi * a') →
        a = a' := by
    intro a a' ha ha' hp
    rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;>
      simp only [ha, ha', mul_zero, mul_one, Real.cos_zero, Real.cos_pi] at hp <;>
      first | exact Subtype.ext (ha.trans ha'.symm) | norm_num at hp
  have hvs : ∀ v : EuclideanSpace ℝ (Fin m),
      v = ((‖v‖₊ : ℝ≥0) : ℝ) • (h.sphereProj v : EuclideanSpace ℝ (Fin m)) := fun v =>
    (h.norm_smul_sphereProj v).symm
  refine ⟨fun s hs t ht => ?_, fun v hv hb => ?_⟩
  · have h1 := hE s t.toNNReal
    rw [Real.coe_toNNReal _ ht.le] at h1
    rw [hbd, h1, arcConePoint_zero]
    rcases (he _).1 ((hB s).2 hs) with h0 | h1
    · rw [h0, mul_zero, Real.sin_zero, mul_zero]
    · rw [h1, mul_one, Real.sin_pi, mul_zero]
  have hv0 : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
  have hbd' : ∀ v : EuclideanSpace ℝ (Fin m), v ≠ 0 →
      Quotient.mk _ v ∈ manifoldBoundary (orbitRel.Quotient K (EuclideanSpace ℝ (Fin m))) 1 →
        ((e (Quotient.mk _ (h.sphereProj v)) : ℝ) = 0 ∨
          (e (Quotient.mk _ (h.sphereProj v)) : ℝ) = 1) := fun v hv hb => by
    rw [hbd, hvs v, hE, arcConePoint_zero] at hb
    exact hend _ ((mul_eq_zero.1 hb).resolve_left (by simpa using hv))
  have hE1 : ∀ v : EuclideanSpace ℝ (Fin m), (E (Quotient.mk _ v)).1 1 =
      ‖v‖ * Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v))) := fun v => by
    conv_lhs => rw [hvs v]
    rw [hE, arcConePoint_one]
    rfl
  have ha := hbd' v hv hb
  set c := (E (Quotient.mk _ v)).1 1 with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, hE1]
    rcases ha with ha | ha <;> simp [ha, hv]
  refine ⟨E ⁻¹' {p | 0 < p.1 1 * c}, ?_, fun q hq hqb => ?_⟩
  · refine IsOpen.mem_nhds ((isOpen_lt continuous_const ((continuous_id.mul continuous_const).comp
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))).preimage E.continuous) ?_
    exact mul_self_pos.2 hc0
  induction q using Quotient.inductionOn with | h v' => ?_
  have hv' : v' ≠ 0 := by
    rintro rfl
    have : (E (Quotient.mk _ 0)).1 1 = 0 := by
      rw [hE1, norm_zero, zero_mul]
    simp only [mem_preimage, mem_ofPred_eq, this, zero_mul, lt_irrefl] at hq
  have ha' := hbd' v' hv' hqb
  have hq' : 0 < Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v))) *
      Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v'))) := by
    have hq2 : 0 < (E (Quotient.mk _ v')).1 1 * c := hq
    rw [hcdef, hE1, hE1] at hq2
    have hpos : 0 < ‖v'‖ * ‖v‖ := mul_pos (norm_pos_iff.2 hv') hv0
    refine pos_of_mul_pos_right (a := ‖v'‖ * ‖v‖) ?_ hpos.le
    linarith [show ‖v'‖ * Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v'))) *
      (‖v‖ * Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v)))) = ‖v'‖ * ‖v‖ *
      (Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v))) *
        Real.cos (Real.pi * e (Quotient.mk _ (h.sphereProj v')))) by ring]
  have heq := e.injective (hcos _ _ ha ha' hq')
  obtain ⟨k, hk⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact heq.symm))
  refine ⟨‖v'‖ / ‖v‖, div_pos (norm_pos_iff.2 hv') hv0, ?_⟩
  have h1 : (‖v'‖ / ‖v‖) • v = ‖v'‖ • (h.sphereProj v : EuclideanSpace ℝ (Fin m)) := by
    calc (‖v'‖ / ‖v‖) • v = (‖v'‖ / ‖v‖) • (‖v‖ • (h.sphereProj v : _)) := by
          rw [h.norm_smul_sphereProj]
      _ = _ := by rw [smul_smul, div_mul_cancel₀ _ hv0.ne']
  have h2 : v' = k • (‖v'‖ • (h.sphereProj v : EuclideanSpace ℝ (Fin m))) := by
    rw [h.smul_real_smul, ← SubMulAction.val_smul, hk]
    exact (h.norm_smul_sphereProj v').symm
  rw [h1]
  conv_lhs => rw [h2]
  exact quotient_mk_orbitRel_smul _ _

omit [TopologicalSpace K] [CompactSpace K] in
/-- **Isotropy along a line.** For an orthogonal action, the isotropy group of `t • v`, `t ≠ 0`,
is that of `v`. -/
theorem stabilizer_orthogonal_smul {t : ℝ} (ht : t ≠ 0) (v : EuclideanSpace ℝ (Fin m)) :
    letI := orthogonalMulAction ρ
    stabilizer K (t • v) = stabilizer K v := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  ext k
  rw [mem_stabilizer_iff, mem_stabilizer_iff, h.smul_real_smul]
  exact ⟨fun hk => smul_right_injective _ ht hk, fun hk => by rw [hk]⟩

/-- **A fixed line in codimension two** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Lemma IV.8.4, p. 207). Let a compact Lie group `L` act orthogonally and nontrivially on
`ℝᵐ` with the points of `ℝᵐ/L` with a neighbourhood homeomorphic to `ℝ²` dense, and let `w ≠ 0` be
fixed. Then the fixed vectors are the multiples of `w`, and `L` is transitive on the vectors of
any given norm orthogonal to `w`: `ℝᵐ/L ≅ W/L × ℝ` for `W = w^⊥`, so `W/L` has dimension `1`
and `L` is transitive on the unit sphere of `W`. -/
theorem orthogonal_fixed_line {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]
    (ρL : L →* Matrix.orthogonalGroup (Fin m) ℝ) (hL : TopologicalGroup.IsFiniteDimRealLieGroup L)
    (hρL : Continuous ρL) :
    letI := orthogonalMulAction ρL
    Dense {q : orbitRel.Quotient L (EuclideanSpace ℝ (Fin m)) | IsLocallyEuclideanAt q 2} →
      ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → (∀ l, orthogonalOp ρL l w = w) →
        (∃ l v, orthogonalOp ρL l v ≠ v) →
        (∀ v, (∀ l, orthogonalOp ρL l v = v) → ∃ c : ℝ, v = c • w) ∧
        ∀ z z' : EuclideanSpace ℝ (Fin m), inner ℝ w z = 0 → inner ℝ w z' = 0 → ‖z‖ = ‖z'‖ →
          ∃ l, orthogonalOp ρL l z = z' := by
  let _ := orthogonalMulAction ρL
  have := hL.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρL hρL
  intro hD w hw0 hw hnt
  set F := orthogonalFixed ρL
  let ρW := orthogonalFixedComplRep ρL
  let _ := orthogonalMulAction ρW
  have hρW := continuous_orthogonalFixedComplRep ρL hρL
  have := continuousSMul_orthogonalMulAction ρW hρW
  have hwF : w ∈ F := mem_orthogonalFixed.2 hw
  have hb1 : 1 ≤ finrank ℝ F :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨w, hwF⟩, fun h0 => hw0 (congrArg Subtype.val h0)⟩
  obtain ⟨H, hH, hHd⟩ := exists_isPrincipalIsotropy_orthogonal ρW hL hρW
  have hDW := dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod
    (isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hL ρW hρW)
    (hHd.mono fun y hy => (isPrincipalOrbit_iff_mem_pointsOfType hH).2 hy)
    (A := EuclideanSpace ℝ (Fin (finrank ℝ F))) (j := finrank ℝ F)
    (fun a => isLocallyEuclideanAt_euclideanSpace a)
    ((orthogonalFixedHomeomorph ρL hρL).isOpenEmbedding.comp
      (Homeomorph.prodComm _ _).isOpenEmbedding) hD
  have : Nonempty (orbitRel.Quotient L (EuclideanSpace ℝ (Fin (finrank ℝ Fᗮ)))) :=
    ⟨Quotient.mk _ 0⟩
  have hc : ∀ q : orbitRel.Quotient L (EuclideanSpace ℝ (Fin (finrank ℝ Fᗮ))),
      ¬IsLocallyEuclideanAt q 0 := fun q hq => by
    have hc0 := eq_zero_of_isLocallyEuclideanAt_zero_orthogonal ρW hρW q hq
    have hbot : Fᗮ = ⊥ := Submodule.finrank_eq_zero.1 hc0
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    obtain ⟨l, v, hlv⟩ := hnt
    have hv : v ∈ F := by rw [hbot]; exact Submodule.mem_top
    exact hlv (mem_orthogonalFixed.1 hv l)
  have hDW1 : Dense {q : orbitRel.Quotient L (EuclideanSpace ℝ (Fin (finrank ℝ Fᗮ))) |
      IsLocallyEuclideanAt q 1} := by
    refine hDW.mono fun q hq => ?_
    obtain ⟨e, he, hbe⟩ := hq
    obtain rfl | he1 := eq_or_ne e 0
    · exact (hc q he).elim
    obtain rfl : e = 1 := by omega
    exact he
  have hb : finrank ℝ F = 1 := by
    obtain ⟨q, e, he, hbe⟩ := hDW.nonempty
    obtain rfl | he1 := eq_or_ne e 0
    · exact (hc q he).elim
    omega
  have hntW : ∃ (l : L) (p : EuclideanSpace ℝ (Fin (finrank ℝ Fᗮ))), l • p ≠ p := by
    obtain ⟨l, v, hlv⟩ := hnt
    by_contra hc'
    push Not at hc'
    refine hlv ?_
    obtain ⟨p, rfl⟩ := (orthogonalFixedSplit ρL).surjective v
    rw [orthogonalOp_orthogonalFixedSplit]
    exact congrArg _ (Prod.ext (hc' l p.1) rfl)
  obtain ⟨l₀, p₀, hp₀⟩ := hntW
  have hsub := subsingleton_orthogonalSphere_quotient ρW hL hρW hDW1 l₀ p₀ hp₀
  set hW := isLinearIsometricAction_orthogonalMulAction ρW
  have hline : ∀ v, (∀ l, orthogonalOp ρL l v = v) → ∃ c : ℝ, v = c • w := fun v hv => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨w, hwF⟩ : F)
      fun h0 => hw0 (congrArg Subtype.val h0)).1 hb ⟨v, mem_orthogonalFixed.2 hv⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  refine ⟨hline, fun z z' hz hz' hzz' => ?_⟩
  have hperp : ∀ y, inner ℝ w y = 0 → y ∈ Fᗮ := fun y hy u hu => by
    obtain ⟨c, rfl⟩ := hline u (mem_orthogonalFixed.1 hu)
    rw [inner_smul_left, hy, mul_zero]
  set B := stdOrthonormalBasis ℝ Fᗮ
  set p := B.repr ⟨z, hperp z hz⟩
  set p' := B.repr ⟨z', hperp z' hz'⟩
  have hpz : orthogonalFixedSplit ρL (p, 0) = z := by
    rw [orthogonalFixedSplit_apply, map_zero, Submodule.coe_zero, add_zero,
      LinearIsometryEquiv.symm_apply_apply]
  have hpz' : orthogonalFixedSplit ρL (p', 0) = z' := by
    rw [orthogonalFixedSplit_apply, map_zero, Submodule.coe_zero, add_zero,
      LinearIsometryEquiv.symm_apply_apply]
  have hnp : ‖p‖ = ‖z‖ := by rw [LinearIsometryEquiv.norm_map]; rfl
  have hnp' : ‖p'‖ = ‖z'‖ := by rw [LinearIsometryEquiv.norm_map]; rfl
  obtain hz0 | hz0 := eq_or_ne z 0
  · refine ⟨1, ?_⟩
    have hz'0 : z' = 0 := norm_eq_zero.1 (by rw [← hzz', hz0, norm_zero])
    rw [hz0, hz'0, map_zero]
  have hr : 0 < ‖p‖ := by rw [hnp]; exact norm_pos_iff.2 hz0
  have hp0 : p ≠ 0 := norm_pos_iff.1 hr
  have hp'0 : p' ≠ 0 := norm_pos_iff.1 (by rw [hnp', ← hzz']; exact norm_pos_iff.2 hz0)
  have : Nonempty hW.sphere := ⟨⟨_, hW.inv_norm_smul_mem_sphere hp0⟩⟩
  obtain ⟨l, hl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact
    (Subsingleton.elim (Quotient.mk (orbitRel L hW.sphere) (hW.sphereProj p'))
      (Quotient.mk _ (hW.sphereProj p)))))
  refine ⟨l, ?_⟩
  have hlp : l • p = p' := by
    rw [← hW.norm_smul_sphereProj p, ← hW.norm_smul_sphereProj p', hW.smul_real_smul,
      ← SubMulAction.val_smul, hl, hnp, hnp', hzz']
  rw [← hpz, ← hpz', orthogonalOp_orthogonalFixedSplit]
  exact congrArg _ (Prod.ext hlp rfl)

end Orthogonal

/-! ### The corners of the boundary -/

section Corners

variable (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X]

/-- **Corners of the boundary of the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, p. 207). The set `C*` of the points `x*` of the boundary of the
`2`-manifold `X/G` near which the type of the orbits in the boundary is not constant: every
neighbourhood of `x*` contains a boundary point whose orbit type differs from that of `x*`. -/
def orbitTypeCorners : Set (orbitRel.Quotient G X) :=
  {q | q ∈ manifoldBoundary (orbitRel.Quotient G X) 1 ∧
    ∃ᶠ q' in 𝓝 q, q' ∈ manifoldBoundary (orbitRel.Quotient G X) 1 ∧
      orbitStructure G q' ≠ orbitStructure G q}

variable {G X} [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [T2Space X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
  (hD : Dense {q : orbitRel.Quotient G X | IsLocallyEuclideanAt q 2})
include hG hX hD

/-- **`C*` is locally finite** (Bredon, *Introduction to Compact Transformation Groups*, p. 207).
Let a compact Lie group `G` act locally smoothly on a Hausdorff space `X`, and let the points of
`X/G` with a neighbourhood homeomorphic to `ℝ²` be dense (`d = n - 2`). Every point of `X/G` has
a neighbourhood meeting `C*` in at most that point: near `x*` the orbit space is the open cone on
`S/G_x` for the unit sphere `S` of a linear slice, the boundary points other than `x*` lie on the
rays through the endpoints of the arc `S/G_x`, and the orbit type is constant along each ray. -/
theorem exists_mem_nhds_inter_orbitTypeCorners_subset (q : orbitRel.Quotient G X) :
    ∃ U ∈ 𝓝 q, U ∩ orbitTypeCorners G X ⊆ {q} := by
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hfv : ∀ v, f (Quotient.mk _ v) = Quotient.mk (orbitRel G X) (e.symm v : X) := fun v => by
    rw [← hfs, e.apply_symm_apply]
  have hτ : ∀ v, orbitStructure G (f (Quotient.mk _ v)) =
      OrbitType.mk ((stabilizer (stabilizer G x) v).map (stabilizer G x).subtype) := fun v => by
    rw [hfv, orbitStructure_mk, orbitTypeOf, stabilizer_coe_symm e hS.1 he v]
  have hDK := dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf
  have hA := (orthogonal_codimTwo_boundary ρ hK hρ hDK).2
  refine ⟨range f, hf.isOpen_range.mem_nhds ⟨Quotient.mk _ 0, ?_⟩, ?_⟩
  · rw [hfv, ← hx0, e.symm_apply_apply]
  rintro _ ⟨⟨q', rfl⟩, hb, hC⟩
  induction q' using Quotient.inductionOn with | h v => ?_
  by_contra hne
  have hv : v ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [hfv, ← hx0, e.symm_apply_apply]
    rfl
  rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hf] at hb
  obtain ⟨N, hN, hNb⟩ := hA v hv hb
  obtain ⟨_, ⟨q'', hq''N, rfl⟩, hb'', hτ''⟩ :=
    Filter.frequently_iff.1 hC (hf.isOpenMap.image_mem_nhds hN)
  rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hf] at hb''
  obtain ⟨t, ht, rfl⟩ := hNb q'' hq''N hb''
  rw [hτ, hτ, stabilizer_orthogonal_smul ρ ht.ne'] at hτ''
  exact hτ'' rfl

/-- **`C*` is discrete** (Bredon, *Introduction to Compact Transformation Groups*, p. 207): with
`d = n - 2`, the set of points of the boundary of `X/G` near which the orbit type of the boundary
points is not constant is a discrete subspace, since the orbit structure is locally conical. -/
theorem discreteTopology_orbitTypeCorners : DiscreteTopology (orbitTypeCorners G X) := by
  refine discreteTopology_iff_singleton_mem_nhds.2 fun c => (mem_nhds_subtype _ _ _).2 ?_
  obtain ⟨U, hU, hUC⟩ := exists_mem_nhds_inter_orbitTypeCorners_subset hG hX hD c.1
  exact ⟨U, hU, fun c' hc' => Subtype.ext (hUC ⟨hc', c'.2⟩)⟩

variable [PreconnectedSpace (orbitRel.Quotient G X)]

/-- **No finite orbits in the slice at a corner** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Lemma IV.8.4, p. 207). Let `G(x)` be singular with
`x* ∈ C* − cl(SE*)`, and let `ℝᵐ` be a linear slice at `x`, `x ↦ 0`, with `K = G_x`. Then no
`w ≠ 0` has a finite `K`-orbit. Otherwise `L = K_w` has finite index, fixes exactly the line
`ℝw` and is transitive on the spheres of `W = w^⊥`. If `K` fixes `w`, every point of the slice
off `ℝw` is on a principal orbit and the orbit type is constant on the boundary near `x*`. If
not, `K` acts on `ℝw` by `±1`, and the points of `W − 0` are on exceptional orbits that are
boundary points, so `x* ∈ cl(SE*)`. -/
theorem not_finiteIndex_of_mem_orbitTypeCorners {x : X} (hsing : IsSingularOrbit G x)
    (hC : Quotient.mk (orbitRel G X) x ∈ orbitTypeCorners G X)
    (hSE : Quotient.mk (orbitRel G X) x ∉
      closure (Quotient.mk (orbitRel G X) '' {y | IsSpecialExceptionalOrbit G y}))
    {S : Set X} (hS : IsSlice G x S) {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X))
    (hx0 : e ⟨x, hS.mem⟩ = 0) :
    letI := orthogonalMulAction ρ
    ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → ¬(stabilizer (stabilizer G x) w).FiniteIndex := by
  let _ := orthogonalMulAction ρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨f, hf, hfs⟩ := hS.exists_isOpenEmbedding_orbitSpace e he
  have hfv : ∀ v, f (Quotient.mk _ v) = Quotient.mk (orbitRel G X) (e.symm v : X) := fun v => by
    rw [← hfs, e.apply_symm_apply]
  have hx : (e.symm 0 : X) = x := by rw [← hx0, e.symm_apply_apply]
  have hDK := dense_isLocallyEuclideanAt_of_isOpenEmbedding hD hf
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  have hHfin : ¬H.FiniteIndex := fun hfi =>
    (isPrincipalIsotropy_slice ρ e hG hX hS hρ he H hH).2.1.2 hfi hsing
  have hm3 := three_le_of_not_finiteIndex ρ hK hρ hDK H hH hHfin
  have hsmul_add : ∀ (k : stabilizer G x) (a b : EuclideanSpace ℝ (Fin m)),
      k • (a + b) = k • a + k • b := fun k a b => map_add (orthogonalOp ρ k) a b
  have hsmul_sub : ∀ (k : stabilizer G x) (a b : EuclideanSpace ℝ (Fin m)),
      k • (a - b) = k • a - k • b := fun k a b => map_sub (orthogonalOp ρ k) a b
  have hsmul_neg : ∀ (k : stabilizer G x) (a : EuclideanSpace ℝ (Fin m)),
      k • (-a) = -(k • a) := fun k a => map_neg (orthogonalOp ρ k) a
  have hinner : ∀ (k : stabilizer G x) (a b : EuclideanSpace ℝ (Fin m)),
      inner ℝ (k • a) (k • b) = inner ℝ a b := inner_orthogonalOp_apply ρ
  intro w hw0 hLfin
  set L := stabilizer (stabilizer G x) w
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw0)
  let P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun v =>
    v - (inner ℝ w v / ‖w‖ ^ 2) • w
  have hPw : ∀ v, inner ℝ w (P v) = 0 := fun v => by
    simp only [P, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hwn, sub_self]
  have hPv : ∀ v, v = P v + (inner ℝ w v / ‖w‖ ^ 2) • w := fun v => (sub_add_cancel _ _).symm
  have hfixP : ∀ k : stabilizer G x, k • w = w → ∀ y, k • y = y ↔ k • P y = P y := by
    intro k hk y
    simp only [P, hsmul_sub, h.smul_real_smul, hk, sub_left_inj]
  have hfinorb : ∀ y : EuclideanSpace ℝ (Fin m), (stabilizer (stabilizer G x) y).FiniteIndex →
      (orbit (stabilizer G x) y).Finite := fun y hy => by
    have : Finite (stabilizer G x ⧸ stabilizer (stabilizer G x) y) :=
      Subgroup.finiteIndex_iff_finite_quotient.1 hy
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (orbitEquivQuotientStabilizer _ y).symm)
  obtain ⟨r, -, eB, hB, heB⟩ := exists_ball_isSlice_orthogonal ρ hρ (hfinorb w hLfin)
  obtain ⟨fB, hfB, -⟩ := hB.exists_isOpenEmbedding_orbitSpace eB heB
  have hDL := dense_isLocallyEuclideanAt_of_isOpenEmbedding hDK hfB
  have := compactSpace_stabilizer (G := stabilizer G x) w
  have hLLie := isFiniteDimRealLieGroup_stabilizer hK w
  have hnt : ∃ (l : L) (v : EuclideanSpace ℝ (Fin m)), orthogonalOp (ρ.comp L.subtype) l v ≠ v := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨p, hp⟩, -⟩ := hH
    exact hHfin (hp ▸ Subgroup.finiteIndex_of_le (H := L) fun l hl => hc ⟨l, hl⟩ p)
  obtain ⟨-, htr⟩ := orthogonal_fixed_line (ρ.comp L.subtype) hLLie
    (hρ.comp continuous_subtype_val) hDL w hw0 (fun l => l.2) hnt
  have htrans : ∀ z z' : EuclideanSpace ℝ (Fin m), inner ℝ w z = 0 → inner ℝ w z' = 0 →
      ‖z‖ = ‖z'‖ → ∃ l ∈ L, l • z = z' := fun z z' hz hz' hzz' => by
    obtain ⟨l, hl⟩ := htr z z' hz hz' hzz'
    exact ⟨l, l.2, hl⟩
  have hscale : ∀ a b : EuclideanSpace ℝ (Fin m), a ≠ 0 → ‖(‖b‖ / ‖a‖) • a‖ = ‖b‖ :=
    fun a b ha => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 ha)]
  have hPinner : ∀ (c : ℝ) v, inner ℝ w (c • P v) = 0 := fun c v => by
    rw [inner_smul_right, hPw, mul_zero]
  by_cases hKw : ∀ k : stabilizer G x, k • w = w
  · obtain ⟨_, ⟨⟨q, rfl⟩, hb, hτ⟩⟩ := (Filter.frequently_iff.1 hC.2)
      (hf.isOpen_range.mem_nhds ⟨Quotient.mk _ 0, by rw [hfv, hx]⟩)
    induction q using Quotient.inductionOn with | h z => ?_
    rw [hfv] at hb hτ
    by_cases hz : P z = 0
    · refine hτ ?_
      have hzfix : ∀ k : stabilizer G x, k • z = z := fun k =>
        (hfixP k (hKw k) z).2 (by rw [hz, h.smul_zero])
      rw [orbitStructure_mk, orbitStructure_mk, orbitTypeOf, orbitTypeOf,
        stabilizer_coe_symm e hS he z,
        show stabilizer (stabilizer G x) z = ⊤ from eq_top_iff.2 fun k _ => hzfix k,
        map_subtype_top]
    refine mk_notMem_manifoldBoundary_of_isPrincipalOrbit hG hX hD ?_ hb
    rw [← isPrincipalOrbit_coe_symm_iff ρ e hG hX hS hρ he z]
    refine ⟨⟨z, rfl⟩, fun v => ?_⟩
    by_cases hv : P v = 0
    · refine ⟨1, ?_⟩
      rw [map_conj_one]
      exact fun k _ => (hfixP k (hKw k) v).2 (by rw [hv, h.smul_zero])
    obtain ⟨l, -, hl⟩ := htrans ((‖P v‖ / ‖P z‖) • P z) (P v) (hPinner _ z) (hPw v)
      (hscale _ _ hz)
    refine ⟨l, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k • P z = P z := (hfixP k (hKw k) z).1 hk
    refine (hfixP _ (hKw _) v).2 ?_
    change (l * k * l⁻¹) • P v = P v
    rw [← hl, mul_smul, mul_smul, inv_smul_smul, h.smul_real_smul, hk']
  push Not at hKw
  obtain ⟨k₁, hk₁⟩ := hKw
  have hpm : ∀ k : stabilizer G x, k • w = w ∨ k • w = -w := fun k => by
    have hP0 : P (k • w) = 0 := by
      by_contra hu
      have hw' : (stabilizer (stabilizer G x) (k • w)).FiniteIndex := by
        have : Finite (orbit (stabilizer G x) (k • w)) := by
          rw [orbit_smul]
          exact (hfinorb w hLfin).to_subtype
        exact Subgroup.finiteIndex_iff_finite_quotient.2
          (Finite.of_equiv _ (orbitEquivQuotientStabilizer _ (k • w)))
      have hfin' : (stabilizer (stabilizer G x) (P (k • w))).FiniteIndex :=
        Subgroup.finiteIndex_of_le (H := L ⊓ stabilizer (stabilizer G x) (k • w))
          fun k' hk' => (hfixP k' hk'.1 _).1 hk'.2
      refine infinite_setOf_inner_eq_zero_norm_eq hm3 hu (hPw _)
        ((hfinorb _ hfin').subset fun z hz => ?_)
      obtain ⟨l, -, hl⟩ := htrans (P (k • w)) z (hPw _) hz.1 hz.2.symm
      exact ⟨l, hl⟩
    have hc : |inner ℝ w (k • w) / ‖w‖ ^ 2| = 1 := by
      have := h.norm_smul_eq k w
      rw [hPv (k • w), hP0, zero_add, norm_smul, Real.norm_eq_abs] at this
      exact (mul_eq_right₀ (norm_ne_zero_iff.2 hw0)).1 this
    rcases abs_eq (zero_le_one' ℝ) |>.1 hc with h1 | h1
    · left
      rw [hPv (k • w), hP0, zero_add, h1, one_smul]
    · right
      rw [hPv (k • w), hP0, zero_add, h1, neg_one_smul]
  have hk₁' : k₁ • w = -w := (hpm k₁).resolve_left hk₁
  have hneg : ∀ k : stabilizer G x, k • w = -w → k • w ≠ w := fun k hk hk' => by
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← hk']
      rw [hk, add_neg_cancel]
    exact hw0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  obtain ⟨w₁, hw₁0, hww₁, -⟩ := exists_ne_zero_inner_eq_zero hm3 w w
  have hperp1 : inner ℝ w (k₁ • w₁) = 0 := by
    rw [show w = -(k₁ • w) by rw [hk₁', neg_neg], inner_neg_left, hinner, hww₁, neg_zero]
  obtain ⟨l₁, hl₁L, hl₁⟩ := htrans (k₁ • w₁) w₁ hperp1 hww₁ (h.norm_smul_eq k₁ w₁)
  set k₂ := l₁ * k₁
  have hk₂w₁ : k₂ • w₁ = w₁ := by rw [mul_smul, hl₁]
  have hk₂L : k₂ ∉ L := fun h' => hneg k₂ (by rw [mul_smul, hk₁', hsmul_neg,
    mem_stabilizer_iff.1 hl₁L]) (mem_stabilizer_iff.1 h')
  set H₁ := L ⊓ stabilizer (stabilizer G x) w₁
  have hwinner : inner ℝ w (w + w₁) = ‖w‖ ^ 2 := by
    rw [inner_add_right, hww₁, add_zero, real_inner_self_eq_norm_sq]
  have hp : stabilizer (stabilizer G x) (w + w₁) = H₁ := by
    ext k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have hk : k • w + k • w₁ = w + w₁ := by rw [← hsmul_add]; exact hk
      have hkw : k • w = w := by
        refine (hpm k).resolve_right fun hkw => hwn ?_
        have h1 := congrArg (inner ℝ w) hk
        have h2 : inner ℝ w (k • w₁) = 0 := by
          rw [show w = -(k • w) by rw [hkw, neg_neg], inner_neg_left, hinner, hww₁, neg_zero]
        rw [inner_add_right, h2, add_zero, hkw, inner_neg_right, hwinner,
          real_inner_self_eq_norm_sq] at h1
        linarith
      refine ⟨hkw, add_left_cancel (a := k • w) ?_⟩
      change k • w + k • w₁ = k • w + w₁
      rw [hk, hkw]
    · exact (hsmul_add k w w₁).trans (by rw [mem_stabilizer_iff.1 hk.1,
        mem_stabilizer_iff.1 hk.2])
  have hall : ∀ v : EuclideanSpace ℝ (Fin m),
      ∃ g : stabilizer G x, H₁.map (MulAut.conj g).toMonoidHom ≤ stabilizer _ v := by
    intro v
    by_cases hv : P v = 0
    · refine ⟨1, ?_⟩
      rw [map_conj_one]
      exact fun k hk => (hfixP k hk.1 v).2 (by rw [hv, h.smul_zero])
    obtain ⟨l, hlL, hl⟩ := htrans ((‖P v‖ / ‖w₁‖) • w₁) (P v)
      (by rw [inner_smul_right, hww₁, mul_zero]) (hPw v) (hscale _ _ hw₁0)
    refine ⟨l, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hlw : l • w = w := hlL
    have hkw : (l * k * l⁻¹) • w = w := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hlw.symm, mem_stabilizer_iff.1 hk.1, hlw]
    refine (hfixP _ hkw v).2 ?_
    rw [← hl, mul_smul, mul_smul, inv_smul_smul, h.smul_real_smul, mem_stabilizer_iff.1 hk.2]
  have hH₁ : IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H₁ :=
    ⟨⟨w + w₁, hp⟩, hall⟩
  have hne : w + w₁ ≠ 0 := fun h0 => hwn (by rw [← hwinner, h0, inner_zero_right])
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hw₁0⟩⟩
  have hH₁S : IsPrincipalIsotropy (stabilizer G x) h.sphere H₁ :=
    ⟨⟨h.sphereProj (w + w₁), by rw [h.stabilizer_sphereProj hne, hp]⟩,
      fun s => by rw [SubMulAction.stabilizer_of_subMul]; exact hall s⟩
  set s := h.sphereProj w₁
  have hs : stabilizer (stabilizer G x) s = stabilizer (stabilizer G x) w₁ :=
    h.stabilizer_sphereProj hw₁0
  have hnpS : ¬IsPrincipalOrbit (stabilizer G x) s := by
    rw [isPrincipalOrbit_iff_eq hH₁S (hs ▸ inf_le_right)]
    intro heq
    exact hk₂L (heq ▸ hs ▸ hk₂w₁ : k₂ ∈ H₁).1
  have hbd := (orthogonal_codimTwo_boundary ρ hK hρ hDK).1 s hnpS
  have hcl : ∀ t : ℝ, 0 < t → Quotient.mk (orbitRel G X) (e.symm (t • (s : _)) : X) ∈
      closure (Quotient.mk (orbitRel G X) '' {y | IsSpecialExceptionalOrbit G y}) := by
    intro t ht
    have hst : stabilizer (stabilizer G x) (t • (s : EuclideanSpace ℝ (Fin m))) =
        stabilizer (stabilizer G x) w₁ := by
      rw [stabilizer_orthogonal_smul ρ ht.ne', ← SubMulAction.stabilizer_of_subMul, hs]
    have hle : H₁ ≤ stabilizer (stabilizer G x) (t • (s : EuclideanSpace ℝ (Fin m))) :=
      hst ▸ inf_le_right
    have hE := (isExceptionalOrbit_coe_symm_iff ρ e hG hX hS hρ he _).1
      ((isExceptionalOrbit_iff hK hH₁ hle).2 ⟨fun hP => ?_,
        Subgroup.finiteIndex_of_le (H := L.subgroupOf _) fun k hk => ⟨hk, hst ▸ k.2⟩⟩)
    · refine mk_mem_closure_of_isExceptionalOrbit hG hX hD hE ?_
      rw [← hfv, mem_manifoldBoundary_iff_of_isOpenEmbedding hf]
      exact hbd t ht
    · rw [isPrincipalOrbit_iff_eq hH₁ hle] at hP
      exact hk₂L (hP ▸ hst ▸ hk₂w₁ : k₂ ∈ H₁).1
  have hc : Continuous fun t : ℝ =>
      Quotient.mk (orbitRel G X) (e.symm (t • (s : EuclideanSpace ℝ (Fin m))) : X) :=
    continuous_quotient_mk'.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_id.smul continuous_const)))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [zero_smul, hx] at ht
  exact hSE (closure_closure (s := Quotient.mk (orbitRel G X) ''
    {y | IsSpecialExceptionalOrbit G y}) ▸ mem_closure_of_tendsto ht
      (eventually_nhdsWithin_of_forall fun t ht => hcl t ht))

/-- **Lemma IV.8.4** (Bredon, *Introduction to Compact Transformation Groups*, p. 207). Let a
compact Lie group `G` act locally smoothly on a Hausdorff space `X` with preconnected orbit space,
and let the points of `X/G` with a neighbourhood homeomorphic to `ℝ²` be dense (`d = n - 2`). If
`x* ∈ C* − cl(SE*)`, then the dimension of the orbit `x*` is strictly smaller than that of any
other nearby orbit: some neighbourhood of `x*` in `X/G` contains no other orbit of dimension at
most `dim G(x)`. -/
theorem coveringDim_orbit_lt_of_mem_orbitTypeCorners {x : X}
    (hC : Quotient.mk (orbitRel G X) x ∈ orbitTypeCorners G X)
    (hSE : Quotient.mk (orbitRel G X) x ∉
      closure (Quotient.mk (orbitRel G X) '' {y | IsSpecialExceptionalOrbit G y})) :
    ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G X) x), ∀ y : X, Quotient.mk (orbitRel G X) y ∈ U →
      Quotient.mk (orbitRel G X) y ≠ Quotient.mk (orbitRel G X) x →
        coveringDim (orbit G x) < coveringDim (orbit G y) := by
  have hb := hC.1
  rw [manifoldBoundary_eq_codimTwo hG hX hD] at hb
  obtain ⟨x', hx', hxx'⟩ := hb.resolve_right hSE
  have horb : orbit G x' = orbit G x := orbit_eq_iff.2 (orbitRel_apply.1 (Quotient.exact hxx'))
  rw [← hxx'] at hC hSE ⊢
  rw [← horb]
  obtain ⟨S, hS⟩ := hX x'
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have hcore := not_finiteIndex_of_mem_orbitTypeCorners hG hX hD hx' hC hSE hS.1 hρ he hx0
  obtain ⟨f, hf, hfs⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hfv : ∀ v, f (Quotient.mk _ v) = Quotient.mk (orbitRel G X) (e.symm v : X) := fun v => by
    rw [← hfs, e.apply_symm_apply]
  have hx : (e.symm 0 : X) = x' := by rw [← hx0, e.symm_apply_apply]
  refine ⟨range f, hf.isOpen_range.mem_nhds ⟨Quotient.mk _ 0, by rw [hfv, hx]⟩, ?_⟩
  rintro y ⟨q, hq⟩ hne
  induction q using Quotient.inductionOn with | h w => ?_
  rw [hfv] at hq
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [hx] at hq
    exact hne hq.symm
  have horb' : orbit G y = orbit G (e.symm w : X) :=
    orbit_eq_iff.2 (orbitRel_apply.1 (Quotient.exact hq.symm))
  have hst := stabilizer_coe_symm e hS.1 he w
  rw [horb', coveringDim_orbit, coveringDim_orbit]
  refine coveringDim_quotient_lt_of_not_finiteIndex hG
    (TauCeti.isClosed_stabilizer (x := x') (continuous_id.smul continuous_const))
    (TauCeti.isClosed_stabilizer (x := (e.symm w : X)) (continuous_id.smul continuous_const))
    (hst ▸ Subgroup.map_subtype_le _) ?_
  rw [hst, subgroupOf_map_subtype_self]
  exact hcore w hw0

end Corners

end TopComb
