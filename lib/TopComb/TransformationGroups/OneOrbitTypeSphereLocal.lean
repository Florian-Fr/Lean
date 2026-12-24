module

public import TopComb.TransformationGroups.CodimensionOne
public import TopComb.TransformationGroups.ComplementaryDimensionLocal
public import TopComb.TransformationGroups.ConeModels
public import TopComb.TransformationGroups.OneOrbitTypeSphereRound

/-!
# Orthogonal representations with two orbit types

Let a compact Lie group `K` act on `ℝᵐ` through a continuous orthogonal representation `ρ` such that
all vectors that are not fixed lie on orbits of one type. This is the linear part of Corollary
IV.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p.
200. Let `W` be the orthogonal complement of the fixed vectors.

* `TopComb.forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker`: a representation with one orbit type
  on the unit sphere is transitive there, or the isotropy groups of all nonzero vectors are equal to
  the kernel `N`, and `K/N` is finite, `S¹`, the normalizer of `S¹` in `S³` or `S³`;
* `TopComb.exists_homeomorph_euclideanHalfSpace_of_transitive`: if `K` is transitive on the unit
  sphere of `W`, then `ℝᵐ/K` is a half-space whose boundary consists of the fixed vectors.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction TopComb.Cech TopComb.RankOne Metric Module

open scoped Pointwise Quaternion Manifold ContDiff

namespace TopComb

section Sphere

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {c : ℕ}
  (σ : K →* Matrix.orthogonalGroup (Fin c) ℝ)

omit [TopologicalSpace K] [CompactSpace K] in
/-- The kernel of an orthogonal representation consists of the elements fixing every vector. -/
theorem mem_ker_iff_forall_orthogonalOp_eq (k : K) :
    k ∈ σ.ker ↔ ∀ v, orthogonalOp σ k v = v := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h v
    have : orthogonalOp σ k = orthogonalOp σ 1 := by
      unfold orthogonalOp
      rw [h, map_one]
    rw [this, orthogonalOp_one]
    rfl
  · intro h
    apply Subtype.ext
    apply (Matrix.toEuclideanCLM (n := Fin c) (𝕜 := ℝ)).injective
    refine ContinuousLinearMap.ext fun v => ?_
    refine (h v).trans ?_
    simp

/-- **A faithful orthogonal representation with one orbit type on the unit sphere.** Let a compact
Lie group `K` act on `ℝⁿ⁺¹` through a faithful orthogonal representation with precisely one orbit
type on the unit sphere. Then `K` is transitive on the unit sphere, or it acts freely there and is
finite or isomorphic to `S¹`, to the normalizer of `S¹` in `S³` or to `S³`. -/
theorem forall_exists_orthogonalOp_eq_or_free_of_injective {n : ℕ}
    (σ : K →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hσ : Continuous σ)
    (hinj : Function.Injective σ)
    (hone : letI := orthogonalMulAction σ
      ∀ u v : EuclideanSpace ℝ (Fin (n + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
        orbitTypeOf K u = orbitTypeOf K v) :
    (∀ u v : EuclideanSpace ℝ (Fin (n + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
        ∃ k : K, orthogonalOp σ k u = v) ∨
      ((∀ (k : K) (u : EuclideanSpace ℝ (Fin (n + 1))), ‖u‖ = 1 → orthogonalOp σ k u = u →
          k = 1) ∧
        (Finite K ∨ Nonempty (K ≃ₜ* circleSubgroup) ∨ Nonempty (K ≃ₜ* normalizerCircle) ∨
          Nonempty (K ≃ₜ* unitary ℍ[ℝ]))) := by
  let _ := orthogonalMulAction σ
  have := continuousSMul_orthogonalMulAction σ hσ
  set h := isLinearIsometricAction_orthogonalMulAction σ
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  let _ : MulAction K (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    inferInstanceAs (MulAction K h.sphere)
  have : ContinuousSMul K (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    inferInstanceAs (ContinuousSMul K h.sphere)
  have hsmul : ∀ (l : K) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ((l • x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1))) =
        orthogonalOp σ l x := fun _ _ => rfl
  -- an element acting trivially on the unit sphere acts trivially on all vectors
  have hunit : ∀ l : K, (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, l • x = x) →
      l = 1 := by
    intro l hl
    refine (injective_iff_map_eq_one σ).1 hinj l
      ((mem_ker_iff_forall_orthogonalOp_eq σ l).2 fun v => ?_)
    by_cases hv : v = 0
    · rw [hv, map_zero]
    · have := congrArg Subtype.val (hl ⟨‖v‖⁻¹ • v, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv⟩)
      rw [hsmul, map_smul] at this
      exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hv)) this
  have : FaithfulSMul K (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨fun {a b} hab =>
    (inv_mul_eq_one.1 (hunit (b⁻¹ * a) fun x => by rw [mul_smul, hab, inv_smul_smul])).symm⟩
  have hls : IsLocallySmooth K (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isLocallySmooth_orthogonalSphere σ hK hσ
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (n + 1))) zero_le_one
  have hstab : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      stabilizer K x = stabilizer K (x : EuclideanSpace ℝ (Fin (n + 1))) := fun x =>
    Subgroup.ext fun l => Subtype.ext_iff
  have hH : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      IsOrbitOfType (orbit K x) (stabilizer K v₀) := fun x => by
    refine orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ?_
    change OrbitType.mk (stabilizer K x) = _
    rw [hstab]
    exact hone x v₀ (mem_sphere_zero_iff_norm.1 x.2) hv₀
  refine (isTransitive_or_free_sphere hK hE hls hH).imp (fun htr u v hu hv => ?_) fun hfree =>
    ⟨fun k u hu hk => hfree k ⟨u, by simpa using hu⟩ (Subtype.ext hk),
      finite_or_nonempty_continuousMulEquiv_of_free_sphere hK hE hfree⟩
  obtain ⟨l, hl⟩ : (⟨v, by simpa using hv⟩ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∈
      orbit K ⟨u, by simpa using hu⟩ := htr _ ▸ mem_univ _
  exact ⟨l, congrArg Subtype.val hl⟩

/-- **An orthogonal representation with one orbit type on the unit sphere.** Let a compact Lie group
`K` act on `ℝᶜ` through a continuous orthogonal representation `σ` such that all unit vectors lie on
orbits of one type. Then `K` is transitive on the unit sphere, or the isotropy group of every
nonzero vector is the kernel `N` of `σ`, and `K/N` is finite or isomorphic to `S¹`, to the
normalizer of `S¹` in `S³` or to `S³`. -/
theorem forall_exists_orthogonalOp_eq_or_stabilizer_eq_ker (hσ : Continuous σ)
    (hone : letI := orthogonalMulAction σ
      ∀ u v : EuclideanSpace ℝ (Fin c), ‖u‖ = 1 → ‖v‖ = 1 → orbitTypeOf K u = orbitTypeOf K v) :
    letI := orthogonalMulAction σ
    (∀ u v : EuclideanSpace ℝ (Fin c), ‖u‖ = 1 → ‖v‖ = 1 → ∃ k : K, orthogonalOp σ k u = v) ∨
      ((∀ u : EuclideanSpace ℝ (Fin c), u ≠ 0 → stabilizer K u = σ.ker) ∧
        (Finite (K ⧸ σ.ker) ∨ Nonempty (K ⧸ σ.ker ≃ₜ* circleSubgroup) ∨
          Nonempty (K ⧸ σ.ker ≃ₜ* normalizerCircle) ∨
          Nonempty (K ⧸ σ.ker ≃ₜ* unitary ℍ[ℝ]))) := by
  let _ := orthogonalMulAction σ
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · refine Or.inl fun u _ hu => ?_
    rw [Subsingleton.elim u 0, norm_zero] at hu
    exact absurd hu zero_ne_one
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  -- the image `L` of `K` acts effectively
  have hLc : IsCompact (σ.range : Set (Matrix.orthogonalGroup (Fin (n + 1)) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact isCompact_range hσ
  have : CompactSpace σ.range := isCompact_iff_compactSpace.1 hLc
  have hop : ∀ (k : K) (v : EuclideanSpace ℝ (Fin (n + 1))),
      orthogonalOp σ.range.subtype (σ.rangeRestrict k) v = orthogonalOp σ k v := fun _ _ => rfl
  have hone' : letI := orthogonalMulAction σ.range.subtype
      ∀ u v : EuclideanSpace ℝ (Fin (n + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
        orbitTypeOf σ.range u = orbitTypeOf σ.range v := by
    let _ := orthogonalMulAction σ.range.subtype
    intro u v hu hv
    obtain ⟨k, hk⟩ := orbitType_mk_eq_mk_iff.1 (hone u v hu hv)
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at hk
    rw [← orbitTypeOf_smul σ.range (σ.rangeRestrict k) u]
    refine congrArg OrbitType.mk (Subgroup.ext fun l => ?_)
    obtain ⟨g, rfl⟩ := σ.rangeRestrict_surjective l
    exact SetLike.ext_iff.1 hk g
  rcases forall_exists_orthogonalOp_eq_or_free_of_injective σ.range.subtype
    (isFiniteDimRealLieGroup_of_isClosed hLc.isClosed) continuous_subtype_val
    σ.range.subtype_injective hone' with htr | ⟨hfree, hlist⟩
  · refine Or.inl fun u v hu hv => ?_
    obtain ⟨l, hl⟩ := htr u v hu hv
    obtain ⟨g, rfl⟩ := σ.rangeRestrict_surjective l
    exact ⟨g, hl⟩
  · refine Or.inr ⟨fun u hu => ?_, ?_⟩
    · rw [← stabilizer_inv_norm_smul σ hu]
      refine le_antisymm (fun k hk => ?_) fun k hk =>
        (mem_ker_iff_forall_orthogonalOp_eq σ k).1 hk _
      exact congrArg Subtype.val
        (hfree (σ.rangeRestrict k) (‖u‖⁻¹ • u) (norm_smul_inv_norm (𝕜 := ℝ) hu) hk)
    · obtain ⟨f⟩ := nonempty_quotient_continuousMulEquiv (ψ := σ.rangeRestrict)
        (hσ.subtype_mk _) σ.rangeRestrict_surjective (MonoidHom.ker_rangeRestrict σ)
      exact hlist.imp (fun h => @Finite.of_equiv _ _ h f.toEquiv.symm)
        (Or.imp (fun ⟨e⟩ => ⟨f.trans e⟩) (Or.imp (fun ⟨e⟩ => ⟨f.trans e⟩) fun ⟨e⟩ => ⟨f.trans e⟩))

/-- **The orbit space of a representation transitive on the unit sphere of `W`.** Let a compact
group `K` act on `ℝᵐ` through a continuous orthogonal representation `ρ`, let `W ≠ 0` be the
orthogonal complement of the `b`-dimensional space of fixed vectors, and let `K` be transitive on
the unit sphere of `W`. Then `ℝᵐ/K ≅ [0, ∞) × ℝᵇ` is a half-space, and its boundary hyperplane
consists of the fixed vectors. -/
theorem exists_homeomorph_euclideanHalfSpace_of_transitive {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    {u₀ : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))} (hu₀ : ‖u₀‖ = 1)
    (htr : ∀ u w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), ‖u‖ = 1 → ‖w‖ = 1 →
      ∃ k : K, orthogonalOp (orthogonalFixedComplRep ρ) k u = w) :
    letI := orthogonalMulAction ρ
    ∃ e : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) ≃ₜ
        EuclideanHalfSpace (finrank ℝ (orthogonalFixed ρ) + 1),
      ∀ v, (e (Quotient.mk _ v)).1 0 = 0 ↔ v ∈ orthogonalFixed ρ := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have := continuousSMul_orthogonalMulAction _ (continuous_orthogonalFixedComplRep ρ hρ)
  set h := isLinearIsometricAction_orthogonalMulAction (orthogonalFixedComplRep ρ)
  have : Nonempty h.sphere := ⟨⟨u₀, h.mem_sphere_iff.2 hu₀⟩⟩
  have : Nonempty (orbitRel.Quotient K h.sphere) := ⟨Quotient.mk _ ⟨u₀, h.mem_sphere_iff.2 hu₀⟩⟩
  have : Subsingleton (orbitRel.Quotient K h.sphere) := ⟨fun p q => by
    induction p using Quotient.inductionOn with | h p => ?_
    induction q using Quotient.inductionOn with | h q => ?_
    obtain ⟨k, hk⟩ := htr q p (h.norm_coe_sphere q) (h.norm_coe_sphere p)
    exact Quotient.sound ⟨k, Subtype.ext hk⟩⟩
  let e₁ : orbitRel.Quotient K (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) ≃ₜ
      EuclideanHalfSpace (0 + 1) := h.coneHomeomorph.trans
    (OpenCone.homeomorphNNRealOfSubsingleton.trans nnrealHomeomorphEuclideanHalfSpace)
  have he₁ : ∀ v, (e₁ (Quotient.mk _ v)).1 0 = ‖v‖ := fun v => by
    change ((OpenCone.radius (h.coneHomeomorph (Quotient.mk _ v)) : NNReal) : ℝ) = ‖v‖
    rw [h.coneHomeomorph_mk, OpenCone.radius_mk, coe_nnNorm]
  suffices H : ∀ b, 0 + finrank ℝ (orthogonalFixed ρ) = b →
      ∃ e : orbitRel.Quotient K (EuclideanSpace ℝ (Fin m)) ≃ₜ EuclideanHalfSpace (b + 1),
        ∀ v, (e (Quotient.mk _ v)).1 0 = 0 ↔ v ∈ orthogonalFixed ρ from H _ (Nat.zero_add _)
  rintro _ rfl
  refine ⟨(orthogonalFixedHomeomorph ρ hρ).symm.trans
    ((e₁.prodCongr (Homeomorph.refl _)).trans (euclideanHalfSpaceAppend 0 _)), fun v => ?_⟩
  set p := (orthogonalFixedSplit ρ).symm v with hp
  have h1 : (((orthogonalFixedHomeomorph ρ hρ).symm.trans ((e₁.prodCongr (Homeomorph.refl _)).trans
      (euclideanHalfSpaceAppend 0 _))) (Quotient.mk _ v)).1 0 = ‖p.1‖ :=
    (euclideanAppend_apply_zero (j := 0)
      ((e₁ (Quotient.mk _ p.1)).1, p.2)).trans (he₁ _)
  rw [h1, norm_eq_zero, mem_orthogonalFixed]
  have hv : v = orthogonalFixedSplit ρ p := ((orthogonalFixedSplit ρ).apply_symm_apply v).symm
  constructor
  · intro h0 k
    rw [hv, orthogonalOp_orthogonalFixedSplit_eq_iff, h0, map_zero]
  · intro hfix
    refine eq_zero_of_forall_orthogonalOp_complRep_eq ρ fun k => ?_
    rw [← orthogonalOp_orthogonalFixedSplit_eq_iff, ← hv]
    exact hfix k

omit [TopologicalSpace K] [CompactSpace K] in
/-- On `W`, in the coordinates of its standard orthonormal basis, `ρ` is given by
`orthogonalFixedComplRep ρ`. -/
theorem orthogonalOp_repr_symm {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (k : K)
    (u : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) :
    orthogonalOp ρ k ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm u) =
      ((stdOrthonormalBasis ℝ (orthogonalFixed ρ)ᗮ).repr.symm
        (orthogonalOp (orthogonalFixedComplRep ρ) k u) : EuclideanSpace ℝ (Fin m)) := by
  have h := orthogonalOp_orthogonalFixedSplit ρ k (u, 0)
  rwa [orthogonalFixedSplit_apply, orthogonalFixedSplit_apply, map_zero, Submodule.coe_zero,
    add_zero, add_zero] at h

/-- The unit sphere of a subspace `W` of `ℝᵐ`, in the coordinates of an orthonormal basis. -/
def submoduleSphereHomeomorph {m d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (T : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      {w : EuclideanSpace ℝ (Fin m) | w ∈ W ∧ ‖w‖ = 1} where
  toFun u := ⟨T.symm u, Submodule.coe_mem _,
    (T.symm.norm_map u).trans (norm_eq_of_mem_sphere u)⟩
  invFun w := ⟨T ⟨w, w.2.1⟩, mem_sphere_zero_iff_norm.2 ((T.norm_map _).trans w.2.2)⟩
  left_inv u := Subtype.ext (T.apply_symm_apply u)
  right_inv w := Subtype.ext
    (congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin m))) (T.symm_apply_apply ⟨w, w.2.1⟩))
  continuous_toFun := (continuous_subtype_val.comp
    (T.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (T.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

end Sphere

end TopComb
