module

public import TopComb.Dimension.Sphere
public import TopComb.EquivariantHomotopy.SphereDegreesLie.UnitSphereComplex
public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.ComplexOrientation
public import TopComb.EquivariantHomotopy.DegreeCongruences.WeylSphereMaps
public import TopComb.EquivariantHopf.CircleTargets.FreePair
public import TopComb.EquivariantHopf.OrientedEquivalences.UnitaryHopf
public import TopComb.EquivariantRetracts.StrataExtension.SphereExtension

/-!
# The unit sphere of a unitary representation of a compact Lie group and its fixed point spheres

Let `ρ : G → U(V)` be a continuous unitary representation of a compact Lie group on a
finite-dimensional complex vector space, and `H` a closed subgroup with finite `WH = NH/H`.

* `TopComb.UnitaryRep.continuousSMul_sphere`, `isGENR_sphere`, `exists_extension_sphere`: the unit
  sphere `S(V)` is a `G`-ENR, and equivariant maps on closed subspaces extend if the target is
  sufficiently connected.
* `TopComb.UnitaryRep.homotopic_id_weylTranslation`: `WH` acts on `S(V)^H` by maps homotopic to the
  identity.
* `TopComb.UnitaryRep.exists_weylComplex`: `S(V)^H` and its subspace of points with isotropy group
  larger than `H` form a relative `WH`-complex with free cells of dimension at most `dim S(V^H)`.
* `TopComb.UnitaryRep.exists_weylMap`: the realization of degrees by `WH`-maps
  `S(V)^H → S(W)^H` which are given on the points with larger isotropy group.

This is used for T. tom Dieck, *Transformation Groups*, II (5.17), pp. 137–138.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric Module MulAction Topology TauCeti

namespace TopComb.UnitaryRep

open TopologicalSpace (IsConnBelow)
open HomotopyRep HomotopySphere

attribute [local instance] InnerProductSpace.complexToReal

local notation "I" => unitInterval

/-! ### The unit sphere as a `G`-space -/

section Sphere

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : G →* (V ≃ₗᵢ[ℂ] V))

/-- The real representation underlying a unitary representation. -/
def realRepresentation : Representation ℝ G V where
  toFun g := (realIsometry (ρ g)).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext fun v ↦ by
    change ρ 1 v = v
    rw [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun v ↦ by
    change ρ (g * h) v = ρ g (ρ h v)
    rw [map_mul]
    rfl

/-- The action of `G` on the underlying real vector space is the given one. -/
theorem realRepresentation_apply (g : G) (v : V) : realRepresentation ρ g v = ρ g v := rfl

/-- The real dimension of `V^H`, for the underlying real representation. -/
theorem finrank_repFixedSpace (H : Subgroup G) :
    finrank ℝ (repFixedSpace (realRepresentation ρ) H) = realDim ρ H := by
  let e : repFixedSpace (realRepresentation ρ) H ≃ₗ[ℝ] fixed ρ H :=
    { toFun := fun v ↦ ⟨v, (mem_repFixedSpace _).1 v.2⟩
      invFun := fun v ↦ ⟨v, (mem_repFixedSpace _).2 v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

variable {ρ} [TopologicalSpace G]

/-- The action on the unit sphere of a continuous unitary representation is continuous. -/
theorem continuousSMul_sphere (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    ContinuousSMul G (Sphere ρ) :=
  ⟨(hρ.comp (continuous_fst.prodMk (Sphere.continuous_coe.comp continuous_snd))).subtype_mk _⟩

variable [FiniteDimensional ℂ V]

/-- The unit sphere of a unitary representation of a compact group is a `G`-ENR. -/
theorem isGENR_sphere [IsTopologicalGroup G] [CompactSpace G]
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) : IsGENR G (Sphere ρ) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  exact isGENR_unitSphere (realRepresentation ρ) (fun g v ↦ (ρ g).norm_map v) hρ

/-- **Extension of equivariant maps on `S(V)`.** Let `A` be a closed invariant subspace of the unit
sphere `S(V)` of a unitary representation of a compact Lie group which is a `G`-ENR. For the
isotropy groups `K` of the points outside `A` let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for
`i < dim_ℝ V^K - 1`. Then each equivariant map `A → Y` extends to `S(V)`. -/
theorem exists_extension_sphere [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (A : SubMulAction G (Sphere ρ)) (hA : IsClosed (A : Set (Sphere ρ)))
    (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, IsConnBelow (realDim ρ (stabilizer G x) - 1) (fixedPoints (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(Sphere ρ, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine exists_extension_unitSphere hG (realRepresentation ρ) (fun g v ↦ (ρ g).norm_map v) hρ A hA
    hAG (fun x hx ↦ ⟨(hY x hx).1, fun y k hk ↦ (hY x hx).2 y k (hk.trans_le ?_)⟩) f hf
  exact (Nat.sub_le _ _).trans (Nat.sub_le_sub_right (finrank_repFixedSpace ρ _).le 1)

end Sphere

/-! ### The fixed point spheres -/

section Fixed

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- The unit sphere of `V^H` has the homotopy type of a sphere of dimension `dim_ℝ V^H - 1`. -/
theorem hasIndex_fixedPoints_sphere (H : Subgroup G) {n : ℕ} (hn : realDim ρ H = n) :
    HasIndex (fixedPoints H (Sphere ρ)) n := by
  have : FiniteDimensional ℝ (fixed ρ H) := FiniteDimensional.complexToReal _
  obtain ⟨e⟩ := RadialMap.hasIndex_sphere (E := fixed ρ H) hn
  exact ⟨(fixedSphereHomeomorph ρ H).symm.toHomotopyEquiv.trans e⟩

/-- `S(V)^H` is `(dim_ℝ V^H - 2)`-connected and nonempty if `V^H ≠ 0`. -/
theorem isConnBelow_fixedPoints_sphere {H : Subgroup G} (hn : 0 < realDim ρ H) :
    IsConnBelow (realDim ρ H - 1) (fixedPoints H (Sphere ρ)) := by
  have : FiniteDimensional ℝ (fixed ρ H) := FiniteDimensional.complexToReal _
  exact (IsConnBelow.homeomorph_iff (fixedSphereHomeomorph ρ H) _).1
    (isConnBelow_sphere_of_finrank (V := fixed ρ H) (Nat.sub_lt hn one_pos))

/-- `S(V)^H` is a target for the obstruction theory in degree `dim_ℝ V^H - 1 ≥ 1`. -/
theorem cyclicTarget_fixedPoints_sphere {H : Subgroup G} {m : ℕ} (hm : realDim ρ H = m + 2) :
    CyclicTarget (fixedPoints H (Sphere ρ)) m := by
  have h1 := isConnBelow_fixedPoints_sphere (ρ := ρ) (H := H) (by omega)
  have := h1.1
  exact .of_homotopy (fun k hk y ↦ h1.2 y k (by omega)) fun y ↦
    (hasIndex_fixedPoints_sphere H hm).nonempty_homotopyGroup_mulEquiv y

end Fixed

/-! ### The action of the Weyl group -/

section Weyl

/-- A complex linear isometry of a finite-dimensional space induces a map of the unit sphere which
is homotopic to the identity. -/
theorem homotopic_id_sphere_of_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F ≃ₗᵢ[ℂ] F) (f : C(sphere (0 : F) 1, sphere (0 : F) 1))
    (hf : ∀ x, (f x : F) = T x) : f.Homotopic (.id _) := by
  obtain ⟨H, h0, h1, hH⟩ := exists_equivariant_linearEquiv_homotopy (G := Unit)
    (Representation.trivial ℂ Unit F) (Representation.trivial ℂ Unit F) T.toLinearEquiv (.refl ℂ F)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hne (p : I × sphere (0 : F) 1) : H (p.1, p.2) ≠ 0 := by
    obtain ⟨e, he, -⟩ := hH p.1
    rw [he]
    exact fun h ↦ ne_zero_of_mem_unit_sphere p.2 (e.map_eq_zero_iff.1 h)
  have hc : Continuous fun p : I × sphere (0 : F) 1 ↦ H (p.1, (p.2 : F)) := by fun_prop
  have hu (v : F) (hv : ‖v‖ = 1) : ‖v‖⁻¹ • v = v := by rw [hv, inv_one, one_smul]
  exact ⟨{
    toFun := fun p ↦ ⟨‖H (p.1, (p.2 : F))‖⁻¹ • H (p.1, (p.2 : F)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (hc.norm.inv₀ fun p ↦ norm_ne_zero_iff.2 (hne p)).smul hc
    map_zero_left := fun x ↦ Subtype.ext (by
      change ‖H (0, (x : F))‖⁻¹ • H (0, (x : F)) = f x
      rw [h0, hf]
      exact hu _ ((T.norm_map _).trans (norm_eq_of_mem_sphere x)))
    map_one_left := fun x ↦ Subtype.ext (by
      change ‖H (1, (x : F))‖⁻¹ • H (1, (x : F)) = x
      rw [h1]
      exact hu _ (norm_eq_of_mem_sphere x)) }⟩

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- The homeomorphism `S(V)^H ≅ S(V^H)` does not change the vectors. -/
theorem coe_fixedSphereHomeomorph_symm (H : Subgroup G) (x : fixedPoints H (Sphere ρ)) :
    (((fixedSphereHomeomorph ρ H).symm x : fixed ρ H) : V) = (x : Sphere ρ) := rfl

/-- The identification of `S(V)^H` with `S(V^H)` is `WH`-equivariant. -/
theorem fixedSphereHomeomorph_symm_smul (H : Subgroup G) (w : NormalizerQuotient H)
    (x : fixedPoints H (Sphere ρ)) :
    ((fixedSphereHomeomorph ρ H).symm (w • x) : fixed ρ H) =
      weylRep ρ H w ((fixedSphereHomeomorph ρ H).symm x : fixed ρ H) := by
  induction w using QuotientGroup.induction_on with | H n =>
  refine Subtype.ext ?_
  exact (coe_weylRep_mk ρ H n ((fixedSphereHomeomorph ρ H).symm x)).symm

variable [FiniteDimensional ℂ V] [TopologicalSpace G] [IsTopologicalGroup G]
  [ContinuousSMul G (Sphere ρ)]

/-- **The Weyl group acts on `S(V)^H` by maps homotopic to the identity**, for a unitary
representation `V`. -/
theorem homotopic_id_weylTranslation {H : Subgroup G} (w : NormalizerQuotient H) :
    (translation (fixedPoints H (Sphere ρ)) w).Homotopic (.id _) := by
  let e := (fixedSphereHomeomorph ρ H).symm
  let t := translation (fixedPoints H (Sphere ρ)) w
  have h := homotopic_id_sphere_of_isometry (weylRep ρ H w)
    ((⟨e, e.continuous⟩ : C(_, _)).comp (t.comp ⟨e.symm, e.symm.continuous⟩)) fun x ↦
      (fixedSphereHomeomorph_symm_smul H w (e.symm x)).trans
        (congrArg (fun y : sphere (0 : fixed ρ H) 1 ↦ weylRep ρ H w y) (e.apply_symm_apply x))
  have h1 := ((ContinuousMap.Homotopic.refl ⟨e.symm, e.symm.continuous⟩).comp h).comp
    (ContinuousMap.Homotopic.refl ⟨e, e.continuous⟩)
  convert h1 using 1
  · refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
    change _ = ((e.symm (e (t (e.symm (e x)))) : fixedPoints H (Sphere ρ)) : Sphere ρ)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
    change _ = ((e.symm (e x) : fixedPoints H (Sphere ρ)) : Sphere ρ)
    rw [e.symm_apply_apply]
    rfl

/-- The Weyl group `WH` acts trivially on the cohomology of `S(V)^H`. -/
theorem integralPullback_weylTranslation {H : Subgroup G} (w : NormalizerQuotient H) (n : ℕ)
    (u : integralCohomology (fixedPoints H (Sphere ρ)) n) :
    integralPullback (translation (fixedPoints H (Sphere ρ)) w) n u = u := by
  rw [integralPullback_eq_of_homotopic (homotopic_id_weylTranslation w), integralPullback_id]

end Weyl

/-! ### The relative complex -/

section Complex

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

variable (ρ) in
/-- The points of `S(V)^H` with isotropy group larger than `H`. -/
def singularPart (H : Subgroup G) : Set (fixedPoints H (Sphere ρ)) :=
  {y | stabilizer G (y : Sphere ρ) ≠ H}

/-- **The fixed point sphere `S(V)^H` as a relative complex for finite `WH`.** Let `V` be a unitary
representation of the compact Lie group `G` and `H` a closed subgroup with finite `WH`. The space
`S(V)^H` and its subspace `D` of points with isotropy group larger than `H` form a relative
`WH`-complex with cells of dimension at most `dim_ℝ V^H - 1`, and `WH` acts freely outside `D`. If
`dim_ℝ V^L ≤ q` for the isotropy groups `L > H`, `q > 0`, then `H^q(D; ℤ) = 0`. -/
theorem exists_weylComplex (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hW : Finite (NormalizerQuotient H)) :
    ∃ C : RelGCWComplex.{0, 0} (NormalizerQuotient H)
        (univ : Set (fixedPoints H (Sphere ρ))) (singularPart ρ H),
      univ ⊆ C.skeletonLT (realDim ρ H) ∧
      (∀ y ∉ singularPart ρ H, stabilizer (NormalizerQuotient H) y = ⊥) ∧
      ∀ q, 0 < q → (∀ y ∈ singularPart ρ H, realDim ρ (stabilizer G (y : Sphere ρ)) ≤ q) →
        IsZero (integralCohomology (singularPart ρ H) q) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have := discreteTopology_normalizerQuotient hH
  have := continuousSMul_sphere hρ
  have hM := isGENR_sphere hρ
  have := hM.isENR.metrizableSpace
  let ℒ : Set (Subgroup G) := {L | ∃ x ∈ fixedPoints H (Sphere ρ), stabilizer G x = L}
  have hℒ : ℒ.Finite := finite_isotropyGroups_fixedPoints hH hW
    (fun x ↦ isClosed_stabilizer_of_continuousSMul x) (hM.finite_range_orbitTypeOf hG)
  have := hℒ.to_subtype
  let E := fixed ρ H
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let S : ℒ → Submodule ℝ E := fun L ↦ ((fixed ρ L.1).comap E.subtype).restrictScalars ℝ
  let e := (fixedSphereHomeomorph ρ H).symm
  have hS (x : fixedPoints H (Sphere ρ)) (L : ℒ) :
      (e x : E) ∈ S L ↔ L.1 ≤ stabilizer G (x : Sphere ρ) :=
    ⟨fun h g hg ↦ Sphere.ext (h g hg), fun h g hg ↦ congrArg Subtype.val (h hg)⟩
  let _ : DistribMulAction (NormalizerQuotient H) E :=
    { smul := fun w v ↦ weylRep ρ H w v
      one_smul := fun v ↦ by
        change weylRep ρ H 1 v = v
        rw [map_one]
        rfl
      mul_smul := fun w w' v ↦ by
        change weylRep ρ H (w * w') v = weylRep ρ H w (weylRep ρ H w' v)
        rw [map_mul]
        rfl
      smul_zero := fun w ↦ map_zero (weylRep ρ H w)
      smul_add := fun w ↦ map_add (weylRep ρ H w) }
  have : SMulCommClass (NormalizerQuotient H) ℝ E :=
    ⟨fun w c v ↦ (realIsometry (weylRep ρ H w)).map_smul c v⟩
  have hDcl : IsClosed (singularPart ρ H) := by
    have h1 : singularPart ρ H = ⋃ L ∈ {L ∈ ℒ | L ≠ H},
        {y : fixedPoints H (Sphere ρ) | ∀ l ∈ L, l • (y : Sphere ρ) = y} := by
      ext y
      refine ⟨fun hy ↦ mem_iUnion₂.2 ⟨_, ⟨⟨y, y.2, rfl⟩, hy⟩, fun l hl ↦ hl⟩, fun hy ↦ ?_⟩
      obtain ⟨L, ⟨⟨x, hx, rfl⟩, hLK⟩, hy⟩ := mem_iUnion₂.1 hy
      intro hyK
      exact hLK (le_antisymm (fun l hl ↦ hyK.le (hy l hl)) fun k hk ↦ hx ⟨k, hk⟩)
    rw [h1]
    refine (hℒ.subset (sep_subset _ _)).isClosed_biUnion fun L _ ↦ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_subtype_val
  have hDinv (w : NormalizerQuotient H) (y : fixedPoints H (Sphere ρ))
      (hy : y ∈ singularPart ρ H) : w • y ∈ singularPart ρ H := by
    induction w using QuotientGroup.induction_on with | H n =>
    refine fun h2 ↦ hy ?_
    have h3 : stabilizer G ((n : G) • (y : Sphere ρ)) = H := h2
    have h4 := stabilizer_smul_eq_stabilizer_map_conj (n : G)⁻¹ ((n : G) • (y : Sphere ρ))
    rw [inv_smul_smul, h3] at h4
    rw [h4]
    exact map_conj_eq_of_mem_normalizer (inv_mem n.2)
  obtain ⟨C, hC1, hC2⟩ := UnitSphere.exists_relGCWComplex (G := NormalizerQuotient H) (E := E)
    (fun w v ↦ (weylRep ρ H w).norm_map v) e (fixedSphereHomeomorph_symm_smul H) S hDcl hDinv
    fun x y h hx hy ↦ hx (le_antisymm (fun _ hg ↦ hy.le ((hS _ ⟨_, x, x.2, rfl⟩).1
      ((h _).1 ((hS _ _).2 le_rfl)) hg)) fun k hk ↦ x.2 ⟨k, hk⟩)
  refine ⟨C, hC1, fun y hy ↦ ?_, fun q hq h ↦ hC2 q hq fun y hy ↦
    ⟨⟨_, y, y.2, rfl⟩, (hS _ _).2 le_rfl, le_trans ?_ (h y hy)⟩⟩
  · rw [eq_bot_iff]
    intro w hw
    induction w using QuotientGroup.induction_on with | H n =>
    have h3 : (n : G) • (y : Sphere ρ) = y := congrArg Subtype.val hw
    have h4 : (n : G) ∈ H := (not_not.1 hy).le h3
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 h4)
  · have : FiniteDimensional ℝ (fixed ρ (stabilizer G (y : Sphere ρ))) :=
      FiniteDimensional.complexToReal _
    let L : S ⟨_, y, y.2, rfl⟩ →ₗ[ℝ] fixed ρ (stabilizer G (y : Sphere ρ)) :=
      { toFun := fun v ↦ ⟨(v : E), v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := L) fun v v' h ↦
      Subtype.ext (Subtype.ext (congrArg
        (fun z : fixed ρ (stabilizer G (y : Sphere ρ)) ↦ (z : V)) h))

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {σ : G →* (W ≃ₗᵢ[ℂ] W)}

omit [TopologicalSpace G] [CompactSpace G] in
/-- If `H` is an isotropy group of `S(V)` and `L` is larger, then `dim V^L < dim V^H`. -/
theorem realDim_lt_of_lt {x : Sphere ρ} {L : Subgroup G} (hL : stabilizer G x < L) :
    realDim ρ L < realDim ρ (stabilizer G x) := by
  have h1 : finrank ℂ (fixed ρ L) < finrank ℂ (fixed ρ (stabilizer G x)) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fixed_antitone hL.le) fun h ↦ ?_)
    refine hL.not_ge fun g hg ↦ Sphere.ext ?_
    have h2 : (x : V) ∈ fixed ρ L := h.ge fun g hg ↦ congrArg Subtype.val hg
    exact h2 g hg
  rw [realDim_eq, realDim_eq]
  omega

/-- **Realization of degrees by `WH`-maps.** Let `V` and `W` be unitary representations of the
compact Lie group `G` and `H` an isotropy group of `S(V)` with finite `WH` and
`dim V^H = dim W^H`. Let `f : S(V) → S(W)` be a `G`-map. Every integer `d ≡ d(f^H)` modulo `|WH|` is
the degree of a `WH`-map `g : S(V)^H → S(W)^H` which agrees with `f^H` on the points with isotropy
group larger than `H`; that is, each `G`-map `k` with `k^H = g` has `d(k^H) = d`. -/
theorem exists_weylMap (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    {H : Subgroup G} (hH : H ∈ isotropyTypes G (Sphere ρ)) (hW : Finite (NormalizerQuotient H))
    (h : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) (f : GMap G (Sphere ρ) (Sphere σ)) {d : ℤ}
    (hd : d ≡ fixedDegree (ofGMap f) H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ g : C(fixedPoints H (Sphere ρ), fixedPoints H (Sphere σ)),
      (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) ∧
      (∀ x ∈ singularPart ρ H, g x = f.fixed H x) ∧
      ∀ k : GMap G (Sphere ρ) (Sphere σ), (k.fixed H : C(_, _)) = g →
        fixedDegree (ofGMap k) H = d := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ
  have := continuousSMul_sphere hσ
  have := (isGENR_sphere hρ).isENR.metrizableSpace
  have hHc : IsClosed (H : Set G) := by
    obtain ⟨x, rfl⟩ := hH
    exact isClosed_stabilizer_of_continuousSMul x
  have := discreteTopology_normalizerQuotient hHc
  let := Fintype.ofFinite (NormalizerQuotient H)
  obtain ⟨m, hm⟩ : ∃ m, realDim ρ H = m + 2 :=
    ⟨_, (Nat.sub_add_cancel (two_le_realDim hH)).symm⟩
  have hm' : realDim σ H = m + 2 := by rw [← hm, realDim_eq, realDim_eq, h]
  obtain ⟨C, hC1, hC2, hC3⟩ := exists_weylComplex hG hρ hHc hW
  obtain ⟨a, b, hab⟩ := exists_complexOrientation_one h hm
  have T := cyclicTarget_fixedPoints_sphere (ρ := σ) hm'
  let P : CyclicPair C (fixedPoints H (Sphere σ)) m :=
    { dim_le := hm ▸ hC1
      free := hC2
      nonempty := (isConnBelow_fixedPoints_sphere (ρ := σ) (by omega)).1
      cyclic := T
      source := a
      target := b
      sign_eq := orientationSign_eq_of_equivariant a b (b.trans a.symm) fun w v ↦ by
        rw [integralPullback_weylTranslation, integralPullback_weylTranslation] }
  have hD : IsZero (integralCohomology (singularPart ρ H) (m + 1)) := by
    refine hC3 (m + 1) m.succ_pos fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hH
    have h1 := realDim_lt_of_lt (x := x)
      (lt_of_le_of_ne (fun g hg ↦ y.2 ⟨g, hg⟩) (Ne.symm hy))
    omega
  obtain ⟨g, hg, hgf, hgd⟩ := P.exists_degree_eq hD (fixedPointsMap_smul f.1 f.2 H) (d := d) (by
    change d ≡ mapDegree a b (f.fixed H) [ZMOD _]
    rw [hab, ← Nat.card_eq_fintype_card]
    exact hd)
  refine ⟨g, hg, hgf, fun k hk ↦ ?_⟩
  rw [← hab, hk]
  exact hgd

end Complex

end TopComb.UnitaryRep
