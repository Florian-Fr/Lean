module

public import TopComb.EquivariantRetracts.StrataExtension.SphereExtension

/-!
# Linear subspheres and the pair `(D(V), S(V))`

Let `V` be a finite-dimensional real representation of a compact Lie group `G` and `U ⊆ V` an
invariant linear subspace. The standard examples of the subspaces `A` in the extension theorems for
representation spheres and disks are `G`-ENRs.

* `TopComb.onePointSubspace`, `TopComb.isGENR_onePointSubspace`: the sphere `S^U ⊆ S^V`.
* `TopComb.sphereSubspace`, `TopComb.isGENR_sphereSubspace`: the unit sphere `S(U) ⊆ S(V)`.
* `TopComb.closedBallBoundary`, `TopComb.isGENR_closedBallBoundary`: the sphere `S(V) ⊆ D(V)`.
* `TopComb.exists_extension_onePointSubspace`, `TopComb.exists_extension_sphereSubspace` and
  `TopComb.exists_extension_closedBallBoundary`: the extension theorems for these pairs.
* `TopComb.exists_homotopy_extension_closedBall`: extension of homotopies on `D(V)`.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction Module Metric
open scoped OnePoint

universe u v

namespace TopComb

local notation "I" => unitInterval

section Subspaces

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] {U : Submodule ℝ V} (hU : ∀ (g : G), ∀ v ∈ U, g • v ∈ U)

/-- The action of `G` on an invariant linear subspace of a representation. -/
@[instance_reducible]
def subspaceAction : DistribMulAction G U where
  smul g v := ⟨g • (v : V), hU g v v.2⟩
  one_smul v := Subtype.ext (one_smul G (v : V))
  mul_smul g h v := Subtype.ext (mul_smul g h (v : V))
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g v w := Subtype.ext (smul_add g (v : V) (w : V))

theorem coe_subspaceAction_smul (g : G) (v : U) :
    letI := subspaceAction hU
    ((g • v : U) : V) = g • (v : V) := rfl

theorem smulCommClass_subspaceAction [SMulCommClass G ℝ V] :
    letI := subspaceAction hU
    SMulCommClass G ℝ U :=
  letI := subspaceAction hU
  ⟨fun g r v ↦ Subtype.ext (smul_comm g r (v : V))⟩

theorem continuousSMul_subspaceAction [TopologicalSpace G] [ContinuousSMul G V] :
    letI := subspaceAction hU
    ContinuousSMul G U :=
  letI := subspaceAction hU
  ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _⟩

/-! ### The spheres `S^U ⊆ S^V` -/

/-- The sphere `S^U ⊆ S^V` of an invariant linear subspace `U ⊆ V`. -/
def onePointSubspace : SubMulAction G (OnePoint V) where
  carrier := range (OnePoint.map ((↑) : U → V))
  smul_mem' := by
    rintro g _ ⟨x, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact ⟨∞, (onePoint_smul_infty g).symm⟩
    | coe v => exact ⟨((⟨g • (v : V), hU g v v.2⟩ : U) : OnePoint U), rfl⟩

theorem mem_onePointSubspace {x : OnePoint V} :
    x ∈ onePointSubspace hU ↔ ∃ y : OnePoint U, OnePoint.map ((↑) : U → V) y = x := Iff.rfl

theorem infty_mem_onePointSubspace : ∞ ∈ onePointSubspace hU := ⟨∞, rfl⟩

theorem coe_mem_onePointSubspace {v : V} : (v : OnePoint V) ∈ onePointSubspace hU ↔ v ∈ U := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe v hy).elim
    | coe u => exact OnePoint.coe_injective hy ▸ u.2
  · exact fun hv ↦ ⟨((⟨v, hv⟩ : U) : OnePoint U), rfl⟩

omit [DistribMulAction G V] in
/-- The inclusion `S^U → S^V` is a closed embedding. -/
theorem isClosedEmbedding_onePoint_map [FiniteDimensional ℝ V] (U : Submodule ℝ V) :
    IsClosedEmbedding (OnePoint.map ((↑) : U → V)) := by
  refine (OnePoint.continuous_map continuous_subtype_val ?_).isClosedEmbedding
    (Option.map_injective Subtype.val_injective)
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  exact (U.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).tendsto_cocompact

theorem isClosed_onePointSubspace [FiniteDimensional ℝ V] :
    IsClosed (onePointSubspace hU : Set (OnePoint V)) :=
  (isClosedEmbedding_onePoint_map U).isClosed_range

/-- **The sphere `S^U ⊆ S^V` is a `G`-ENR.** -/
theorem isGENR_onePointSubspace [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G V] :
    IsGENR G (onePointSubspace hU) := by
  let _ := subspaceAction hU
  have := smulCommClass_subspaceAction hU
  have := continuousSMul_subspaceAction hU
  refine (isGENR_onePoint G U).of_homeomorph
    (isClosedEmbedding_onePoint_map U).isEmbedding.toHomeomorph fun g x ↦ Subtype.ext ?_
  induction x using OnePoint.rec with
  | infty => exact (onePoint_smul_infty g).symm
  | coe v => rfl

/-- **Extension of equivariant maps from `S^U` to `S^V`.** Let `U ⊆ V` be representations of the
compact Lie group `G`. For the isotropy groups `K` of the points of `V ∖ U` let `Y^K` be nonempty
and `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK`. Then each equivariant map `S^U → Y` extends
to `S^V`. -/
theorem exists_extension_onePointSubspace [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [FiniteDimensional ℝ V]
    [SMulCommClass G ℝ V] [ContinuousSMul G V] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (hY : ∀ v ∉ U,
      IsConnBelow (finrank ℝ (repFixed V (stabilizer G v)) - weylDim (stabilizer G v))
        (MulAction.fixedPoints (stabilizer G v) Y)) (f : C(onePointSubspace hU, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(OnePoint V, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ a : onePointSubspace hU, F a = f a := by
  have := hG.isTopologicalGroup
  refine exists_extension_onePoint hG _ (isClosed_onePointSubspace hU)
    (isGENR_onePointSubspace hU) (fun x hx ↦ ?_) f hf
  induction x using OnePoint.rec with
  | infty => exact (hx (infty_mem_onePointSubspace hU)).elim
  | coe v =>
    rw [stabilizer_onePoint_coe]
    exact hY v fun hv ↦ hx ((coe_mem_onePointSubspace hU).2 hv)

/-! ### Unit spheres in representations which preserve the norm -/

/-- **The unit sphere of a representation of a compact Lie group on a normed space**, for an action
which preserves the norm, is a retract of `V ∖ {0}` and hence a `G`-ENR. -/
theorem isGENR_unitSphere_of_norm [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [FiniteDimensional ℝ V]
    [SMulCommClass G ℝ V] [ContinuousSMul G V] {S : Type*} [TopologicalSpace S] [MulAction G S]
    (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (e : S ≃ₜ sphere (0 : V) 1)
    (he : ∀ (g : G) s, (e (g • s) : V) = g • (e s : V)) : IsGENR G S := by
  have := hG.isTopologicalGroup
  let W : SubMulAction G V := ⟨{v | v ≠ 0}, fun g v hv h ↦ hv ((smul_eq_zero_iff_eq g).1 h)⟩
  have hW : IsGENR G W := (isGENR_representation G V).of_isOpen hG W isOpen_ne
  have hn (v : W) : ‖(v : V)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  let p : W → S := fun v ↦ e.symm ⟨‖(v : V)‖⁻¹ • (v : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn v)]⟩
  refine hW.of_retract (i := fun s ↦ ⟨(e s : V), ne_zero_of_mem_unit_sphere (e s)⟩) (p := p)
    (by fun_prop) ?_ (fun s ↦ ?_) (fun g s ↦ Subtype.ext (he g s)) fun g v ↦ ?_
  · exact e.symm.continuous.comp (Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val) _)
  · refine e.symm_apply_eq.2 (Subtype.ext ?_)
    change ‖(e s : V)‖⁻¹ • (e s : V) = e s
    rw [mem_sphere_zero_iff_norm.1 (e s).2, inv_one, one_smul]
  · refine e.symm_apply_eq.2 (Subtype.ext ?_)
    rw [he, e.apply_symm_apply]
    change ‖g • (v : V)‖⁻¹ • g • (v : V) = g • ‖(v : V)‖⁻¹ • (v : V)
    rw [hV, smul_comm g]

end Subspaces

/-! ### The spheres `S(U) ⊆ S(V)` -/

section Spheres

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {U : Submodule ℝ V}
  (hU : ∀ (g : G), ∀ v ∈ U, ρ g v ∈ U)

/-- The unit sphere `S(U) ⊆ S(V)` of an invariant linear subspace `U` of an orthogonal
representation `V`. -/
def sphereSubspace :
    letI := unitSphereAction ρ hρ
    SubMulAction G (sphere (0 : V) 1) :=
  letI := unitSphereAction ρ hρ
  { carrier := {x | (x : V) ∈ U}
    smul_mem' := fun g x hx ↦ hU g x hx }

theorem isClosed_sphereSubspace [FiniteDimensional ℝ V] :
    letI := unitSphereAction ρ hρ
    IsClosed (sphereSubspace ρ hρ hU : Set (sphere (0 : V) 1)) :=
  U.isClosed_of_finiteDimensional.preimage continuous_subtype_val

/-- **The unit sphere `S(U) ⊆ S(V)` is a `G`-ENR.** -/
theorem isGENR_sphereSubspace [FiniteDimensional ℝ V] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (hc : Continuous fun p : G × V ↦ ρ p.1 p.2) :
    letI := unitSphereAction ρ hρ
    IsGENR G (sphereSubspace ρ hρ hU) := by
  let τ : Representation ℝ G U :=
    { toFun := fun g ↦ (ρ g).restrict (hU g)
      map_one' := LinearMap.ext fun v ↦ Subtype.ext (by
        change ρ 1 (v : V) = v
        rw [map_one, one_apply_eq_self])
      map_mul' := fun g h ↦ LinearMap.ext fun v ↦ Subtype.ext (by
        change ρ (g * h) (v : V) = ρ g (ρ h v)
        rw [map_mul, mul_apply_eq_comp]) }
  have hτ : ∀ g v, ‖τ g v‖ = ‖v‖ := fun g v ↦ hρ g v
  have hτc : Continuous fun p : G × U ↦ τ p.1 p.2 := Continuous.subtype_mk
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have h := isGENR_unitSphere τ hτ hτc
  let _ := unitSphereAction τ hτ
  let _ := unitSphereAction ρ hρ
  let e : sphere (0 : U) 1 ≃ₜ sphereSubspace ρ hρ hU :=
    { toFun := fun x ↦ ⟨⟨x.1.1, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 x.2)⟩, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩,
        mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 x.1.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h.of_homeomorph e fun _ _ ↦ rfl

/-- **Extension of equivariant maps from `S(U)` to `S(V)`.** Let `U ⊆ V` be orthogonal
representations of the compact Lie group `G`. For the isotropy groups `K` of the points of
`S(V) ∖ S(U)` let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - 1 - dim WK`. Then each
equivariant map `S(U) → Y` extends to `S(V)`. -/
theorem exists_extension_sphereSubspace [FiniteDimensional ℝ V] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hc : Continuous fun p : G × V ↦ ρ p.1 p.2) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] :
    letI := unitSphereAction ρ hρ
    (∀ x : sphere (0 : V) 1, (x : V) ∉ U → IsConnBelow
        (finrank ℝ (repFixedSpace ρ (stabilizer G x)) - 1 - weylDim (stabilizer G x))
        (MulAction.fixedPoints (stabilizer G x) Y)) →
      ∀ f : C(sphereSubspace ρ hρ hU, Y), (∀ (g : G) a, f (g • a) = g • f a) →
        ∃ F : C(sphere (0 : V) 1, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧
          ∀ a : sphereSubspace ρ hρ hU, F a = f a := by
  let _ := unitSphereAction ρ hρ
  intro hY f hf
  have := hG.isTopologicalGroup
  exact exists_extension_unitSphere hG ρ hρ hc _ (isClosed_sphereSubspace ρ hρ hU)
    (isGENR_sphereSubspace ρ hρ hU hc) hY f hf

end Spheres

/-! ### The pair `(D(V), S(V))` -/

section Ball

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)

omit [NormedSpace ℝ V] in
/-- The unit sphere `S(V)` as a subspace of the unit ball `D(V)`. -/
def closedBallBoundary : SubMulAction G (closedBallSubMulAction hV 1) where
  carrier := {x | ‖(x : V)‖ = 1}
  smul_mem' g x hx := (hV g x).trans hx

omit [NormedSpace ℝ V] in
theorem mem_closedBallBoundary {x : closedBallSubMulAction hV 1} :
    x ∈ closedBallBoundary hV ↔ ‖(x : V)‖ = 1 := Iff.rfl

omit [NormedSpace ℝ V] in
theorem isClosed_closedBallBoundary :
    IsClosed (closedBallBoundary hV : Set (closedBallSubMulAction hV 1)) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

variable [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [FiniteDimensional ℝ V]
  [SMulCommClass G ℝ V] [ContinuousSMul G V] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

include hG

/-- The unit sphere in the unit ball `D(V)` is a `G`-ENR. -/
theorem isGENR_closedBallBoundary : IsGENR G (closedBallBoundary hV) := by
  let e : closedBallBoundary hV ≃ₜ sphere (0 : V) 1 :=
    { toFun := fun x ↦ ⟨x.1.1, mem_sphere_zero_iff_norm.2 x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isGENR_unitSphere_of_norm hG hV e fun _ _ ↦ rfl

/-- **Extension of equivariant maps from `S(V)` to `D(V)`.** Let `V` be a representation of the
compact Lie group `G` which preserves the norm. For the isotropy groups `K` of the points of the
open unit ball let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK`. Then each
equivariant map `S(V) → Y` extends to `D(V)`. -/
theorem exists_extension_closedBallBoundary
    (hY : ∀ v : V, ‖v‖ < 1 →
      IsConnBelow (finrank ℝ (repFixed V (stabilizer G v)) - weylDim (stabilizer G v))
        (MulAction.fixedPoints (stabilizer G v) Y)) (f : C(closedBallBoundary hV, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(closedBallSubMulAction hV 1, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ a : closedBallBoundary hV, F a = f a := by
  refine exists_extension_closedBall hG hV _ (isClosed_closedBallBoundary hV)
    (isGENR_closedBallBoundary hV hG) (fun _ hx ↦ hx) (fun x hx ↦ ?_) f hf
  rw [SubMulAction.stabilizer_of_subMul]
  exact hY x (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx)

/-- **Extension of equivariant homotopies on `D(V)`.** Let `V` be a representation of the compact
Lie group `G` which preserves the norm and `A` a closed invariant subspace of the unit ball `D(V)`
which contains the unit sphere and is a `G`-ENR. For the isotropy groups `K` of the points outside
`A` let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK + 1`. Then each equivariant
homotopy on `A` between the restrictions of two equivariant maps `D(V) → Y` extends to an
equivariant homotopy between them. -/
theorem exists_homotopy_extension_closedBall (A : SubMulAction G (closedBallSubMulAction hV 1))
    (hA : IsClosed (A : Set (closedBallSubMulAction hV 1))) (hAG : IsGENR G A)
    (hS : ∀ x : closedBallSubMulAction hV 1, ‖(x : V)‖ = 1 → x ∈ A)
    (hY : ∀ x ∉ A, IsConnBelow
      (finrank ℝ (repFixed V (stabilizer G x)) - weylDim (stabilizer G x) + 1)
      (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(closedBallSubMulAction hV 1, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a, h (a, 0) = f₀ a) (h1 : ∀ a, h (a, 1) = f₁ a) :
    ∃ H : C(closedBallSubMulAction hV 1 × I, Y),
      (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
        (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  have := hG.isTopologicalGroup
  have : CompactSpace (closedBallSubMulAction hV 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : V) 1)
  exact (isGENR_closedBall hV).exists_homotopy_extension_of_weylDim hG A hA hAG
    (isLocallySmooth_compl_closedBall hG hV hA hS) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff
      (hasCoveringDimLE_fixedPoints_closedBall hV _) _) hY f₀ f₁ hf₀ hf₁ h hh h0 h1

end Ball

end TopComb
