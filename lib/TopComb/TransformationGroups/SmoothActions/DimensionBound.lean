module

public import TopComb.TransformationGroups.StrataDimension
public import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
public import TopComb.CompactLie.ClassicalGroups

/-!
# The dimension of a compact Lie group acting effectively

A compact Lie group `G` which acts smoothly and effectively on a connected `n`-dimensional manifold
`M` has dimension at most `n (n + 1) / 2` (T. tom Dieck, *Transformation Groups*, Proposition
I.5.17, p. 44).

The proof considers a point `x` of `M`: the orbit of `x` has dimension at most `n`, and `G_x` acts
effectively on the tangent space `T_x M` by orthogonal maps, so `dim G_x ≤ n (n - 1) / 2`.

* `smul_eq_self_of_isOpen`: an action that is trivial on a nonempty open subset of a connected
  manifold is trivial;
* `finrank_le_of_injective_orthogonal`: a compact Lie group with an injective representation into
  `O(m)` has dimension at most `m (m - 1) / 2`;
* `finrank_le_of_faithfulSMul`: the bound `dim G ≤ n (n + 1) / 2`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Skew-symmetric operators -/

section Skew

/-- The space of the operators `A` on `ℝᵐ` with `⟨A u, u⟩ = 0` for all `u`. -/
def skewOperators (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) where
  carrier := {A | ∀ u, inner ℝ (A u) u = 0}
  add_mem' ha hb u := by
    rw [add_apply, inner_add_left, ha u, hb u, add_zero]
  zero_mem' u := inner_zero_left _
  smul_mem' c A hA u := by
    rw [smul_apply, inner_smul_left, hA u, mul_zero]

/-- The space of skew-symmetric operators on `ℝᵐ` has dimension at most `m (m - 1) / 2`. -/
theorem finrank_skewOperators_le (m : ℕ) :
    finrank ℝ (skewOperators m) ≤ m * (m - 1) / 2 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let L : skewOperators m →ₗ[ℝ] ({p : Fin m × Fin m // p.1 < p.2} → ℝ) :=
    { toFun A p := inner ℝ ((A : EuclideanSpace ℝ (Fin m) →L[ℝ] _) (b p.1.1)) (b p.1.2)
      map_add' A B := funext fun p ↦ inner_add_left _ _ _
      map_smul' c A := funext fun p ↦ inner_smul_left _ _ _ }
  have hskew (A : skewOperators m) (u v : EuclideanSpace ℝ (Fin m)) :
      inner ℝ ((A : EuclideanSpace ℝ (Fin m) →L[ℝ] _) u) v =
        -inner ℝ ((A : EuclideanSpace ℝ (Fin m) →L[ℝ] _) v) u := by
    have h := A.2 (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, A.2 u, A.2 v] at h
    linarith
  have hL : Injective L := by
    suffices h0 : ∀ A, L A = 0 → A = 0 from
      fun A B h ↦ sub_eq_zero.1 (h0 _ ((L.map_sub A B).trans (sub_eq_zero.2 h)))
    intro A hA
    have h (i j : Fin m) :
        inner ℝ ((A : EuclideanSpace ℝ (Fin m) →L[ℝ] _) (b i)) (b j) = (0 : ℝ) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact congrFun hA ⟨(i, j), hij⟩
      · exact A.2 _
      · rw [hskew, show inner ℝ ((A : EuclideanSpace ℝ (Fin m) →L[ℝ] _) (b j)) (b i) = (0 : ℝ) from
          congrFun hA ⟨(j, i), hij⟩, neg_zero]
    refine Subtype.ext (ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_))
    refine b.repr.injective (PiLp.ext fun j ↦ ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm]
    simpa using h i j
  have h1 : finrank ℝ (skewOperators m) ≤ Fintype.card {p : Fin m × Fin m // p.1 < p.2} := by
    simpa using LinearMap.finrank_le_finrank_of_injective hL
  rwa [card_fin_lt] at h1

end Skew

/-! ### Actions that are trivial on an open set -/

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I IM

/-- **Smooth actions that are trivial on an open set.** If a compact Lie group acts smoothly on a
connected manifold and all points of a nonempty open subset `U` are fixed, then all points are
fixed. -/
theorem smul_eq_self_of_isOpen [PreconnectedSpace M] {U : Set M} (hU : IsOpen U)
    (hne : U.Nonempty) (hfix : ∀ y ∈ U, ∀ g : G, g • y = y) (g : G) (y : M) : g • y = y := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hcl : IsClosed (MulAction.fixedPoints G M) := by
    have h : MulAction.fixedPoints G M = ⋂ g : G, {x : M | g • x = x} := by
      ext x
      simp
    rw [h]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id
  set B := interior (MulAction.fixedPoints G M)
  have hUB : U ⊆ B := interior_maximal (fun y hy ↦ hfix y hy) hU
  suffices h : IsClosed B by
    have h' : B = univ := IsClopen.eq_univ ⟨h, isOpen_interior⟩ (hne.mono hUB)
    exact interior_subset (h' ▸ mem_univ y : y ∈ B) g
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have hzfix : ∀ g : G, g • z = z := closure_minimal interior_subset hcl hz
  -- In a linear chart around `z` the fixed points form a subspace with an interior point.
  obtain ⟨m, ρ, ψ, -, hψ, hinj, h0, hequi⟩ := exists_linearization I IM (G := G) hzfix
  have hopen : IsOpenMap ψ := hψ.isLocalHomeomorph.isOpenMap
  have hzr : range ψ ∈ 𝓝 z := hopen.isOpen_range.mem_nhds ⟨0, h0⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := mem_closure_iff_nhds.1 hz _ hzr
  have htop : orthogonalFixed ρ = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨v, ?_⟩
    refine mem_interior.2 ⟨ψ ⁻¹' B, fun w hw ↦ ?_, isOpen_interior.preimage hψ.contMDiff.continuous,
      hv⟩
    refine mem_orthogonalFixed.2 fun g ↦ hinj ?_
    rw [hequi]
    exact interior_subset hw g
  refine mem_interior.2 ⟨range ψ, ?_, hopen.isOpen_range, ⟨0, h0⟩⟩
  rintro _ ⟨w, rfl⟩ g
  have hw : w ∈ orthogonalFixed ρ := htop ▸ Submodule.mem_top
  rw [← hequi, mem_orthogonalFixed.1 hw g]

end Trivial

/-! ### Dimension bounds -/

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- The trivial subgroup of a Lie group has dimension `0`. -/
theorem finrank_subgroupModelSpace_bot :
    finrank ℝ (SubgroupModelSpace I (⊥ : Subgroup G)) = 0 := by
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) (K := (⊥ : Subgroup G))
    (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  let _ := d.chartedSpace
  have h := d.injective_mfderiv_subtypeVal 1
  have h1 : (Subtype.val : (⊥ : Subgroup G) → G) = fun _ ↦ 1 :=
    funext fun g ↦ Subgroup.mem_bot.1 g.2
  have h2 : mfderiv 𝓘(ℝ, SubgroupModelSpace I (⊥ : Subgroup G)) I
      (Subtype.val : (⊥ : Subgroup G) → G) 1 = 0 := by
    rw [h1]
    exact mfderiv_const
  have : Subsingleton (SubgroupModelSpace I (⊥ : Subgroup G)) :=
    ⟨fun v w ↦ h (by rw [h2]; rfl)⟩
  exact finrank_zero_of_subsingleton

/-- Comparison of dimensions of subspaces of a vector space, one of which is given as a subspace of
a tangent space. -/
private theorem finrank_le_of_tangent_le {x : E}
    (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) (T : Submodule ℝ E) (h : ∀ v ∈ S, (v : E) ∈ T) :
    finrank ℝ S ≤ finrank ℝ T :=
  Submodule.finrank_mono (R := ℝ) (M := E) h

include I

/-- A Lie group with an injective continuous representation by orthogonal maps of `ℝᵐ` has
dimension at most `m (m - 1) / 2`, the dimension of `O(m)`. -/
theorem finrank_le_of_injective_orthogonal {m : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) (hinj : Injective ρ) :
    finrank ℝ E ≤ m * (m - 1) / 2 := by
  -- `G` acts on the space of operators by `g • A = ρ(g) ∘ A`.
  let V := EuclideanSpace ℝ (Fin m)
  let _ : MulAction G (V →L[ℝ] V) :=
    { smul g A := orthogonalOp ρ g * A
      one_smul A := by
        change orthogonalOp ρ 1 * A = A
        rw [orthogonalOp_one, one_mul]
      mul_smul g h A := by
        change orthogonalOp ρ (g * h) * A = orthogonalOp ρ g * (orthogonalOp ρ h * A)
        rw [orthogonalOp_mul, mul_assoc] }
  have hf := contMDiff_orthogonalOp I ρ hρ
  have hsm : ContMDiffSMul I 𝓘(ℝ, V →L[ℝ] V) ∞ G (V →L[ℝ] V) :=
    ⟨(hf.comp contMDiff_fst).clm_comp contMDiff_snd⟩
  have hst : stabilizer G (1 : V →L[ℝ] V) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hinj ?_
    have h : orthogonalOp ρ g * 1 = 1 := hg
    rw [mul_one, orthogonalOp] at h
    rw [map_one]
    exact Subtype.ext ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
      (h.trans (map_one _).symm))
  have hdim := finrank_orbitTangent_add_finrank_stabilizer I 𝓘(ℝ, V →L[ℝ] V) (G := G)
    (1 : V →L[ℝ] V)
  have h0 := finrank_subgroupModelSpace_bot I (G := G)
  rw [hst] at hdim
  -- The orbit tangent space at `1` consists of skew-symmetric operators.
  have hle : (InfinitesimalAction.fundamental I G 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)).orbitTangent 1 ≤
      skewOperators m := by
    intro A hA
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hA
    rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
    intro u
    have horb : (fun g : G ↦ g • (1 : V →L[ℝ] V)) = orthogonalOp ρ :=
      funext fun g ↦ mul_one (orthogonalOp ρ g)
    -- Differentiate `|ρ(g) u|² = |u|²`.
    let A : V →L[ℝ] V := mfderiv I 𝓘(ℝ, V →L[ℝ] V) (orthogonalOp ρ) 1 ξ
    have hev : HasFDerivAt (fun B : V →L[ℝ] V ↦ B u) (ContinuousLinearMap.apply ℝ V u)
        (orthogonalOp ρ 1) := (ContinuousLinearMap.apply ℝ V u).hasFDerivAt
    have hq := hev.inner ℝ hev
    have hconst : (fun B : V →L[ℝ] V ↦ (inner ℝ (B u) (B u) : ℝ)) ∘ orthogonalOp ρ =
        fun _ ↦ inner ℝ u u := funext fun g ↦ inner_orthogonalOp_apply ρ g u u
    have h1 := mfderiv_comp_apply (1 : G) hq.hasMFDerivAt.mdifferentiableAt
      (hf.mdifferentiable (by simp) 1) ξ
    rw [hconst, mfderiv_const, hq.hasMFDerivAt.mfderiv] at h1
    have h2 : (0 : ℝ) = inner ℝ (orthogonalOp ρ 1 u) (A u) + inner ℝ (A u) (orthogonalOp ρ 1 u) :=
      h1
    rw [orthogonalOp_one, one_apply_eq_self, real_inner_comm] at h2
    have h3 : inner ℝ (A u) u = (0 : ℝ) := by linarith
    have h4 : (mfderiv I 𝓘(ℝ, V →L[ℝ] V) (fun g : G ↦ g • (1 : V →L[ℝ] V)) 1 ξ : V →L[ℝ] V) = A :=
      congrArg (fun f : G → (V →L[ℝ] V) ↦ (mfderiv I 𝓘(ℝ, V →L[ℝ] V) f 1 ξ : V →L[ℝ] V)) horb
    exact (congrArg (fun B : V →L[ℝ] V ↦ (inner ℝ (B u) u : ℝ)) h4).trans h3
  have h1 := (finrank_le_of_tangent_le _ _ hle).trans (finrank_skewOperators_le m)
  change _ + finrank ℝ (SubgroupModelSpace I (⊥ : Subgroup G)) = _ at hdim
  omega

variable [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include IM

/-- **The dimension of a compact Lie group acting effectively** (T. tom Dieck, *Transformation
Groups*, Proposition I.5.17). If the compact Lie group `G` acts smoothly and effectively on the
connected `n`-dimensional manifold `M`, then `dim G ≤ n (n + 1) / 2`. -/
theorem finrank_le_of_faithfulSMul [ConnectedSpace M] [FaithfulSMul G M] :
    finrank ℝ E ≤ finrank ℝ EM * (finrank ℝ EM + 1) / 2 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hcl := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  let _ := subgroupChartedSpace I hcl
  have := lieGroup_subgroupChartedSpace I hcl
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hsm : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) IM ∞ (stabilizer G x) M :=
    isSmoothSubgroupAction_restrict I hcl
  -- Near `x`, the group `K = G_x` acts by an orthogonal representation `ρ`.
  obtain ⟨m, ρ, ψ, hρ, hψ, hinj, h0, hequi⟩ :=
    exists_linearization 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) IM (G := stabilizer G x)
      (x := x) fun k ↦ k.2
  have hm : m = finrank ℝ EM := by
    have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) = finrank ℝ EM :=
      ((hψ 0).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at h
  -- `ρ` is injective, since its kernel acts trivially near `x`, hence on `M`.
  have hρinj : Injective ρ := by
    refine (injective_iff_map_eq_one ρ).2 fun k hk ↦ ?_
    have hN : IsClosed (ρ.ker : Set (stabilizer G x)) := by
      have h : (ρ.ker : Set (stabilizer G x)) = ρ ⁻¹' {1} := by
        ext k
        exact MonoidHom.mem_ker
      rw [h]
      exact isClosed_singleton.preimage hρ
    let _ := subgroupChartedSpace 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) hN
    have := lieGroup_subgroupChartedSpace 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) hN
    have : CompactSpace ρ.ker := isCompact_iff_compactSpace.1 hN.isCompact
    have hsm' : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x))
        ρ.ker) IM ∞ ρ.ker M :=
      isSmoothSubgroupAction_restrict 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) hN
    have htriv := smul_eq_self_of_isOpen
      𝓘(ℝ, SubgroupModelSpace 𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) ρ.ker) IM (G := ρ.ker)
      (M := M) hψ.isLocalHomeomorph.isOpenMap.isOpen_range (range_nonempty ψ) (by
        rintro _ ⟨v, rfl⟩ k
        change (k : stabilizer G x) • ψ v = ψ v
        rw [← hequi, show orthogonalOp ρ (k : stabilizer G x) = 1 by
          rw [orthogonalOp, k.2, Submonoid.coe_one, map_one]]
        rfl)
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun y ↦ ?_)
    exact (htriv ⟨k, hk⟩ y).trans (one_smul G y).symm
  have h1 := finrank_le_of_injective_orthogonal
    𝓘(ℝ, SubgroupModelSpace I (stabilizer G x)) ρ hρ hρinj
  have h2 := finrank_orbitTangent_add_finrank_stabilizer I IM (G := G) x
  have h3 : finrank ℝ ((InfinitesimalAction.fundamental I G IM M).orbitTangent x) ≤ finrank ℝ EM :=
    Submodule.finrank_le _
  change _ + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = _ at h2
  rw [hm] at h1
  generalize finrank ℝ EM = n at *
  have h4 : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
    rw [← Nat.add_mul_div_left _ _ two_pos]
    congr 1
    rcases n with - | n
    · rfl
    · rw [Nat.add_sub_cancel]
      ring
  omega

end Bound

end TopComb
