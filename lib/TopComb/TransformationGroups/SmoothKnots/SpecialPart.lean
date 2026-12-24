module

public import TopComb.TransformationGroups.SmoothSpecial.RigidOrthogonal
public import TopComb.TransformationGroups.SmoothKnots.OrbitStructure

/-!
# The special part of a knot manifold

Let `φ : M → X` be the orbit map of an `O(n)`-knot manifold over a pair `(X, Σ)`. The complement of
the fixed point set of `M` is a special `O(n)`-manifold with the isotropy groups `O(n - 1)` and
`O(n - 2)` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
p. 334), and the pair `(O(n - 1), O(n - 2))` is rigid. Theorem VI.6.3 (p. 331) applies to it.

* `TopComb.IsKnotOrbitMap.isRegularOrbitPoint`, `TopComb.IsKnotOrbitMap.isRigidSpecialOrbitPoint`:
  the points over `X - ∂X` and over `∂X - Σ`;
* `TopComb.IsKnotOrbitMap.exists_diffeomorph_of_near`: an equivariant homeomorphism over `X` of two
  knot manifolds that is a diffeomorphism near the fixed points can be changed, off a neighbourhood
  of the fixed points, to an equivariant diffeomorphism over `X`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

/-! ### Rigid pairs in `O(n)` -/

/-- Rigidity of a pair `(K, H)` depends only on its isomorphism class. -/
theorem IsRigidPair.of_continuousMulEquiv {K K' : Type*} [Group K] [TopologicalSpace K] [Group K']
    [TopologicalSpace K'] {H : Subgroup K} {H' : Subgroup K'} (h : IsRigidPair H') (e : K ≃ₜ* K')
    (he : ∀ k, k ∈ H ↔ e k ∈ H') : IsRigidPair H := by
  intro n n' ρ ρ' hρ hρ' ht ht' v v' hv hv' hvH hvH'
  have h1 : ∀ {d : ℕ} {σ : K →* Matrix.orthogonalGroup (Fin d) ℝ}, IsSphereTransitive σ →
      IsSphereTransitive (σ.comp e.symm.toMulEquiv.toMonoidHom) := by
    intro d σ hσ u w hu hw
    obtain ⟨k, hk⟩ := hσ u w hu hw
    refine ⟨e k, ?_⟩
    change orthogonalOp σ (e.symm (e k)) u = w
    rw [e.symm_apply_apply, hk]
  have h2 : ∀ {d : ℕ} {σ : K →* Matrix.orthogonalGroup (Fin d) ℝ} {w : EuclideanSpace ℝ (Fin d)},
      (∀ k, orthogonalOp σ k w = w ↔ k ∈ H) →
      ∀ k, orthogonalOp (σ.comp e.symm.toMulEquiv.toMonoidHom) k w = w ↔ k ∈ H' := by
    intro d σ w hw k
    refine (hw (e.symm k)).trans ((he _).trans ?_)
    rw [e.apply_symm_apply]
  obtain ⟨T, hT⟩ := h n n' _ _ (hρ.comp e.symm.continuous) (hρ'.comp e.symm.continuous) (h1 ht)
    (h1 ht') v v' hv hv' (h2 hvH) (h2 hvH')
  refine ⟨T, fun k ↦ ?_⟩
  have h3 : T (orthogonalOp ρ (e.symm (e k)) v) = orthogonalOp ρ' (e.symm (e k)) v' := hT (e k)
  rwa [e.symm_apply_apply] at h3

/-- **Isotropy groups `H ⊆ K` of the types of `O(n - 2)` and `O(n - 1)`** are simultaneously
conjugate to `O(n - 2) ⊆ O(n - 1)`. -/
theorem exists_forall_mem_iff_conj_mem {n : ℕ} (hn : 2 ≤ n)
    {H K : Subgroup (orthogonalGroup (Fin n) ℝ)}
    (hHK : H ≤ K) (hH : OrbitType.mk H = OrbitType.mk (orthogonalStabilizer n 2))
    (hK : OrbitType.mk K = OrbitType.mk (orthogonalStabilizer n 1)) :
    ∃ c : orthogonalGroup (Fin n) ℝ, (∀ g, g ∈ H ↔ c⁻¹ * g * c ∈ orthogonalStabilizer n 2) ∧
      ∀ g, g ∈ K ↔ c⁻¹ * g * c ∈ orthogonalStabilizer n 1 := by
  have h1 : ∀ {L L' : Subgroup (orthogonalGroup (Fin n) ℝ)}, OrbitType.mk L = OrbitType.mk L' →
      ∃ a : orthogonalGroup (Fin n) ℝ, ∀ g, g ∈ L ↔ a⁻¹ * g * a ∈ L' := by
    intro L L' h
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h.symm
    refine ⟨a, fun g ↦ ?_⟩
    rw [← ha, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  obtain ⟨b, hb⟩ := h1 hH
  obtain ⟨a, ha⟩ := h1 hK
  -- The vector `w = b⁻¹ a e₀` is a unit vector in the plane of `e₀, e₁`.
  let w := (b⁻¹ * a) • sigmaE0 hn
  have hw : ∀ A ∈ orthogonalStabilizer n 2, A • w = w := by
    intro A hA
    have h2 : b * A * b⁻¹ ∈ H := (hb _).2 (by
      have : b⁻¹ * (b * A * b⁻¹) * b = A := by group
      rwa [this])
    have h3 := (mem_orthogonalStabilizer_one_iff hn).1 ((ha _).1 (hHK h2))
    have h4 := congrArg (fun v ↦ (b⁻¹ * a) • v) h3
    simp only [← mul_smul] at h4
    have h5 : b⁻¹ * a * (a⁻¹ * (b * A * b⁻¹) * a) = A * (b⁻¹ * a) := by group
    rw [h5, mul_smul] at h4
    exact h4
  have hw1 := eq_of_forall_orthogonalStabilizer_two hn hw
  have hw2 : ⟪sigmaE0 hn, w⟫ ^ 2 + ⟪sigmaE1 hn, w⟫ ^ 2 = 1 := by
    have h2 : ⟪w, w⟫ = 1 := by
      rw [inner_orthogonalGroup_smul, inner_sigmaE0_self]
    rw [← h2]
    conv_rhs => rw [hw1]
    simp only [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
      inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
    simp
    ring
  obtain ⟨α, hα⟩ : ∃ α : ℝ, planeRotation hn α • sigmaE0 hn = w := by
    let z : ℂ := ⟨⟪sigmaE0 hn, w⟫, ⟪sigmaE1 hn, w⟫⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hw2, Real.sqrt_one]
    refine ⟨z.arg, ?_⟩
    have h2 := Complex.norm_mul_cos_arg z
    have h3 := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at h2 h3
    rw [planeRotation_smul_sigmaE0, h2, h3]
    exact hw1.symm
  refine ⟨b * planeRotation hn α, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [hb]
    have h2 := Subgroup.mem_normalizer_iff.1 (planeRotation_mem_normalizer hn α)
      ((b * planeRotation hn α)⁻¹ * g * (b * planeRotation hn α))
    have h3 : planeRotation hn α * ((b * planeRotation hn α)⁻¹ * g * (b * planeRotation hn α)) *
        (planeRotation hn α)⁻¹ = b⁻¹ * g * b := by group
    rw [h3] at h2
    exact h2.symm
  · have h2 : (b * planeRotation hn α) • sigmaE0 hn = a • sigmaE0 hn := by
      rw [mul_smul, hα, ← mul_smul]
      congr 1
      group
    rw [ha, mem_orthogonalStabilizer_one_iff hn, mem_orthogonalStabilizer_one_iff hn, mul_smul,
      mul_smul, mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff, h2]

/-- **Isotropy groups `H ⊆ K` of the types of `O(n - 2)` and `O(n - 1)`** form a rigid pair. -/
theorem isRigidPair_of_orbitType {n : ℕ} (hn : 2 ≤ n)
    {H K : Subgroup (orthogonalGroup (Fin n) ℝ)}
    (hHK : H ≤ K) (hH : OrbitType.mk H = OrbitType.mk (orthogonalStabilizer n 2))
    (hK : OrbitType.mk K = OrbitType.mk (orthogonalStabilizer n 1)) :
    IsRigidPair (H.subgroupOf K) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hcH, hcK⟩ := exists_forall_mem_iff_conj_mem hn hHK hH hK
  let e : K ≃ₜ* orthogonalStabilizer (n + 1) 1 :=
    { toFun := fun k ↦ ⟨c⁻¹ * k * c, (hcK _).1 k.2⟩
      invFun := fun l ↦ ⟨c * l * c⁻¹, (hcK _).2 (by
        have : c⁻¹ * (c * (l : orthogonalGroup (Fin (n + 1)) ℝ) * c⁻¹) * c = l := by group
        rw [this]
        exact l.2)⟩
      left_inv := fun k ↦ Subtype.ext (by
        change c * (c⁻¹ * (k : orthogonalGroup (Fin (n + 1)) ℝ) * c) * c⁻¹ = k
        group)
      right_inv := fun l ↦ Subtype.ext (by
        change c⁻¹ * (c * (l : orthogonalGroup (Fin (n + 1)) ℝ) * c⁻¹) * c = l
        group)
      map_mul' := fun k k' ↦ Subtype.ext (by
        change c⁻¹ * ((k : orthogonalGroup (Fin (n + 1)) ℝ) * k') * c = c⁻¹ * k * c * (c⁻¹ * k' * c)
        group)
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  refine (isRigidPair_orthogonalStabilizer (n := n) (by omega)).of_continuousMulEquiv e fun k ↦ ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact hcH k

/-! ### The points over `X - Σ` -/

section Points

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}

omit [T2Space X] [CompactSpace X] in
/-- The interior of `X` is a manifold of dimension `k + 3`. -/
theorem isLocallyEuclideanAt_of_notMem_boundary {q : X} (hq : q ∉ (𝓡∂ (k + 2 + 1)).boundary X) :
    IsLocallyEuclideanAt q (k + 2 + 1) := by
  have hX : IsManifoldWithBoundaryOfDim X (k + 2) := isManifoldWithBoundaryOfDim_of_chartedSpace
  rw [← manifoldBoundary_eq_boundary] at hq
  exact ((Cech.isLocallyEuclidean_iff.1
    (Cech.isLocallyEuclidean_compl_manifoldBoundary hX)) ⟨q, hq⟩).map
      ((isClosed_manifoldBoundary hX).isOpen_compl.isOpenEmbedding_subtypeVal)

omit [T2Space X] [CompactSpace X] in
include I in
/-- **The points over the interior of `X`** are regular points of type `O(n)/O(n - 2)`. -/
theorem IsKnotOrbitMap.isRegularOrbitPoint (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) {x : M}
    (hx : φ x ∉ (𝓡∂ (k + 2 + 1)).boundary X) :
    IsRegularOrbitPoint I (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℝ (Fin (2 * n + k)))
      (k + 2) x := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have hZ : ∀ q : X, q ∉ (𝓡∂ (k + 2 + 1)).boundary X → q ∉ Subtype.val '' Z := by
    rintro _ hq ⟨z, -, rfl⟩
    exact hq z.2
  refine hφ.toIsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq (IM := 𝓡 (2 * n + k)) I
    (fun y hy ↦ stabilizer_eq_of_le_of_knotStructure hn hφ.orbitTypeOf_eq
      (isClosed_stabilizer_of_contMDiffSMul I (𝓡 (2 * n + k)) x) (hZ _ hx) hx hy)
    (isLocallyEuclideanAt_of_notMem_boundary hx) ?_
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  filter_upwards [(hcl.isOpen_compl.preimage hφ.toIsOrbitMap.continuous).mem_nhds hx] with y hy
  rw [hφ.orbitTypeOf_eq, hφ.orbitTypeOf_eq, knotStructure, knotStructure, ite_eq_right (hZ _ hx),
    ite_eq_right (hZ _ hy), ite_eq_right hx, ite_eq_right hy]

omit [T2Space X] [CompactSpace X] in
include I in
/-- **The points over `∂X - Σ`** are special singular points of type `O(n)/O(n - 1)` with a rigid
representation (Bredon, *Introduction to Compact Transformation Groups*, p. 334). -/
theorem IsKnotOrbitMap.isRigidSpecialOrbitPoint (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n) {x : M}
    (hx : φ x ∈ (𝓡∂ (k + 2 + 1)).boundary X) (hxZ : φ x ∉ Subtype.val '' Z) :
    IsRigidSpecialOrbitPoint I (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) (k + 2) x := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have hcl := fun y : M ↦ isClosed_stabilizer_of_contMDiffSMul I (𝓡 (2 * n + k))
    (G := orthogonalGroup (Fin n) ℝ) y
  have hfix : ∀ y, φ y ∈ Subtype.val '' Z → ∀ g : orthogonalGroup (Fin n) ℝ, g • y = y := by
    intro y hy g
    have h1 := hφ.orbitTypeOf_eq y
    rw [(knotStructure_eq_top_iff hn).2 hy] at h1
    have h2 : stabilizer (orthogonalGroup (Fin n) ℝ) y = ⊤ := orbitType_mk_eq_top_iff.1 h1
    exact mem_stabilizer_iff.1 (h2 ▸ Subgroup.mem_top g)
  have hfix' : (∀ g : orthogonalGroup (Fin n) ℝ, g • x = x) → φ x ∈ Subtype.val '' Z := by
    intro h
    rw [← knotStructure_eq_top_iff hn (B := (𝓡∂ (k + 2 + 1)).boundary X), ← hφ.orbitTypeOf_eq]
    exact orbitType_mk_eq_top_iff.2 (eq_top_iff.2 fun g _ ↦ h g)
  have hAy : ∀ y : M, stabilizer (orthogonalGroup (Fin n) ℝ) y ≤
      stabilizer (orthogonalGroup (Fin n) ℝ) x → φ y ∉ Subtype.val '' Z :=
    fun y hy h ↦ hxZ (hfix' fun g ↦ hy (hfix y h g))
  have heq := fun (y : M) hy ↦ stabilizer_eq_iff_of_knotStructure hn hφ.orbitTypeOf_eq (hcl y) hxZ
      hx (hAy y hy) hy
  have h₃ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin (k + 2)))
    (⟨φ x, hx⟩ : (𝓡∂ (k + 2 + 1)).boundary X)
  obtain ⟨c, σ, hσ, hc, ht, s, hs, hsx⟩ :=
    hφ.toIsOrbitMap.exists_isProductSlice_of_boundary (IM := 𝓡 (2 * n + k)) (m := k + 2) I
      (B := (𝓡∂ (k + 2 + 1)).boundary X) (fun y hy ↦ (heq y hy.le).1 hy)
      (fun y hy ↦ by
        have hyB := fun hyB ↦ hy.ne ((heq y hy.le).2 hyB)
        exact ⟨hyB, isLocallyEuclideanAt_of_notMem_boundary hyB⟩)
      (by simpa using h₃) (mem_closure_compl_boundary _)
  let _ := orthogonalDistribMulAction σ
  let v₀ : EuclideanSpace ℝ (Fin c) := EuclideanSpace.single ⟨0, hc⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  let H := stabilizer (orthogonalGroup (Fin n) ℝ) (s (v₀, 0))
  have hH : ∀ g, g ∈ H ↔ ∃ l : stabilizer (orthogonalGroup (Fin n) ℝ) x,
      (l : orthogonalGroup (Fin n) ℝ) = g ∧ orthogonalOp σ l v₀ = v₀ :=
    fun g ↦ hs.mem_stabilizer_iff g v₀ 0
  have hHK : H ≤ stabilizer (orthogonalGroup (Fin n) ℝ) x := by
    intro g hg
    obtain ⟨l, rfl, -⟩ := (hH g).1 hg
    exact l.2
  have hσH : ∀ l, orthogonalOp σ l v₀ = v₀ ↔
      l ∈ H.subgroupOf (stabilizer (orthogonalGroup (Fin n) ℝ) x) := by
    intro l
    rw [Subgroup.mem_subgroupOf, hH]
    refine ⟨fun h ↦ ⟨l, rfl, h⟩, ?_⟩
    rintro ⟨l', hl', h⟩
    rwa [← Subtype.ext hl']
  have hv0 : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀
  -- The point `s(v₀, 0)` lies over the interior of `X`.
  have hsB : φ (s (v₀, 0)) ∉ (𝓡∂ (k + 2 + 1)).boundary X := by
    intro h
    have h1 := (heq _ hHK).2 h
    obtain ⟨l, hl⟩ := ht v₀ (-v₀) hv₀ (by rw [norm_neg, hv₀])
    have h2 : l ∈ H.subgroupOf (stabilizer (orthogonalGroup (Fin n) ℝ) x) := by
      rw [Subgroup.mem_subgroupOf]
      exact h1.ge l.2
    rw [(hσH l).2 h2] at hl
    have h3 : (2 : ℝ) • v₀ = 0 := by rw [two_smul]; nth_rw 2 [hl]; exact add_neg_cancel _
    exact hv0 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
  have hr : IsRigidPair (H.subgroupOf (stabilizer (orthogonalGroup (Fin n) ℝ) x)) := by
    refine isRigidPair_of_orbitType hn hHK ((hφ.orbitTypeOf_eq _).trans ?_)
      ((hφ.orbitTypeOf_eq x).trans ?_)
    · rw [knotStructure, ite_eq_right (hAy _ hHK), ite_eq_right hsB]
    · rw [knotStructure, ite_eq_right hxZ, ite_eq_left hx]
  exact .of_isProductSlice hσ hc ht ⟨v₀, _, hv₀, hσH, hr⟩ hs hsx

end Points

/-! ### Restriction to open sets -/

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {G : Type*} [Group G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {φ : M → X}

/-- Smoothness of a function on an open subset of the manifold `W`, for an open set `W ⊆ X`. -/
theorem contMDiffOn_comp_subtype_val_iff {W : Opens X} {U : Set W} (hU : IsOpen U) {F : X → ℝ} :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun w : W ↦ F w) U ↔
      ContMDiffOn J 𝓘(ℝ, ℝ) ∞ F (Subtype.val '' U) := by
  constructor
  · rintro h _ ⟨w, hw, rfl⟩
    exact (contMDiffAt_subtype_iff.1 (h.contMDiffAt (hU.mem_nhds hw))).contMDiffWithinAt
  · intro h w hw
    exact (contMDiffAt_subtype_iff.2 (h.contMDiffAt
      ((W.2.isOpenMap_subtype_val _ hU).mem_nhds ⟨w, hw, rfl⟩))).contMDiffWithinAt

/-- **Restriction of an orbit map.** An orbit map that is smooth off `Z` restricts over an open
set `W ⊆ X - Z` to a smooth orbit map. -/
theorem IsSmoothOrbitMapOff.isSmoothOrbitMap_restrict {Z : Set X}
    (hφ : IsSmoothOrbitMapOff G IM J Z φ) {W : Opens X} (hW : Disjoint (W : Set X) Z) {O : Opens M}
    (hO : ∀ p, p ∈ O ↔ φ p ∈ W) :
    letI := opensMulAction (G := G) O fun g p hp ↦ (hO _).2 (by
      rw [hφ.toIsOrbitMap.map_smul]
      exact (hO p).1 hp)
    IsSmoothOrbitMap G IM J (fun p : O ↦ (⟨φ p, (hO p).1 p.2⟩ : W)) := by
  let _ := opensMulAction (G := G) O fun g p hp ↦ (hO _).2 (by
    rw [hφ.toIsOrbitMap.map_smul]
    exact (hO p).1 hp)
  let ψ : O → W := fun p ↦ ⟨φ p, (hO p).1 p.2⟩
  have hpre : ∀ U : Set W, φ ⁻¹' (Subtype.val '' U) = Subtype.val '' (ψ ⁻¹' U) := by
    intro U
    ext p
    constructor
    · rintro ⟨w, hw, hwp⟩
      have hp : p ∈ O := (hO p).2 (hwp ▸ w.2)
      exact ⟨⟨p, hp⟩, by rwa [mem_preimage, show ψ ⟨p, hp⟩ = w from Subtype.ext hwp.symm], rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨ψ q, hq, rfl⟩
  refine ⟨⟨⟨fun w ↦ ?_, ?_, fun U hU ↦ ?_⟩, fun p q ↦ ?_⟩, fun U hU f ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hφ.toIsOrbitMap.surjective w.1
    exact ⟨⟨p, (hO p).2 (hp ▸ w.2)⟩, Subtype.ext hp⟩
  · exact (hφ.toIsOrbitMap.continuous.comp continuous_subtype_val).subtype_mk _
  · refine isOpen_induced_iff.2 ⟨φ '' (Subtype.val '' U),
      hφ.isOpenQuotientMap.isOpenMap _ (O.2.isOpenMap_subtype_val _ hU), ?_⟩
    ext w
    constructor
    · rintro ⟨-, ⟨p, hp, rfl⟩, hpw⟩
      exact ⟨p, hp, Subtype.ext hpw⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · refine Subtype.ext_iff.trans ((hφ.eq_iff _ _).trans ?_)
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  · let F : X → ℝ := Function.extend Subtype.val f 0
    have hF : (fun w : W ↦ F w) = f :=
      funext fun w ↦ Subtype.val_injective.extend_apply f 0 w
    have h1 := hφ.smooth_iff (Subtype.val '' U) (W.2.isOpenMap_subtype_val _ hU)
      (hW.mono_left (by rintro _ ⟨w, -, rfl⟩; exact w.2)) F
    have hψc : Continuous ψ :=
      (hφ.toIsOrbitMap.continuous.comp continuous_subtype_val).subtype_mk _
    rw [hpre, ← contMDiffOn_comp_subtype_val_iff hU, hF, ← contMDiffOn_comp_subtype_val_iff
      (hU.preimage hψc)] at h1
    rw [h1, ← hF]
    rfl

end Restrict

/-! ### The diffeomorphism off the fixed points -/

section Diffeo

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X}

include I in
/-- **Smoothing off the fixed points.** Let `M` and `M'` be `O(n)`-knot manifolds over `(X, Σ)`, and
let `u : M → M'` be an equivariant homeomorphism over `X` such that `u` and `u⁻¹` are smooth over a
neighbourhood of `Σ`. There is an equivariant diffeomorphism `M ≅ M'` over `X` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.6.3 (p. 331), applied as on p. 335). -/
theorem IsKnotOrbitMap.exists_diffeomorph_of_near (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z φ') (hcl : IsClosed Z) (hn : 2 ≤ n) {u : M → M'}
    (hu : IsHomeoOver (orthogonalGroup (Fin n) ℝ) φ φ' u) {A : Set X} (hA : IsOpen A)
    (hZA : Subtype.val '' Z ⊆ A)
    (huA : ContMDiffOn (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ u (φ ⁻¹' A))
    (hvA : ∀ v, LeftInverse v u → ContMDiffOn (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ v (φ' ⁻¹' A)) :
    ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧ ∀ p, φ' (f p) = φ p := by
  classical
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M
  have : SecondCountableTopology M' :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 * n + k))) M'
  obtain ⟨v, hv, hvu, huv⟩ := hu.exists_inverse
  have hvA' := hvA v hvu
  have hZ : IsClosed (Subtype.val '' Z : Set X) :=
    ((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _ hcl
  obtain ⟨U, hU, hZU, hUA⟩ := normal_exists_closure_subset hZ hA hZA
  obtain ⟨U₂, hU₂, hZU₂, hUU⟩ := normal_exists_closure_subset hZ hU hZU
  let W : Opens X := ⟨(Subtype.val '' Z)ᶜ, hZ.isOpen_compl⟩
  have hW : Disjoint (W : Set X) (Subtype.val '' Z) := disjoint_compl_left
  let O : Opens M := ⟨φ ⁻¹' W, W.2.preimage hφ.toIsOrbitMap.continuous⟩
  let O' : Opens M' := ⟨φ' ⁻¹' W, W.2.preimage hφ'.toIsOrbitMap.continuous⟩
  have hO : ∀ (g : orthogonalGroup (Fin n) ℝ) (p : M), p ∈ O → g • p ∈ O := fun g p hp ↦ by
    change φ (g • p) ∈ W
    rw [hφ.toIsOrbitMap.map_smul]
    exact hp
  have hO' : ∀ (g : orthogonalGroup (Fin n) ℝ) (p : M'), p ∈ O' → g • p ∈ O' := fun g p hp ↦ by
    change φ' (g • p) ∈ W
    rw [hφ'.toIsOrbitMap.map_smul]
    exact hp
  let _ := opensMulAction O hO
  let _ := opensMulAction O' hO'
  have := contMDiffSMul_opens (I := I) (IM := 𝓡 (2 * n + k)) O hO
  have := contMDiffSMul_opens (I := I) (IM := 𝓡 (2 * n + k)) O' hO'
  have hψ := hφ.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict hW (O := O) fun p ↦ Iff.rfl
  have hψ' := hφ'.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict hW (O := O') fun p ↦ Iff.rfl
  have hrig : IsRigidSpecialManifold I (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) O (k + 2) := by
    intro p
    have hp := isOpenPiece_opens (IM := 𝓡 (2 * n + k)) O hO
    by_cases hb : φ p ∈ (𝓡∂ (k + 2 + 1)).boundary X
    · exact .inr ((hp.isRigidSpecialOrbitPoint_iff p).1 (hφ.isRigidSpecialOrbitPoint I hn hb p.2))
    · exact .inl ((hp.isRegularOrbitPoint_iff p).1 (hφ.isRegularOrbitPoint I hn hb))
  have hrig' : IsRigidSpecialManifold I (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) O' (k + 2) := by
    intro p
    have hp := isOpenPiece_opens (IM := 𝓡 (2 * n + k)) O' hO'
    by_cases hb : φ' p ∈ (𝓡∂ (k + 2 + 1)).boundary X
    · exact .inr ((hp.isRigidSpecialOrbitPoint_iff p).1
        (hφ'.isRigidSpecialOrbitPoint I hn hb p.2))
    · exact .inl ((hp.isRegularOrbitPoint_iff p).1 (hφ'.isRegularOrbitPoint I hn hb))
  let u₀ : O → O' := fun p ↦ ⟨u p, by
    change φ' (u p) ∈ W
    rw [hu.comp_eq]
    exact p.2⟩
  let v₀ : O' → O := fun p ↦ ⟨v p, by
    change φ (v p) ∈ W
    rw [← hu.comp_eq, huv]
    exact p.2⟩
  have hu₀ : IsHomeoOver (orthogonalGroup (Fin n) ℝ) (fun p : O ↦ (⟨φ p, p.2⟩ : W))
      (fun p : O' ↦ (⟨φ' p, p.2⟩ : W)) u₀ :=
    ⟨⟨(hu.continuous.comp continuous_subtype_val).subtype_mk _,
      fun g p ↦ Subtype.ext (hu.map_smul g p), fun p ↦ Subtype.ext (hu.comp_eq p)⟩,
      v₀, (hv.comp continuous_subtype_val).subtype_mk _, fun p ↦ Subtype.ext (hvu p),
      fun p ↦ Subtype.ext (huv p)⟩
  have hsp : IsSpecialManifold I (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) O' (k + 2) :=
    fun p ↦ (hrig'.isLinearSpecialManifold p).imp id fun h ↦ h.isSpecialOrbitPoint
  have hinj : Injective u₀ := fun p q hpq ↦
    Subtype.ext (hvu.injective (congrArg Subtype.val hpq))
  have hcomp := hu₀.toIsMapOver.hasComparableSlices hinj hrig hsp hψ hψ'
  have hWc : Continuous (Subtype.val : W → X) := continuous_subtype_val
  have huC : IsSmoothNear (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) (fun p : O ↦ (⟨φ p, p.2⟩ : W)) u₀
      (Subtype.val ⁻¹' closure U) := by
    refine ⟨Subtype.val ⁻¹' A, hA.preimage hWc, preimage_mono hUA, fun p hp ↦ ?_⟩
    refine ContMDiffAt.contMDiffWithinAt ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_)
    exact contMDiffAt_subtype_iff.2 (huA.contMDiffAt
      ((hA.preimage hφ.toIsOrbitMap.continuous).mem_nhds hp))
  obtain ⟨w, hw₀, ⟨B, hB, hCB, hwB⟩, hwu⟩ := hcomp.exists_isSmoothNear hψ hψ' hu₀.toIsMapOver
    (T := Subtype.val ⁻¹' Uᶜ) (W := Subtype.val ⁻¹' (closure U₂)ᶜ) (hU.isClosed_compl.preimage hWc)
    (isClosed_closure.isOpen_compl.preimage hWc)
    (preimage_mono (compl_subset_compl.2 hUU)) (isClosed_closure.preimage hWc) huC
  have hwsm : ContMDiff (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ w := by
    refine contMDiffOn_univ.1 (hwB.mono fun p _ ↦ hCB ?_)
    by_cases hp : φ p ∈ U
    · exact Or.inl (subset_closure hp)
    · exact Or.inr hp
  have hw : IsDiffeoOver (orthogonalGroup (Fin n) ℝ) (𝓡 (2 * n + k)) (𝓡 (2 * n + k))
      (fun p : O ↦ (⟨φ p, p.2⟩ : W)) (fun p : O' ↦ (⟨φ' p, p.2⟩ : W)) w :=
    hcomp.isDiffeoOver hψ hψ' (hu₀.of_isMapOver I (𝓡 (2 * n + k)) hψ.toIsOrbitMap
      hψ'.toIsOrbitMap hw₀) hwsm
  obtain ⟨w', hw', hww, hww'⟩ := hw.exists_inverse
  have hwφ : ∀ p : O, φ' (w p) = φ p := fun p ↦ congrArg Subtype.val (hw.comp_eq p)
  let f : M → M' := fun p ↦ if hp : p ∈ O then w ⟨p, hp⟩ else u p
  let f' : M' → M := fun p ↦ if hp : p ∈ O' then w' ⟨p, hp⟩ else v p
  have hf : ∀ p : O, f p = w p := fun p ↦ dite_eq_left p.2
  have hf0 : ∀ p ∉ O, f p = u p := fun p hp ↦ dite_eq_right hp
  have hf' : ∀ p : O', f' p = w' p := fun p ↦ dite_eq_left p.2
  have hf0' : ∀ p ∉ O', f' p = v p := fun p hp ↦ dite_eq_right hp
  have huO : ∀ p ∉ O, u p ∉ O' := fun p hp h ↦ hp (by
    change φ p ∈ W
    rw [← hu.comp_eq]
    exact h)
  have hvO : ∀ p ∉ O', v p ∉ O := fun p hp h ↦ hp (by
    change φ' p ∈ W
    rw [← huv p, hu.comp_eq]
    exact h)
  have hff' : LeftInverse f' f := fun p ↦ by
    by_cases hp : p ∈ O
    · rw [hf ⟨p, hp⟩, hf', hww]
    · rw [hf0 p hp, hf0' _ (huO p hp), hvu]
  have hff : RightInverse f' f := fun p ↦ by
    by_cases hp : p ∈ O'
    · rw [hf' ⟨p, hp⟩, hf, hww']
    · rw [hf0' p hp, hf0 _ (hvO p hp), huv]
  have hfφ : ∀ p, φ' (f p) = φ p := fun p ↦ by
    by_cases hp : p ∈ O
    · rw [hf ⟨p, hp⟩, hwφ]
    · rw [hf0 p hp, hu.comp_eq]
  -- Near the fixed points `f` is equal to `u`.
  have hfu : ∀ p, φ p ∈ U₂ → f p = u p := fun p hpU ↦ by
    by_cases hp : p ∈ O
    · rw [hf ⟨p, hp⟩, hwu ⟨p, hp⟩ fun h ↦ h (subset_closure hpU)]
    · exact hf0 p hp
  have hfv : ∀ p, φ' p ∈ U₂ → f' p = v p := fun p hpU ↦ by
    have h1 : φ (f' p) ∈ U₂ := by rwa [← hfφ, hff]
    rw [← hvu (f' p), ← hfu _ h1, hff]
  have hmem : ∀ {x : X}, x ∉ (Subtype.val '' Z)ᶜ → x ∈ U₂ := fun hx ↦ hZU₂ (not_not.1 hx)
  have hUA₂ : U₂ ⊆ A := subset_closure.trans (hUU.trans (subset_closure.trans hUA))
  have hfs : ContMDiff (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ f := fun p ↦ by
    by_cases hp : p ∈ O
    · refine (contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : O))).1 ?_
      have h1 : (fun q : O ↦ f q) = Subtype.val ∘ w := funext hf
      rw [h1]
      exact (contMDiff_subtype_val.comp hw.contMDiff).contMDiffAt
    · have h1 := (hU₂.preimage hφ.toIsOrbitMap.continuous).mem_nhds (hmem hp)
      exact (huA.contMDiffAt (Filter.mem_of_superset h1 (preimage_mono hUA₂))).congr_of_eventuallyEq
        (Filter.mem_of_superset h1 hfu)
  have hfs' : ContMDiff (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ f' := fun p ↦ by
    by_cases hp : p ∈ O'
    · refine (contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : O'))).1 ?_
      have h1 : (fun q : O' ↦ f' q) = Subtype.val ∘ w' := funext hf'
      rw [h1]
      exact (contMDiff_subtype_val.comp hw').contMDiffAt
    · have h1 := (hU₂.preimage hφ'.toIsOrbitMap.continuous).mem_nhds (hmem hp)
      exact (hvA'.contMDiffAt
        (Filter.mem_of_superset h1 (preimage_mono hUA₂))).congr_of_eventuallyEq
        (Filter.mem_of_superset h1 hfv)
  refine ⟨⟨⟨f, f', hff', hff⟩, hfs, hfs'⟩, fun g p ↦ ?_, hfφ⟩
  change f (g • p) = g • f p
  by_cases hp : p ∈ O
  · rw [hf ⟨p, hp⟩]
    refine (hf (g • ⟨p, hp⟩ : O)).trans ?_
    rw [hw.map_smul]
    rfl
  · have hgp : g • p ∉ O := fun h ↦ hp (by
      have h1 := hO g⁻¹ _ h
      rwa [inv_smul_smul] at h1)
    rw [hf0 p hp, hf0 _ hgp, hu.map_smul]

end Diffeo

end TopComb
