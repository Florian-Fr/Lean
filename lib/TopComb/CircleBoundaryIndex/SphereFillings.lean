module

public import TopComb.CircleBoundaryIndex.Fillings
public import TopComb.CircleBoundaryIndex.PowerSumIndex
public import TopComb.GenusLocalization.PowerSumVanishing
public import TopComb.Homotopy.MooreSpaces.ConeHomology
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.HomotopySphereInvolutions.PointRemoval
public import TopComb.TransformationGroups.InfiniteSphereJoinAction
public import TopComb.TransformationGroups.SmoothSpecial.SpecialPieces
public import TopComb.TransformationGroups.WildPoints.Spheres
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

@[expose] public section

/-!
# The index of parallelizable fillings of a circle action on a homotopy sphere

* `TopComb.contractibleSpace_compl_of_homotopyEquiv_sphere`: a homotopy sphere without a point is
  contractible, in all dimensions `d ≥ 3`;
* `TopComb.FramedManifolds.cupIndex_eq_zero_of_circleAction`: the index of a closed manifold `Y`
  with a smooth circle action and a framing of `Y ∖ y₀` is zero if the action on the component of
  `y₀` is not trivial;
* `TopComb.FramedManifolds.fillingIndex_eq`: two parallelizable fillings of a non-trivial smooth
  circle action on a homotopy sphere of dimension `4n - 1` have the same index;
* `TopComb.FramedManifolds.fillingIndex_eq_of_diffeomorph`: the same for fillings of two oriented
  homotopy spheres with an equivariant orientation preserving diffeomorphism.
-/

noncomputable section

open Set Metric Module Function TauCeti Manifold Topology TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

open FramedManifolds StageTangent

section Spheres

variable {d : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- **Homotopy spheres without a point** are contractible, in all dimensions `d ≥ 3`. -/
theorem contractibleSpace_compl_of_homotopyEquiv_sphere (hd : 3 ≤ d)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    (e : ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) (p : S) :
    ContractibleSpace ({p}ᶜ : Set S) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) S
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := d) (by omega)
  have : SimplyConnectedSpace S := e.simplyConnectedSpace
  obtain ⟨θ, rfl, hθ, -⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (n := ⊤)
    (F := EuclideanSpace ℝ (Fin d)) p
  have := simplyConnectedSpace_compl_point hθ hd
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ({θ 0}ᶜ : Set S) :=
    inferInstanceAs (ChartedSpace _ (⟨{θ 0}ᶜ, isOpen_compl_singleton⟩ : Opens S))
  have hd₀ : d ≠ 0 := by omega
  exact contractibleSpace_compl_singleton hd₀
    (.of_homotopyEquiv e (Cech.isIntCohomologySphere_sphere hd₀ (by simp))) _

omit [T2Space S] [CompactSpace S] in
/-- **The real cohomology of a homotopy sphere** in the degrees `i ≠ 0, d`. -/
theorem subsingleton_absH_of_homotopyEquiv_sphere
    (e : ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) {i : ℕ}
    (hi : i ≠ 0) (hid : i ≠ d) : Subsingleton (AbsH ℝ S i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have : Subsingleton (AbsH ℝ (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (j + 1)) :=
    MooreSpace.subsingleton_cohomology_sphere ℝ hid
  exact (bijective_absPull_of_homotopyEquiv (k := ℝ) e (j + 1)).surjective.subsingleton

end Spheres

namespace FramedManifolds

variable {q : ℕ} {Y V W : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (q + 2))) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ Y] [MulAction Circle Y]
  [ContMDiffSMul (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ Circle Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **Circle actions on almost parallelizable manifolds.** Let `Y` be a closed connected manifold of
dimension `4n`, `n ≥ 1`, with a non-trivial smooth circle action and a framing of `Y ∖ y₀`. Then the
index of `Y` is zero. -/
theorem cupIndex_eq_zero_of_connected [ConnectedSpace Y] {n : ℕ} (hn : n ≠ 0)
    (hact : ∃ (g : Circle) (y : Y), g • y ≠ y) {y₀ : Y} {U : Opens Y} (hU : (U : Set Y) = {y₀}ᶜ)
    (hF : HasFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) U (Fin 1 → ℝ) W)
    (hm : 2 * n + 2 * n = q + 2) (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) : cupIndex hm μ = 0 := by
  have : IsManifold 𝓘(ℝ, 𝔼) 1 Y := .of_le (n := ∞) (by simp)
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact 𝔼 Y
  obtain ⟨l, B, ⟨T⟩⟩ := exists_tangentModel (IM := 𝓘(ℝ, 𝔼)) (M := Y)
  obtain ⟨r, hr⟩ : ∃ r, B.bundle.HasRank r := B.bundle.exists_hasRank
  exact T.cupIndex_eq_zero hU hF hr
    (GenusLocalization.powerSum_tangentModel_eq_zero hn (by simp; omega) hact hU hF T hr) hm μ

/-- **Circle actions on almost parallelizable manifolds**, without the connectedness of `Y`: it is
assumed that the action on the component of `y₀` is not trivial. -/
theorem cupIndex_eq_zero_of_circleAction {n : ℕ} (hn : n ≠ 0) {y₀ : Y}
    (hact : ∃ (g : Circle), ∃ y ∈ connectedComponent y₀, g • y ≠ y) {U : Opens Y}
    (hU : (U : Set Y) = {y₀}ᶜ)
    (hF : HasFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) U (Fin 1 → ℝ) W)
    (hm : 2 * n + 2 * n = q + 2) (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) : cupIndex hm μ = 0 := by
  have : IsManifold 𝓘(ℝ, 𝔼) 1 Y := .of_le (n := ∞) (by simp)
  have : ContinuousSMul Circle Y := ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, 𝔼)) ∞
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace 𝔼 Y
  let C : Opens Y := ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  let D : Opens Y := ⟨(connectedComponent y₀)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  let O : Bool → Opens Y := fun b ↦ bif b then C else D
  have hO : ∀ b, CompactSpace (O b) := by
    rintro (_ | _)
    · exact isCompact_iff_compactSpace.1 isOpen_connectedComponent.isClosed_compl.isCompact
    · exact isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have (b : Bool) : FiniteDimensional ℝ (AbsH ℝ (O b) (2 * n)) := finiteDimensional_absH ℝ _ 𝔼 _
  obtain ⟨ν, -, hν⟩ := cupIndex_eq_sum (fun b ↦ (⟨Subtype.val, continuous_subtype_val⟩ : C(O b, Y)))
    (fun b ↦ (O b).2.isOpenEmbedding_subtypeVal) (by
      constructor
      · rintro ⟨_ | _, x, hx⟩ ⟨_ | _, y, hy⟩ (rfl : x = y)
        · rfl
        · exact absurd hy hx
        · exact absurd hx hy
        · rfl
      · intro y
        by_cases hy : y ∈ connectedComponent y₀
        · exact ⟨⟨true, y, hy⟩, rfl⟩
        · exact ⟨⟨false, y, hy⟩, rfl⟩) hm μ
  rw [hν, Fintype.sum_bool]
  -- the component of the point
  have h1 : cupIndex hm (ν true) = 0 := by
    have hG : ∀ (g : Circle) (c : Y), c ∈ C → g • c ∈ C := fun g c hc ↦ by
      have h2 : IsPreconnected (range fun h : Circle ↦ h • c) :=
        isPreconnected_range (continuous_id.smul continuous_const)
      have h3 := h2.subset_connectedComponent ⟨1, one_smul Circle c⟩ (mem_range_self g)
      rwa [← connectedComponent_eq (show c ∈ connectedComponent y₀ from hc)] at h3
    let _ : MulAction Circle C := opensMulAction C hG
    have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, 𝔼) ∞ Circle C := contMDiffSMul_opens C hG
    have : CompactSpace C := hO true
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨g, y, hy, hgy⟩ := hact
    let y₁ : C := ⟨y₀, mem_connectedComponent⟩
    let U₁ : Opens C := ⟨{y₁}ᶜ, isOpen_compl_singleton⟩
    let j : U₁ → U := fun x ↦ ⟨x.1.1, hU.ge fun h ↦ x.2 (Subtype.ext h)⟩
    have hj : IsLocalDiffeomorph 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ j := fun x ↦
      .of_comp_left (f := (Subtype.val : U → Y))
        ((isLocalDiffeomorph_subtype_val x).comp (g := (Subtype.val : C → Y))
          (hg := isLocalDiffeomorph_subtype_val _)) (isLocalDiffeomorph_subtype_val _)
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _).continuousAt
    exact cupIndex_eq_zero_of_connected (Y := C) hn
      ⟨g, ⟨y, hy⟩, fun h ↦ hgy (congrArg Subtype.val h)⟩ (y₀ := y₁) (U := U₁) rfl
      (hF.of_isLocalDiffeomorph hj) hm _
  -- the other components
  have h2 : cupIndex hm (ν false) = 0 := by
    have : CompactSpace D := hO false
    let j : D → U := fun x ↦ ⟨x.1, hU.ge fun h ↦ x.2 (h ▸ mem_connectedComponent)⟩
    have hj : IsLocalDiffeomorph 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ j := fun x ↦
      .of_comp_left (f := (Subtype.val : U → Y))
        (isLocalDiffeomorph_subtype_val (U := D) x) (isLocalDiffeomorph_subtype_val _)
        (Continuous.subtype_mk continuous_subtype_val _).continuousAt
    exact cupIndex_eq_zero_of_framing (E := 𝔼) (M := D) (by simp) (even_two_mul n) (by omega) hm
      (hF.of_isLocalDiffeomorph hj) _
  rw [h1, h2, add_zero]

/-- **The index of parallelizable fillings.** Let `S` be a closed oriented smooth manifold of
dimension `4n - 1` that is homotopy equivalent to the sphere, with a non-trivial smooth circle
action, and let `W` and `W'` be compact oriented smooth circle manifolds that are parallelizable and
have the oriented equivariant boundary `S`. Then `τ(W) = τ(W')`. -/
theorem fillingIndex_eq {m n : ℕ} (hm : m + 1 = 4 * n)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x) {W W' : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [MulAction Circle W] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
    [MulAction Circle W'] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w)
    {i' : S → W'} {w'} (hW' : IsCircleFilling o i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W') : fillingIndex hm w = fillingIndex hm w' := by
  obtain ⟨e⟩ := hS
  obtain ⟨g, p, hp⟩ := hne
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have : Nonempty S := ⟨p⟩
  have : ContractibleSpace ({p}ᶜ : Set S) :=
    contractibleSpace_compl_of_homotopyEquiv_sphere (by omega) e p
  obtain ⟨Y, _, _, _, _, _, _, _, σ, μ, hσ, hσG, hF, hμ⟩ := exists_closed_of_fillings hm
    (subsingleton_absH_of_homotopyEquiv_sphere e (by omega) (by omega))
    (subsingleton_absH_of_homotopyEquiv_sphere e (by omega) (by omega)) p hW hW' hT hT'
    (Fin 1 → ℝ)
  have : ConnectedSpace S := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (q + 1 + 1))) 1) :=
      simplyConnectedSpace_sphere_euclideanSpace (by omega)
    have : SimplyConnectedSpace S := e.simplyConnectedSpace
    infer_instance
  have h1 := cupIndex_eq_zero_of_circleAction (q := q) (n := n) (by omega) (y₀ := σ p)
    ⟨g, σ p, mem_connectedComponent, fun h ↦ hp (hσ ((hσG g p).trans h))⟩
    (U := ⟨{σ p}ᶜ, isOpen_compl_singleton⟩) rfl (hF _ rfl) (by omega) μ
  exact sub_eq_zero.1 (hμ.symm.trans h1)

/-- **Fillings and diffeomorphisms.** If `φ : S → S'` is an equivariant diffeomorphism with
`φ_*[S] = [S']`, then a filling of `S'` is a filling of `S`. -/
theorem IsCircleFilling.comp_diffeomorph {m : ℕ} {S S' : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S'] [MulAction Circle S']
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m}
    {o' : HomologicalOrientation S' (EuclideanSpace ℝ (Fin m)) m}
    (φ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S') (hφ : ∀ (g : Circle) (x : S), φ (g • x) = g • φ x)
    (hφo : o.mapFundamentalClass (by simp) ⟨φ, φ.continuous⟩ = o'.fundamentalClass (by simp))
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    [MulAction Circle W] {i : S' → W} {w} (hW : IsCircleFilling o' i w) :
    IsCircleFilling o (i ∘ φ) w where
  isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph φ hW.isSmoothEmbedding
  range_eq := (φ.surjective.range_comp i).trans hW.range_eq
  map_smul g x := (congrArg i (hφ g x)).trans (hW.map_smul g (φ x))
  isRelFundamentalClass := hW.isRelFundamentalClass
  boundary_eq := by
    rw [hW.boundary_eq, ← hφo, HomologicalOrientation.mapFundamentalClass_def]
    exact (congrArg (fun F ↦ F.hom (o.fundamentalClass (by simp)))
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp (TopCat.ofHom ⟨φ, φ.continuous⟩)
          (TopCat.ofHom (⟨fun x ↦ ⟨i x, hW.range_eq ▸ mem_range_self x⟩,
            hW.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _⟩ :
              C(S', (𝓡∂ (m + 1)).boundary W))))).symm

/-- **The index of parallelizable fillings of equivalent actions.** Let `S` and `S'` be closed
oriented smooth manifolds of dimension `4n - 1` with smooth circle actions, let `S` be homotopy
equivalent to the sphere, with a non-trivial action, and let `φ : S → S'` be an equivariant
orientation preserving diffeomorphism. If `W` and `W'` are parallelizable compact oriented smooth
circle manifolds with the boundaries `S` and `S'`, then `τ(W) = τ(W')`. -/
theorem fillingIndex_eq_of_diffeomorph {m n : ℕ} (hm : m + 1 = 4 * n)
    {S S' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S'] [MulAction Circle S']
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (o' : HomologicalOrientation S' (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x)
    (φ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S') (hφ : ∀ (g : Circle) (x : S), φ (g • x) = g • φ x)
    (hφo : o.mapFundamentalClass (by simp) ⟨φ, φ.continuous⟩ = o'.fundamentalClass (by simp))
    {W W' : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [MulAction Circle W] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
    [MulAction Circle W'] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w)
    {i' : S' → W'} {w'} (hW' : IsCircleFilling o' i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W') : fillingIndex hm w = fillingIndex hm w' := by
  exact fillingIndex_eq hm hS o hne hW (hW'.comp_diffeomorph φ hφ hφo) hT hT'

end FramedManifolds

end TopComb
