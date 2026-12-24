module

public import TopComb.TransformationGroups.OverHigherDisksFrames
public import TopComb.TransformationGroups.SecondClassificationTheoremExists
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

/-!
# Every `O(N)`-space over `D^{k+1}` with these orbit types is some `X_φ`

The exhaustion in Exercise V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 295: for `k ≥ 2`, every Hausdorff `O(N)`-space `W` over `D^{k+1}` with
orbit type `O(N)/O(N - m)` over `S^k` and `O(N)/O(N - m - 1)` over the interior is equivalent over
`D^{k+1}` to `X_φ` for some `φ : S^k → S^m`
(`TopComb.exists_coneSpaceOver_equivalent`).

Let `K = O(N - m)`, `H = O(N - m - 1)` and `S = (N(H) ∩ N(K))/H`. As `(O(N)/K)^H` is connected,
`W` is proper: over the collar it is `M_π ×_S Q` for a principal `S`-bundle `Q → S^k`. Over the
rest `X₁` of the disk, which is contractible, `W` has an equivariant map to `O(N)/H`, that is, a
frame `μ(w)` with `m + 1` orthonormal columns. The frame of the points fixed by `H` over the inner
end of the collar gives matrices `n̂(q) ∈ O(m + 1)`, `q ∈ Q`, and `n̂(sq)⁻¹ e_m = ± n̂(q)⁻¹ e_m`. So
`q ↦ n̂(q)⁻¹ e_m` defines a map `S^k → ℝP^m`, which lifts to `φ : S^k → S^m`, as `S^k` is simply
connected. The frames `g (e₀, …, e_m) A(ρ e_m) n̂(q)` over the collar, `ρ` the radius, and
`μ(w) A(v_φ(x))` over `X₁` give the equivariant map `W → X_φ` over `D^{k+1}`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology Filter TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

variable {k m N : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- `J = (e₀, …, e_m)`, an `N × (m+1)` matrix. -/
local notation "J" => frameMatrix N (m + 1) (m + 1)

/-- `O(N - m - 1) ⊆ O(N - m)`. -/
theorem orthogonalStabilizer_succ_le (N m : ℕ) :
    orthogonalStabilizer N (m + 1) ≤ orthogonalStabilizer N m :=
  orthogonalStabilizer_antitone N (Nat.le_succ m)

set_option quotPrecheck false in
/-- The mapping cylinder `M_π` of `π : O(N)/O(N - m - 1) → O(N)/O(N - m)`. -/
local notation "Mπ" => TauCeti.MappingCylinder
  (cosetProjection (orthogonalStabilizer_succ_le N m)).toContinuousMap

/-! ### The frames over the collar -/

section Collar

/-- The radius `(2 + t)/3` of the point of the collar at height `t` in the cylinder. -/
def cylinderRadius (t : I) : I :=
  unitRadius (unitInterval.symm t)

theorem coe_cylinderRadius_one : (cylinderRadius 1 : ℝ) = 1 := by
  simp [cylinderRadius, unitRadius]

theorem norm_radius_smul_lastVector_le (t : I) : ‖(t : ℝ) • lastVector m‖ ≤ 1 := by
  rw [norm_smul, norm_lastVector, mul_one, Real.norm_of_nonneg t.2.1]
  exact t.2.2

theorem defectRoot_lastVector : defectRoot (lastVector m) = 1 - outer (lastVector m) := by
  rw [defectRoot, rootCoeff, norm_lastVector]
  norm_num

/-- **The frames `[t, gH] ↦ g J A(ρ(t) e_m)`** of the mapping cylinder `M_π`. -/
def cylinderFrame (hN : m + 1 ≤ N) : C(Mπ, Matrix (Fin N) (Fin (m + 1)) ℝ) :=
  MappingCylinder.lift
    ⟨fun p => cosetFrame hN le_rfl p.2 * defectRoot ((cylinderRadius p.1 : ℝ) • lastVector m),
      ((cosetFrame hN le_rfl).continuous.comp continuous_snd).matrix_mul
        (continuous_defectRoot.comp ((continuous_subtype_val.comp (continuous_unitRadius.comp
          (continuous_symm.comp continuous_fst))).smul continuous_const))⟩
    (cosetFrame hN (Nat.le_succ m)) fun x => by
      induction x using QuotientGroup.induction_on with
      | H g =>
        change cosetFrame hN le_rfl (g : orthogonalGroup (Fin N) ℝ ⧸ _) *
          defectRoot ((cylinderRadius 1 : ℝ) • lastVector m) =
            cosetFrame hN (Nat.le_succ m) (g : orthogonalGroup (Fin N) ℝ ⧸ _)
        rw [coe_cylinderRadius_one, one_smul, defectRoot_lastVector, cosetFrame_mk, cosetFrame_mk,
          Matrix.mul_assoc, frame_mul_one_sub_outer]

theorem cylinderFrame_mkCyl (hN : m + 1 ≤ N) (t : I) (g : orthogonalGroup (Fin N) ℝ) :
    cylinderFrame hN (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) =
      g.1 * J * defectRoot ((cylinderRadius t : ℝ) • lastVector m) := by
  rw [cylinderFrame, MappingCylinder.lift_mkCyl]
  rfl

/-- Every point of `M_π` is a `[t, gH]`. -/
theorem exists_eq_mkCyl (x : Mπ) : ∃ (t : I) (g : orthogonalGroup (Fin N) ℝ),
    x = MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _)) := by
  induction x using MappingCylinder.ind with
  | cyl p =>
    obtain ⟨t, y⟩ := p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨t, g, rfl⟩
  | base y =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨1, g, (MappingCylinder.mkCyl_one
      (f := (cosetProjection (orthogonalStabilizer_succ_le N m)).toContinuousMap)
        (g : orthogonalGroup (Fin N) ℝ ⧸ _)).symm⟩

theorem compressFrame_mul_defectRoot (hN : m + 1 ≤ N) {n : orthogonalGroup (Fin N) ℝ}
    (hn : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ)))
    (hn' : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N m : Set (orthogonalGroup (Fin N) ℝ))) (t : ℝ) :
    compressFrame m n * defectRoot (t • lastVector m) =
      defectRoot (t • lastVector m) * compressFrame m n := by
  have h : outer (t • lastVector m) = t ^ 2 • outer (lastVector m) := by
    ext i j
    rw [outer_apply, Matrix.smul_apply, outer_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [defectRoot, h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    compressFrame_mul_outer hN hn hn']

end Collar

/-! ### The map `S^k → S^m` of the collar -/

section Bundle

variable {Q : Type*} [TopologicalSpace Q]
  [MulAction (normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) Q] {pQ : Q → 𝕊 k}
  (hQ : HasEquivariantCharts (normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) pQ)
  (ν : C(Q, orthogonalGroup (Fin (m + 1)) ℝ))
  (hν : ∀ (n : ↥(Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ)) ⊓
        Subgroup.normalizer (orthogonalStabilizer N m : Set (orthogonalGroup (Fin N) ℝ)))) q,
    (ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n • q)).1 =
      compressFrame m n.1 * (ν q).1)

theorem inv_smul_lastVector_mem (g : orthogonalGroup (Fin (m + 1)) ℝ) :
    g⁻¹ • lastVector m ∈ 𝕊 m := by
  rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_smul, norm_lastVector]

/-- The point `ν(q)⁻¹ e_m` of `S^m`. -/
def poleMap : C(Q, 𝕊 m) :=
  ⟨fun q => ⟨(ν q)⁻¹ • lastVector m, inv_smul_lastVector_mem (ν q)⟩,
    Continuous.subtype_mk (continuous_orthogonalGroup_smul ν.continuous.inv continuous_const) _⟩

theorem coe_poleMap (q : Q) : (poleMap ν q).1 = (ν q)⁻¹ • lastVector m :=
  rfl

/-- Unit vectors with the same `v vᵀ` agree up to sign. -/
theorem eq_or_eq_neg_of_outer_eq {v w : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : outer v = outer w) : v = w ∨ v = -w := by
  have h1 : inner ℝ v w ^ 2 = 1 := by
    rw [← trace_outer_mul_outer, h, outer_mul_outer, hw, one_pow, one_smul, trace_outer, hw,
      one_pow]
  rw [pow_two] at h1
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one hv hw).1 h2)
  · refine Or.inr ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv ((norm_neg w).trans hw)).1 ?_)
    rw [inner_neg_right, h2, neg_neg]

include hν in
theorem poleMap_smul (hN : m + 1 ≤ N)
    (a : normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) (q : Q) :
    poleMap ν (a • q) = poleMap ν q ∨ poleMap ν (a • q) = -poleMap ν q := by
  obtain ⟨n, rfl⟩ := surjective_normalizerInfQuotientMk _ a
  have hn := Subgroup.mem_inf.1 n.2
  have h : outer (poleMap ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n •
      q)).1 = outer (poleMap ν q).1 := by
    have h1 : ∀ q, outer (poleMap ν q).1 = (ν q).1ᵀ * outer (lastVector m) * (ν q).1 := fun q => by
      rw [coe_poleMap, ← mul_outer_mul_transpose]
      change (ν q).1ᵀ * _ * (ν q).1ᵀᵀ = _
      rw [transpose_transpose]
    rw [h1, h1, hν, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (ν q).1, ← compressFrame_mul_outer hN hn.1 hn.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ᵀ (compressFrame m _), transpose_compressFrame_mul hN hn.1,
      Matrix.one_mul, Matrix.mul_assoc]
  exact (eq_or_eq_neg_of_outer_eq (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) h).imp
    Subtype.ext Subtype.ext

theorem locallyPathConnectedSpace_euclideanSphere (k : ℕ) :
    LocallyPathConnectedSpace (𝕊 k) :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _

include hQ hν in
/-- **The map `φ : S^k → S^m`, `k ≥ 2`, with `φ(p(q)) = ± ν(q)⁻¹ e_m`**: the lift of the map
`S^k → ℝP^m` induced by `q ↦ ν(q)⁻¹ e_m`. -/
theorem exists_sphereMap (hk : 2 ≤ k) (hN : m + 1 ≤ N) :
    ∃ φ : C(𝕊 k, 𝕊 m), ∀ q, φ (pQ q) = poleMap ν q ∨ φ (pQ q) = -poleMap ν q := by
  have := simplyConnectedSpace_euclideanSphere hk
  have := locallyPathConnectedSpace_euclideanSphere k
  let f : C(Q, RealProjectiveSpace m) := ⟨fun q => RealProjectiveSpace.mk m (poleMap ν q),
    (RealProjectiveSpace.isCoveringMap_mk m).continuous.comp (poleMap ν).continuous⟩
  have hf : FactorsThrough f pQ := fun q q' h => by
    obtain ⟨a, rfl⟩ := hQ.exists_smul_eq h
    exact ((RealProjectiveSpace.mk_eq_mk_iff m _ _).2 (poleMap_smul ν hν hN a q)).symm
  let Φ : C(𝕊 k, RealProjectiveSpace m) := hQ.isQuotientMap_proj.lift f hf
  have hΦ : ∀ q, Φ (pQ q) = RealProjectiveSpace.mk m (poleMap ν q) := fun q =>
    ContinuousMap.congr_fun (hQ.isQuotientMap_proj.lift_comp f hf) q
  obtain ⟨b₀⟩ : Nonempty (𝕊 k) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨y₀, hy₀⟩ := RealProjectiveSpace.mk_surjective m (Φ b₀)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ :=
    (RealProjectiveSpace.isCoveringMap_mk m).existsUnique_continuousMap_lifts Φ b₀ y₀ hy₀
  refine ⟨φ, fun q => (RealProjectiveSpace.mk_eq_mk_iff m _ _).1 ?_⟩
  rw [← hΦ]
  exact congrFun hφ (pQ q)

/-- **The frames `[[t, gH], q] ↦ g J A(ρ(t) e_m) ν(q)`** over the collar. -/
def collarFrame (hN : m + 1 ≤ N) (hν : ∀ n q,
    (ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n • q)).1 =
      compressFrame m n.1 * (ν q).1) :
    C(BalancedProduct (normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) Mπ Q,
      Matrix (Fin N) (Fin (m + 1)) ℝ) :=
  ⟨Quotient.lift (fun p : Mπ × Q => cylinderFrame hN p.1 * (ν p.2).1) fun p p' h => by
      obtain ⟨a, rfl⟩ := h
      obtain ⟨n, rfl⟩ := surjective_normalizerInfQuotientMk _ a
      obtain ⟨x, q⟩ := p'
      obtain ⟨t, g, rfl⟩ := exists_eq_mkCyl x
      have hn := Subgroup.mem_inf.1 n.2
      have hni := transpose_compressFrame_mul hN hn.1
      change cylinderFrame hN (normalizerInfQuotientMk _ n • MappingCylinder.mkCyl _ _) *
        (ν (normalizerInfQuotientMk _ n • q)).1 = cylinderFrame hN (MappingCylinder.mkCyl _ _) *
          (ν q).1
      rw [normalizerInfQuotientMk_smul_mkCyl, cylinderFrame_mkCyl, cylinderFrame_mkCyl, hν]
      change g.1 * (n.1⁻¹ : orthogonalGroup (Fin N) ℝ).1 * J * _ * _ = _
      rw [Matrix.mul_assoc g.1, mul_frame_eq hN (Subgroup.inv_mem _ hn.1), compressFrame_inv,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (ν q).1,
        ← compressFrame_mul_defectRoot hN hn.1 hn.2, ← Matrix.mul_assoc g.1,
        Matrix.mul_assoc (g.1 * J), ← Matrix.mul_assoc _ _ (ν q).1, ← Matrix.mul_assoc _ᵀ, hni,
        Matrix.one_mul, ← Matrix.mul_assoc],
    Continuous.quotient_lift (((cylinderFrame hN).continuous.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp (ν.continuous.comp continuous_snd))) _⟩

theorem collarFrame_mk (hN : m + 1 ≤ N) (hν) (t : I) (g : orthogonalGroup (Fin N) ℝ) (q : Q) :
    collarFrame ν hN hν (BalancedProduct.mk _
      (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) q) =
      g.1 * J * defectRoot ((cylinderRadius t : ℝ) • lastVector m) * (ν q).1 := by
  change cylinderFrame hN (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) *
    (ν q).1 = _
  rw [cylinderFrame_mkCyl]

end Bundle

/-! ### The equivalence -/

section Main

universe w

variable {W : Type w} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin N) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin N) ℝ) W] [T2Space W]

theorem connectedSpace_euclideanSphere (hk : 1 ≤ k) : ConnectedSpace (𝕊 k) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk) 0 zero_le_one)

/-- **The spaces of Exercise V.8 are proper** over the collar of the disk, since
`(O(N)/O(N - m))^{O(N - m - 1)}` is connected. -/
theorem isProper_diskCollar (hk : 1 ≤ k) (hN : m + 1 ≤ N) (s : SpaceOver (diskStructure k m N) W) :
    IsProper.{0, 0, w, w} (orthogonalStabilizer_succ_le N m) (ballCollar k) s := by
  have := connectedSpace_euclideanSphere hk
  have h := isProperTube_of_isPreconnected (orthogonalStabilizer_succ_le N m)
    (s.collarPart (ballCollar k)) (isFiniteDimRealLieGroup_orthogonalGroup N)
    (HereditarilyParacompact.of_metrizableSpace) (isClosed_orthogonalStabilizer N (m + 1))
    (isClosed_orthogonalStabilizer N m) (isPreconnected_fixedPointsNormalizer_frame hN)
    (fun b => diskStructure_diskCollar_zero b) fun z hz => diskStructure_of_ne _ fun b hb =>
      hz (congrArg Prod.snd ((ballCollar k).injective_onI hb))
  let j : ↥(s.part (range (ballCollar k).collarMap)) ≃ₜ
      ↥(s.proj ⁻¹' range (ballCollar k).onI) :=
    Homeomorph.setCongr (by rw [s.coe_part, BoundaryCollar.range_collarMap])
  exact isProper_of_isProperTube _ (ballCollar k) s (s.collarPart (ballCollar k)) j
    (fun g w => rfl) (fun w => (s.onI_collarPart_proj (ballCollar k) w).symm) h

theorem transpose_cosetFrame_mul (hN : m + 1 ≤ N)
    (q : orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N (m + 1)) :
    (cosetFrame hN le_rfl q)ᵀ * cosetFrame hN le_rfl q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H g => rw [cosetFrame_mk, transpose_mul_self_smul, transpose_frame_mul_frame hN]

/-- **Every space of Exercise V.8 is some `X_φ`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.8 (p. 295)). Let `k ≥ 2` and `m + 1 ≤ N`. Every Hausdorff `O(N)`-space over
`D^{k+1}` with orbit type `O(N)/O(N - m)` over `S^k` and `O(N)/O(N - m - 1)` over the interior is
equivalent over `D^{k+1}` to `X_φ` for some map `φ : S^k → S^m`. -/
theorem exists_coneSpaceOver_equivalent (hk : 2 ≤ k) (hN : m + 1 ≤ N)
    (s : SpaceOver (diskStructure k m N) W) :
    ∃ φ : C(𝕊 k, 𝕊 m), s.Equivalent (coneSpaceOver hN φ) := by
  classical
  let c := ballCollar k
  obtain ⟨Q, _, _, _, pQ, hQ, e, he, hep⟩ := isProper_diskCollar (one_le_two.trans hk) hN s
  -- the frames over the rest of the disk
  have : ContractibleSpace (𝔻 k) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  have hreg : ∀ x : c.regular, diskStructure k m N x.1 =
      OrbitType.mk (orthogonalStabilizer N (m + 1)) := fun x => diskStructure_of_ne _ fun b hb => by
    have h := x.2
    rw [hb] at h
    exact zero_ne_one ((diskCollar_mem_regular_iff b 0).1 h)
  obtain ⟨κ, hκ⟩ := exists_map_coset_of_contractible (isFiniteDimRealLieGroup_orthogonalGroup N)
    (HereditarilyParacompact.of_metrizableSpace) (s.restrict c.regular)
    (isClosed_orthogonalStabilizer N (m + 1)) hreg
  let M₁ : C(s.part c.regular, Matrix (Fin N) (Fin (m + 1)) ℝ) := (cosetFrame hN le_rfl).comp κ
  have hM₁s : ∀ (g : orthogonalGroup (Fin N) ℝ) w, M₁ (g • w) = g.1 * M₁ w := fun g w => by
    change cosetFrame hN le_rfl (κ (g • w)) = g.1 * cosetFrame hN le_rfl (κ w)
    rw [hκ, cosetFrame_smul]
  have hM₁t : ∀ w, (M₁ w)ᵀ * M₁ w = 1 := fun w => transpose_cosetFrame_mul hN _
  -- the points of the collar
  let w : I → orthogonalGroup (Fin N) ℝ → Q → W := fun t g q => (e (BalancedProduct.mk _
    (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) q)).1
  have hw : ∀ y : ↥(s.proj ⁻¹' range c.onI), ∃ t g q, y.1 = w t g q := fun y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨x, q⟩ := z
    obtain ⟨t, g, rfl⟩ := exists_eq_mkCyl x
    exact ⟨t, g, q, rfl⟩
  have hwp : ∀ t g q, s.proj (w t g q) = polar (cylinderRadius t) (pQ q) := fun t g q => by
    refine (hep _ _).trans ?_
    rw [MappingCylinder.height_mkCyl]
    rfl
  have hws : ∀ t g g' q, w t (g * g') q = g • w t g' q := fun t g g' q => by
    refine Eq.trans ?_ (he g _ q)
    rw [MappingCylinder.smul_mkCyl]
    rfl
  have hw0 : ∀ g q, w 0 g q ∈ s.part c.regular := fun g q => by
    change s.proj (w 0 g q) ∈ c.regular
    have h : s.proj (w 0 g q) = c.onI (pQ q, 1) := by
      rw [hwp]
      change polar (unitRadius (unitInterval.symm 0)) _ = (ballCollar k).onI _
      rw [unitInterval.symm_zero, diskCollar_onI]
    rw [h]
    exact (diskCollar_mem_regular_iff (pQ q) 1).2 rfl
  let w₀ : Q → s.part c.regular := fun q => ⟨w 0 1 q, hw0 1 q⟩
  have hw₀c : Continuous w₀ := (continuous_subtype_val.comp (e.continuous.comp
    (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)))).subtype_mk _
  -- the matrices `ν(q)`
  have hfix : ∀ q, J * ((J)ᵀ * M₁ (w₀ q)) = M₁ (w₀ q) := fun q =>
    frame_mul_transpose_mul_eq_of_forall le_rfl fun g hg => by
      rw [← hM₁s]
      congr 1
      apply Subtype.ext
      change g • w 0 1 q = w 0 1 q
      rw [← hws, mul_one]
      have h : (g : orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N (m + 1)) =
          (1 : orthogonalGroup (Fin N) ℝ) := by
        rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
        exact hg
      change (e (BalancedProduct.mk _ (MappingCylinder.mkCyl _ (0, _)) q)).1 = _
      rw [h]
  have hνm : ∀ q, (J)ᵀ * M₁ (w₀ q) ∈ orthogonalGroup (Fin (m + 1)) ℝ := fun q => by
    rw [mem_orthogonalGroup_iff']
    have h : (J * ((J)ᵀ * M₁ (w₀ q)))ᵀ * (J * ((J)ᵀ * M₁ (w₀ q))) = 1 := by rw [hfix, hM₁t]
    rwa [transpose_mul J, Matrix.mul_assoc, ← Matrix.mul_assoc (J)ᵀ J,
      transpose_frame_mul_frame hN, Matrix.one_mul] at h
  let ν : C(Q, orthogonalGroup (Fin (m + 1)) ℝ) := ⟨fun q => ⟨(J)ᵀ * M₁ (w₀ q), hνm q⟩,
    (continuous_const.matrix_mul (M₁.continuous.comp hw₀c)).subtype_mk _⟩
  have hJν : ∀ q, J * (ν q).1 = M₁ (w₀ q) := hfix
  have hM₁w : ∀ g q, M₁ ⟨w 0 g q, hw0 g q⟩ = g.1 * J * (ν q).1 := fun g q => by
    rw [Matrix.mul_assoc, hJν, ← hM₁s]
    congr 1
    apply Subtype.ext
    change w 0 g q = g • w 0 1 q
    rw [← hws, mul_one]
  have hν : ∀ n q, (ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n • q)).1 =
      compressFrame m n.1 * (ν q).1 := fun n q => by
    have h : w₀ (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n • q) =
        ⟨w 0 n.1 q, hw0 n.1 q⟩ := by
      apply Subtype.ext
      change (e (BalancedProduct.mk _ _ (_ • q))).1 = (e (BalancedProduct.mk _ _ q)).1
      congr 2
      rw [BalancedProduct.mk_eq_mk_iff]
      refine ⟨normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n, ?_, rfl⟩
      rw [normalizerInfQuotientMk_smul_mkCyl, mul_inv_cancel]
    change (J)ᵀ * M₁ (w₀ _) = _
    rw [h, hM₁w, mul_frame_eq hN (Subgroup.mem_inf.1 n.2).1, Matrix.mul_assoc, ← Matrix.mul_assoc,
      transpose_frame_mul_frame hN, Matrix.one_mul]
  obtain ⟨φ, hφ⟩ := exists_sphereMap hQ ν hν hk hN
  -- the frames of the points of the collar
  have hroot : ∀ t q, (ν q).1 * defectRoot (sphereConeMap φ (polar (cylinderRadius t) (pQ q))) =
      defectRoot ((cylinderRadius t : ℝ) • lastVector m) * (ν q).1 := fun t q => by
    have h1 : defectRoot (sphereConeMap φ (polar (cylinderRadius t) (pQ q))) =
        defectRoot ((cylinderRadius t : ℝ) • (poleMap ν q).1) := by
      rw [sphereConeMap_polar]
      refine defectRoot_congr ((hφ q).imp (fun h => by rw [h]) fun h => ?_)
      rw [h, coe_neg_sphere, smul_neg]
    rw [h1, ← defectRoot_smul_mul, coe_poleMap, smul_comm, smul_inv_smul]
  let M₂ : C(↥(s.proj ⁻¹' range c.onI), Matrix (Fin N) (Fin (m + 1)) ℝ) :=
    (collarFrame ν hN hν).comp ⟨e.symm, e.symm.continuous⟩
  have hM₂ : ∀ t g q (h : w t g q ∈ s.proj ⁻¹' range c.onI), M₂ ⟨w t g q, h⟩ =
      g.1 * J * (ν q).1 * defectRoot (sphereConeMap φ (s.proj (w t g q))) := fun t g q h => by
    change collarFrame ν hN hν (e.symm (e _)) = _
    rw [e.symm_apply_apply, collarFrame_mk, hwp, Matrix.mul_assoc _ (ν q).1, hroot,
      ← Matrix.mul_assoc]
  -- the glued frames
  let μ : W → Matrix (Fin N) (Fin (m + 1)) ℝ := fun y =>
    if h : s.proj y ∈ c.regular then M₁ ⟨y, h⟩ * defectRoot (sphereConeMap φ (s.proj y))
    else M₂ ⟨y, c.mem_range_of_notMem_regular h⟩
  have hμ₁ : ∀ y (h : s.proj y ∈ c.regular),
      μ y = M₁ ⟨y, h⟩ * defectRoot (sphereConeMap φ (s.proj y)) := fun y h => dite_eq_left h
  have hμw : ∀ t g q, μ (w t g q) =
      g.1 * J * (ν q).1 * defectRoot (sphereConeMap φ (s.proj (w t g q))) := fun t g q => by
    by_cases h : s.proj (w t g q) ∈ c.regular
    · have ht : t = 0 := by
        have h1 := h
        rw [hwp] at h1
        have h2 := (diskCollar_mem_regular_iff (pQ q) (unitInterval.symm t)).1 h1
        rw [← unitInterval.symm_symm t, h2, unitInterval.symm_one]
      subst ht
      rw [hμ₁ _ h, hM₁w]
    · rw [← hM₂ t g q (c.mem_range_of_notMem_regular h)]
      exact dite_eq_right h
  have hμ₂ : ∀ y (h : s.proj y ∈ range c.onI), μ y = M₂ ⟨y, h⟩ := fun y h => by
    obtain ⟨t, g, q, hy⟩ := hw ⟨y, h⟩
    change y = w t g q at hy
    subst hy
    rw [hμw, hM₂]
  have hμc : Continuous μ := by
    rw [← continuousOn_univ, ← preimage_univ (f := s.proj), ← c.regular_union_range,
      preimage_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (c.isClosed_regular.preimage s.continuous_proj)
      (c.isClosed_range_onI.preimage s.continuous_proj)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (M₁.continuous.matrix_mul (continuous_defectRoot.comp ((sphereConeMap φ).continuous.comp
        (s.continuous_proj.comp continuous_subtype_val)))).congr fun y => (hμ₁ y.1 y.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact M₂.continuous.congr fun y => (hμ₂ y.1 y.2).symm
  have hcases : ∀ y : W, (∃ h : s.proj y ∈ c.regular, True) ∨ ∃ t g q, y = w t g q := fun y => by
    by_cases h : s.proj y ∈ c.regular
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr (hw ⟨y, c.mem_range_of_notMem_regular h⟩)
  have hμs : ∀ (g : orthogonalGroup (Fin N) ℝ) y, μ (g • y) = g.1 * μ y := fun g y => by
    rcases hcases y with ⟨h, -⟩ | ⟨t, g', q, rfl⟩
    · have h' : s.proj (g • y) ∈ c.regular := by rwa [s.proj_smul]
      rw [hμ₁ _ h, hμ₁ _ h', s.proj_smul, ← Matrix.mul_assoc]
      exact congrArg (· * _) (hM₁s g ⟨y, h⟩)
    · rw [← hws, hμw, hμw, hws, s.proj_smul]
      change g.1 * g'.1 * J * _ * _ = _
      simp only [Matrix.mul_assoc]
  have hdef : ∀ (M : Matrix (Fin N) (Fin (m + 1)) ℝ) (x : 𝔻 k), Mᵀ * M = 1 →
      (M * defectRoot (sphereConeMap φ x))ᵀ * (M * defectRoot (sphereConeMap φ x)) =
        1 - outer (sphereConeMap φ x) := fun M x hM => by
    rw [transpose_mul, transpose_defectRoot, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM,
      Matrix.one_mul, defectRoot_mul_self (norm_sphereConeMap_le φ x)]
  have hμt : ∀ y, (μ y)ᵀ * μ y = 1 - outer (sphereConeMap φ (s.proj y)) := fun y => by
    rcases hcases y with ⟨h, -⟩ | ⟨t, g, q, rfl⟩
    · rw [hμ₁ _ h]
      exact hdef _ _ (hM₁t _)
    · rw [hμw]
      refine hdef _ _ ?_
      rw [← hM₁w, hM₁t]
  refine ⟨φ, SpaceOver.equivalent_of_map s (coneSpaceOver hN φ)
    ⟨⟨fun y => DefectSpace.mk (s.proj y) (μ y) (hμt y),
      DefectSpace.continuous_mk s.continuous_proj hμc hμt⟩, fun g y => ?_⟩ fun y => rfl⟩
  exact DefectSpace.ext (s.proj_smul g y) (hμs g y)

end Main

end TopComb
