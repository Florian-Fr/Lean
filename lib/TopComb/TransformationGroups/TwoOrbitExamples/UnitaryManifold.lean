module

public import TopComb.TransformationGroups.TwoOrbitExamples.LocalComparison
public import TopComb.TransformationGroups.UnitaryOverDiskChernLinear
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres

/-!
# The `U(n)`-spaces over `D³` are manifolds with locally smooth action

Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 251, `n = m + 2`: every `U(n)`-space `W` over `D³` with orbit type `U(n)/U(n - 1)` over
`S²` and `U(n)/U(n - 2)` inside is a `(4n - 1)`-manifold with locally smooth action. Near each
point of `D³`, `W` is equivalent to the sphere `S^{4n-1}` with the linear action
(`TopComb.exists_equivalent_restrict_collar`).

* `TopComb.isLocallySmooth_of_unitSphere`: a `G`-space equivalent to the unit sphere of an
  orthogonal representation is locally smooth.
* `TopComb.isPreconnected_fixedPointsNormalizer_unitary`: `(U(n)/U(n - 1))^{U(n - 2)}` is connected.
* `TopComb.unitaryOverDisk_isLocallySmooth`, `TopComb.unitaryOverDisk_isLocallyEuclidean`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Function MulAction Matrix Module unitInterval

namespace TopComb

/-! ### Unit spheres of representations -/

/-- **A `G`-space equivalent to the unit sphere of an orthogonal representation is locally smooth**
(Bredon, *Introduction to Compact Transformation Groups*, p. 171). -/
theorem isLocallySmooth_of_unitSphere {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (hc : Continuous fun p : G × V ↦ ρ p.1 p.2)
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
    (e : Y ≃ₜ sphere (0 : V) 1) (he : ∀ (g : G) y, (e (g • y) : V) = ρ g (e y)) :
    IsLocallySmooth G Y := by
  have := hG.isTopologicalGroup
  let _ := unitSphereAction ρ hρ
  have hc' : ContinuousSMul G (sphere (0 : V) 1) := by
    refine ⟨Continuous.subtype_mk ?_ _⟩
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact (isLocallySmooth_congr e fun g y => Subtype.ext (he g y)).2
    (isLocallySmooth_unitSphere hG ρ hρ hc)

/-- The unit sphere of a real inner product space of dimension `d + 1` is locally Euclidean of
dimension `d`. -/
theorem isLocallyEuclidean_unitSphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} (hd : finrank ℝ V = d + 1) : Cech.IsLocallyEuclidean d (sphere (0 : V) 1) := by
  have : Fact (finrank ℝ V = d + 1) := ⟨hd⟩
  exact Cech.isLocallyEuclidean_of_chartedSpace

/-! ### The linear action of `U(n)` -/

variable {m : ℕ}

/-- **`(U(n)/U(n - 1))^{U(n - 2)}` is connected**: it is the orbit `S³` of `SU(2)` (Bredon,
*Introduction to Compact Transformation Groups*, p. 252). -/
theorem isPreconnected_fixedPointsNormalizer_unitary :
    IsPreconnected (fixedPointsNormalizer (unitaryStabTwo m) (unitaryStabOne m) :
      Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m)) := by
  let y₀ : unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m :=
    ((1 : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) : _ ⧸ unitaryStabOne m)
  have hst : stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) y₀ = unitaryStabOne m :=
    MulAction.stabilizer_quotient _
  have h : (fixedPointsNormalizer (unitaryStabTwo m) (unitaryStabOne m) :
      Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ ⧸ unitaryStabOne m)) =
      range fun p : SphereThree => blockU (m := m) p • y₀ := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, -⟩ := existsUnique_blockU_smul (y := y₀) (y' := y)
        (by rw [orbitTypeOf, hst]) (MulAction.exists_smul_eq _ y₀ y)
        (by rw [hst]; exact unitaryStabTwo_le_one) fun h hh => hy h hh
      exact ⟨p, hp⟩
    · rintro ⟨p, rfl⟩ h hh
      change h • blockU p • y₀ = blockU p • y₀
      rw [smul_smul, commute_blockU hh, mul_smul,
        show h • y₀ = y₀ from mem_stabilizer_iff.1 (hst.symm ▸ unitaryStabTwo_le_one hh)]
  rw [h]
  have h1 : Continuous fun g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ => g • y₀ :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_range (h1.comp continuous_blockU)

/-- `U(n)` acting on `ℂ^{n × 2} = ℂⁿ × ℂⁿ` by `g (u, v) = (g u, g v)`, a real representation. -/
def unitaryPairRep (m : ℕ) : Representation ℝ (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
    (EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) where
  toFun g :=
    { toFun := fun x => WithLp.toLp 2 fun p => (g.1 * Matrix.of fun i j => x (i, j)) p.1 p.2
      map_add' := fun x y => by
        ext p
        simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext p
        simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
  map_one' := by
    ext x p
    simp
  map_mul' g h := by
    ext x p
    exact congrFun (congrFun (Matrix.mul_assoc g.1 h.1 (Matrix.of fun i j => x (i, j))) p.1) p.2

theorem unitaryPairRep_apply (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
    (x : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) (p : (Fin 2 ⊕ Fin m) × Fin 2) :
    unitaryPairRep m g x p = (g.1 * Matrix.of fun i j => x (i, j)) p.1 p.2 :=
  rfl

theorem norm_unitaryPairRep (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ)
    (x : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) : ‖unitaryPairRep m g x‖ = ‖x‖ := by
  have key (A : Matrix (Fin 2 ⊕ Fin m) (Fin 2) ℂ) :
      (Aᴴ * A).trace = ((∑ p : (Fin 2 ⊕ Fin m) × Fin 2, ‖A p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Fintype.sum_prod_type_right]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  have h := key (g.1 * Matrix.of fun i j => x (i, j))
  rw [UnitarySphere.conjTranspose_mul_smul, key] at h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Complex.ofReal_injective h).symm

theorem continuous_unitaryPairRep :
    Continuous fun p : unitaryGroup (Fin 2 ⊕ Fin m) ℂ ×
      EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2) => unitaryPairRep m p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  refine ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_matrix fun i j => ?_)).matrix_elem p.1 p.2
  exact (EuclideanSpace.proj (𝕜 := ℂ) (i, j)).continuous.comp continuous_snd

/-- **The linear action of `U(n)` on `S^{4n-1}` is locally smooth** (Bredon, *Introduction to
Compact Transformation Groups*, Example V.5.2 (p. 251)). -/
theorem isLocallySmooth_unitarySphere :
    IsLocallySmooth (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (UnitarySphere m) :=
  isLocallySmooth_of_unitSphere (isFiniteDimRealLieGroup_unitaryGroup _) (unitaryPairRep m)
    norm_unitaryPairRep continuous_unitaryPairRep UnitarySphere.homeomorphSphere fun _ _ => rfl

/-- `S^{4n-1}`, `n = m + 2`, is locally Euclidean of dimension `4n - 1`. -/
theorem isLocallyEuclidean_unitarySphere :
    Cech.IsLocallyEuclidean (4 * m + 7) (UnitarySphere m) := by
  refine (isLocallyEuclidean_unitSphere (V := EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2))
    (d := 4 * m + 7) ?_).homeomorph UnitarySphere.homeomorphSphere.symm
  rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-! ### All `U(n)`-spaces over `D³` -/

variable {W : Type*} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

/-- **A `U(n)`-space over `D³` is locally equivalent to the linear sphere `S^{4n-1}`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.5.2 (p. 251)). -/
theorem exists_equivalent_restrict_unitarySphere (s : SpaceOver (diskOrbitType m) W)
    (x : DiskThree) : ∃ O : Set DiskThree, IsOpen O ∧ x ∈ O ∧
      (s.restrict O).Equivalent ((unitarySphereSpaceOver m).restrict O) := by
  have hB : (range diskThreeCollar.bottom)ᶜ =
      Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    rw [mem_compl_iff, mem_range_bottom_iff, mem_preimage, mem_ball_zero_iff]
    exact ⟨(mem_closedBall_zero_iff.1 x.2).lt_of_ne, fun h => h.ne⟩
  have hcontr : ContractibleSpace ↥(range diskThreeCollar.bottom)ᶜ := by
    rw [hB]
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    refine (Homeomorph.contractibleSpace (Y := ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, ball_subset_closedBall x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩)
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact exists_equivalent_restrict_of_collar diskThreeCollar
    (isFiniteDimRealLieGroup_unitaryGroup _) unitaryStabTwo_le_one isClosed_unitaryStabTwo
    isClosed_unitaryStabOne isPreconnected_fixedPointsNormalizer_unitary
    HereditarilyParacompact.of_metrizableSpace
    diskThreeCollar.isClosedEmbedding_bottom.isClosed_range
    HereditarilyParacompact.of_metrizableSpace (diskOrbitType_bottom m)
    (fun _ => diskOrbitType_of_notMem m) s (unitarySphereSpaceOver m) x

/-- **The action of `U(n)` on a `U(n)`-space over `D³` is locally smooth** (Bredon, *Introduction
to Compact Transformation Groups*, Example V.5.2 (p. 251)). Let `W` be a Hausdorff `U(n)`-space
over `D³`, `n ≥ 2`, with orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the
interior. Then `W` is locally smooth. -/
theorem unitaryOverDisk_isLocallySmooth (s : SpaceOver (diskOrbitType m) W) :
    IsLocallySmooth (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W :=
  .of_locally_equivalent (exists_equivalent_restrict_unitarySphere s) isLocallySmooth_unitarySphere

/-- **A `U(n)`-space over `D³` is a `(4n - 1)`-manifold** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 251)), `n = m + 2`: it is locally Euclidean of dimension
`4n - 1 = 4m + 7`. -/
theorem unitaryOverDisk_isLocallyEuclidean (s : SpaceOver (diskOrbitType m) W) :
    Cech.IsLocallyEuclidean (4 * m + 7) W :=
  .of_locally_equivalent (exists_equivalent_restrict_unitarySphere s)
    isLocallyEuclidean_unitarySphere

end TopComb
