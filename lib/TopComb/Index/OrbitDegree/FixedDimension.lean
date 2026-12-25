module

public import TopComb.Index.OrbitDegree.TypeSum

/-!
# The dimensions of the fixed sets

For a locally linear action of a finite group on a compact metrizable space `M` and an orthogonal
representation `V`, the conditions on the dimensions in the comparison of degrees on fixed sets are
expressed by the covering dimensions of the fixed sets `M^K` and of the fixed sets of the unit
sphere of `V`.

* `TopComb.OrbitDegree.coveringDim_fixed_eq`: the covering dimension of a connected fixed set;
* `TopComb.OrbitDegree.dimLE_of_coveringDim_le`, `TopComb.OrbitDegree.coveringDim_eq_of_dimEq`,
  `TopComb.OrbitDegree.dimEq_of_coveringDim_eq`: the comparison.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  {K : Subgroup G} {a : M}

omit [FiniteDimensional ℝ T] in
/-- The centre of a linear chart for `K` is fixed by `K`. -/
theorem LinearTube.center_mem (τ : LinearTube M T K a) : a ∈ fixedSubMulAction K M := by
  have h := fun k : K => τ.apply_smul k 0
  simp only [map_zero, τ.apply_zero] at h
  exact fun k hk => (h ⟨k, hk⟩).symm

/-- Near the centre of a linear chart for `K` the fixed set of `K` is Euclidean, of the dimension of
the space of the fixed vectors of the chart. -/
theorem LinearTube.isLocallyEuclideanAt (τ : LinearTube M T K a) :
    IsLocallyEuclideanAt (⟨a, τ.center_mem⟩ : fixedSubMulAction K M) (finrank ℝ τ.fix) :=
  ⟨_, τ.isOpenEmbedding_fix.comp
    ((stdOrthonormalBasis ℝ τ.fix).repr.symm.toHomeomorph.isOpenEmbedding), 0, Subtype.ext (by
      change τ.e ((stdOrthonormalBasis ℝ τ.fix).repr.symm 0 : τ.fix) = a
      rw [map_zero]
      exact τ.apply_zero)⟩

omit [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] in
/-- A compact Hausdorff space with a locally linear action is metrizable. -/
theorem IsLocallyLinear.metrizableSpace [T2Space M] [CompactSpace M] (hM : IsLocallyLinear G M) :
    MetrizableSpace M :=
  (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt fun x : M => by
    obtain ⟨S, i₁, i₂, i₃, χ, -⟩ := hM x
    exact ⟨finrank ℝ S, _, χ.isOpenEmbedding.comp
      (stdOrthonormalBasis ℝ S).repr.symm.toHomeomorph.isOpenEmbedding, 0, by
        change χ.e ((stdOrthonormalBasis ℝ S).repr.symm 0) = x
        rw [map_zero, χ.apply_zero]⟩).1

/-- **The dimension of a connected fixed set.** -/
theorem coveringDim_fixed_eq [MetrizableSpace M] (hM : IsLocallyLinear G M)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) (τ : LinearTube M T K a) :
    coveringDim (fixedSubMulAction K M) = finrank ℝ τ.fix := by
  have : PreconnectedSpace (fixedSubMulAction K M) := isPreconnected_iff_preconnectedSpace.mp hK
  have hl (x : fixedSubMulAction K M) : ∃ (S : Type) (_ : NormedAddCommGroup S)
      (_ : InnerProductSpace ℝ S) (_ : FiniteDimensional ℝ S), Nonempty (LinearTube M S K x) := by
    obtain ⟨S, i₁, i₂, i₃, χ, -⟩ := hM x
    exact ⟨S, i₁, i₂, i₃, ⟨χ.restrict fun k hk => x.2 k hk⟩⟩
  -- the points at which the dimension is that at `a` form an open and closed set
  let Q : Set (fixedSubMulAction K M) := {x | IsLocallyEuclideanAt x (finrank ℝ τ.fix)}
  have hQ (x : fixedSubMulAction K M) : ∀ᶠ y in 𝓝 x, (y ∈ Q ↔ x ∈ Q) := by
    obtain ⟨S, i₁, i₂, i₃, ⟨χ⟩⟩ := hl x
    have hx : x ∈ range fun u : χ.fix => (⟨χ.e u, fun k hk => by
        rw [← χ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]⟩ : fixedSubMulAction K M) :=
      ⟨0, Subtype.ext χ.apply_zero⟩
    have key {y : fixedSubMulAction K M} (hy : y ∈ range fun u : χ.fix =>
        (⟨χ.e u, fun k hk => by
          rw [← χ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]⟩ : fixedSubMulAction K M)) :
        y ∈ Q ↔ finrank ℝ χ.fix = finrank ℝ τ.fix := by
      obtain ⟨u, hu⟩ := hy
      constructor
      · rintro ⟨φ, hφ, v, hv⟩
        rw [finrank_eq_of_isOpenEmbedding_of_eq χ.isOpenEmbedding_fix hφ (hu.trans hv.symm),
          finrank_euclideanSpace_fin]
      · intro h
        change IsLocallyEuclideanAt y _
        rw [← h]
        exact ⟨_, χ.isOpenEmbedding_fix.comp
          (stdOrthonormalBasis ℝ χ.fix).repr.symm.toHomeomorph.isOpenEmbedding,
          (stdOrthonormalBasis ℝ χ.fix).repr u, by simpa using hu⟩
    filter_upwards [χ.isOpenEmbedding_fix.isOpen_range.mem_nhds hx] with y hy
    rw [key hy, key hx]
  have hc : IsClopen Q := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
      filter_upwards [hQ x] with y hy h
      exact hx (hy.mp h)
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [hQ x] with y hy
      exact hy.mpr hx
  have hu : Q = univ := hc.eq_univ ⟨_, τ.isLocallyEuclideanAt⟩
  have : Nonempty (fixedSubMulAction K M) := ⟨⟨a, τ.center_mem⟩⟩
  have : MetrizableSpace (fixedSubMulAction K M) :=
    (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction K M))).metrizableSpace
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt fun x => hu.ge (mem_univ x)

/-- The dimension of the unit sphere of a space of positive dimension. -/
theorem coveringDim_unitSphere {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n : ℕ} (h : finrank ℝ W = n + 1) :
    coveringDim (sphere (0 : W) 1) = n := by
  have : Fact (finrank ℝ W = n + 1) := ⟨h⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : W) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  exact (coveringDim_eq_of_chartedSpace (X := sphere (0 : W) 1)
    (E := EuclideanSpace ℝ (Fin n))).trans (by rw [finrank_euclideanSpace_fin])

section Sphere

variable [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (y : sphere (0 : V) 1), ((g • y : sphere (0 : V) 1) : V) = ρ g y)

include hρ

/-- The fixed set of `K` in the unit sphere of `V` is the unit sphere of `V^K`. -/
def fixedSphereEquiv (K : Subgroup G) :
    fixedSubMulAction K (sphere (0 : V) 1) ≃ₜ sphere (0 : fixedVec ρ K) 1 where
  toFun y := ⟨⟨(y : sphere (0 : V) 1), fun g hg => (hρ g y).symm.trans
    (congrArg Subtype.val (y.2 g hg))⟩,
      mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp (y : sphere (0 : V) 1).2)⟩
  invFun y := ⟨⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
    fun g hg => Subtype.ext ((hρ g _).trans (y.1.2 g hg))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The dimension of the fixed set of `K` in the unit sphere of `V`, for `V^K ≠ 0`. -/
theorem coveringDim_fixedSphere {n : ℕ} (h : finrank ℝ (fixedVec ρ K) = n + 1) :
    coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) = n :=
  (fixedSphereEquiv hρ K).coveringDim_congr.trans (coveringDim_unitSphere h)

/-- The dimension of the fixed set of `K` in the unit sphere of `V` is at least `n` if and only if
the dimension of `V^K` is at least `n + 1`. -/
theorem le_coveringDim_fixedSphere_iff {n : ℕ} :
    (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) ↔
      n + 1 ≤ finrank ℝ (fixedVec ρ K) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ (fixedVec ρ K)) with h | h
  · have : Subsingleton (fixedVec ρ K) := finrank_zero_iff.mp h
    have : IsEmpty (sphere (0 : fixedVec ρ K) 1) := ⟨fun x => by
      have := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at this
      exact zero_ne_one this⟩
    rw [(fixedSphereEquiv hρ K).coveringDim_congr, coveringDim_of_isEmpty, h]
    exact iff_of_false (by simp) (by omega)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
    rw [zero_add] at hm
    rw [coveringDim_fixedSphere hρ hm, hm, Nat.cast_le, Nat.add_le_add_iff_right]

variable [MetrizableSpace M]

/-- The inequality of the covering dimensions gives the inequality of the dimensions in the
tubes. -/
theorem dimLE_of_coveringDim_le {x : M}
    (h : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) : DimLE ρ x :=
  fun _ _ _ _ τ => (le_coveringDim_fixedSphere_iff hρ).mp
    (by
    have : MetrizableSpace (fixedSubMulAction (stabilizer G x) M) :=
      (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction (stabilizer G x) M))).metrizableSpace
    exact τ.isLocallyEuclideanAt.le_coveringDim.trans h)

/-- If the dimensions in the tubes are equal, the covering dimensions are, provided that they
satisfy the inequality. -/
theorem coveringDim_eq_of_dimEq {x : M}
    (h : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) (he : DimEq ρ x) :
    coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) := by
  obtain ⟨T, _, _, _, τ, hτ⟩ := he
  refine h.antisymm ?_
  have : MetrizableSpace (fixedSubMulAction (stabilizer G x) M) :=
    (IsEmbedding.subtypeVal (p := (· ∈ fixedSubMulAction (stabilizer G x) M))).metrizableSpace
  rw [coveringDim_fixedSphere hρ hτ.symm]
  exact τ.isLocallyEuclideanAt.le_coveringDim

/-- If the fixed set of `K` is connected and has the dimension of the fixed set in the unit sphere,
the dimensions in the linear charts for `K` are equal. -/
theorem finrank_fix_eq_of_coveringDim_eq (hM : IsLocallyLinear G M)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) (τ : LinearTube M T K a)
    (h : coveringDim (fixedSubMulAction K M) =
      coveringDim (fixedSubMulAction K (sphere (0 : V) 1))) :
    finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
  rw [coveringDim_fixed_eq hM hK τ] at h
  have h₁ := (le_coveringDim_fixedSphere_iff (ρ := ρ) hρ).mp h.le
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) h₁)
  rw [zero_add] at hm
  rw [coveringDim_fixedSphere hρ hm, Nat.cast_inj] at h
  rw [hm, h]

end Sphere

end TopComb.OrbitDegree
