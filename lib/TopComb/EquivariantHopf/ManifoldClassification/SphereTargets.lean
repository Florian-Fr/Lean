module

public import TopComb.EquivariantHopf.ManifoldClassification.DegreeClass
public import TopComb.EquivariantHopf.ManifoldClassification.OtherTypes
public import TopComb.EquivariantHopf.ExtensionClasses.RelativeDimension
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import TopComb.GCW.HopfTheoremLie.CongruenceAssumptions
public import TopComb.Index.OrbitDegree.FixedDimension

/-!
# Unit spheres of representations as targets

Let `V` be an orthogonal representation of a finite group `G` with unit sphere `S`. The fixed set
`S^H` is the unit sphere of `V^H`, so that it is a sphere of dimension `dim V^H - 1`. This file
contains the consequences for the extension and classification of `G`-maps `M → S`.

* `TopComb.OrbitDegree.fixedPointsSphereEquiv`: the homeomorphism of `S^H` with the unit sphere of
  `V^H`; `TopComb.OrbitDegree.cyclicTarget_fixedPoints_sphere`: the assumptions on the target.
* `TopComb.OrbitDegree.FixedRow.mapDeg`: the degree of a map `M^H → S^H`;
  `TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff`: two such maps have the same degree if and only if
  they induce the same class in the top cohomology group of `M^H`.
* `TopComb.OrbitDegree.hopfIndex`, `TopComb.OrbitDegree.relativeExtensionAssumptions_sphere`: the
  assumptions of the relative equivariant Hopf theorem for a locally linear action on `M` whose
  fixed sets have at most the dimensions of the fixed sets of `S`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb

/-- Two descriptions of the fixed set of a subgroup. -/
def fixedPointsEquivFixedSubMulAction {G : Type*} (X : Type*) [Group G] [MulAction G X]
    [TopologicalSpace X] (H : Subgroup G) : fixedPoints H X ≃ₜ fixedSubMulAction H X where
  toFun x := ⟨x, fun h hh => x.2 ⟨h, hh⟩⟩
  invFun x := ⟨x, fun h => x.2 h h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The unit sphere of a vector space of dimension `n + 2` is an `(n + 1)`-sphere. -/
theorem hasIndex_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) :
    HomotopySphere.HasIndex (sphere (0 : E) 1) n :=
  let e := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr
  ⟨(e.toHomeomorph.sets (s := sphere (0 : E) 1) (t := sphere 0 1) (by
    ext x
    simp)).toHomotopyEquiv⟩

namespace OrbitDegree

variable {G : Type} [Group G] {M V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

include hρ

/-- The fixed set of `H` in the unit sphere of `V` is the unit sphere of `V^H`. -/
def fixedPointsSphereEquiv (H : Subgroup G) :
    fixedPoints H (sphere (0 : V) 1) ≃ₜ sphere (0 : fixedVec ρ H) 1 :=
  (fixedPointsEquivFixedSubMulAction _ H).trans (fixedSphereEquiv hρ H)

variable {H : Subgroup G}

theorem nonempty_fixedPoints_sphere (h : 0 < finrank ℝ (fixedVec ρ H)) :
    Nonempty (fixedPoints H (sphere (0 : V) 1)) := by
  have : Nontrivial (fixedVec ρ H) := nontrivial_of_finrank_pos h
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (x := (0 : fixedVec ρ H)).2 zero_le_one).to_subtype
  exact ⟨(fixedPointsSphereEquiv hρ H).symm x⟩

theorem subsingleton_homotopyGroup_fixedPoints_sphere {k : ℕ}
    (h : k + 2 ≤ finrank ℝ (fixedVec ρ H)) (y : fixedPoints H (sphere (0 : V) 1)) :
    Subsingleton (HomotopyGroup (Fin k) (fixedPoints H (sphere (0 : V) 1)) y) := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ H) = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  exact subsingleton_homotopyGroup_of_homeomorph (fixedPointsSphereEquiv hρ H)
    (fun x => subsingleton_homotopyGroup_sphere_of_lt hn (by simp; omega) x) y

theorem nonempty_homotopyGroup_fixedPoints_sphere [FiniteDimensional ℝ V] {n : ℕ}
    (h : finrank ℝ (fixedVec ρ H) = n + 2) (y : fixedPoints H (sphere (0 : V) 1)) :
    Nonempty (HomotopyGroup (Fin (n + 1)) (fixedPoints H (sphere (0 : V) 1)) y ≃*
      Multiplicative ℤ) :=
  nonempty_homotopyGroup_mulEquiv_of_homeomorph (fixedPointsSphereEquiv hρ H)
    (fun x => (hasIndex_unitSphere h).nonempty_homotopyGroup_mulEquiv x) y

variable [FiniteDimensional ℝ V]

/-- The fixed set of `H` in the unit sphere of `V`, for `dim V^H = n + 2`, is `n`-connected, and its
homotopy group in degree `n + 1` is infinite cyclic. -/
theorem cyclicTarget_fixedPoints_sphere {n : ℕ} (h : finrank ℝ (fixedVec ρ H) = n + 2) :
    CyclicTarget (fixedPoints H (sphere (0 : V) 1)) n :=
  have := nonempty_fixedPoints_sphere hρ (h.ge.trans' (Nat.succ_pos _))
  .of_homotopy (fun _ hk y => subsingleton_homotopyGroup_fixedPoints_sphere hρ (by omega) y)
    (nonempty_homotopyGroup_fixedPoints_sphere hρ h)

variable [TopologicalSpace M] [T2Space M] [MulAction G M]

namespace FixedRow

variable (r : FixedRow ρ M H)

omit [FiniteDimensional ℝ V] in
/-- The degree of a map from the `H`-fixed points of `M` to those of the unit sphere. -/
def mapDeg (f : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) : ℤ :=
  r.o.degree r.oS r.finrank_eq ((fixedPointsSphereEquiv hρ H : C(_, _)).comp
    (f.comp ((fixedPointsEquivFixedSubMulAction M H).symm : C(_, _))))

omit [FiniteDimensional ℝ V] in
/-- The degree of the restriction of an equivariant map to the `H`-fixed points. -/
theorem deg_eq_mapDeg (φ : GMap G M (sphere (0 : V) 1)) (hφ : IsEquiv ρ φ.1) :
    r.deg φ.1 hφ = r.mapDeg hρ (φ.fixed H) := rfl

variable [CompactSpace M] [ContinuousConstSMul G M]

/-- **Degrees and classes.** Two maps `M^H → S^H` have the same degree if and only if they induce
the same class in the top cohomology group of `M^H`. -/
theorem mapDeg_eq_iff
    (o : CohomologyOrientation (fixedPoints H (sphere (0 : V) 1)) (r.m + 1))
    (f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) :
    r.mapDeg hρ f = r.mapDeg hρ g ↔
      integralPullback f (r.m + 1) o.generator = integralPullback g (r.m + 1) o.generator := by
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, r.fact.out]
      exact_mod_cast Nat.lt_of_lt_of_le one_lt_two (Nat.le_add_left _ _)) 0 zero_le_one)
  let e := fixedPointsSphereEquiv hρ H
  let c := fixedPointsEquivFixedSubMulAction M H
  let L := pullbackEquiv e (r.m + 1)
  let z : CohomologyOrientation (sphere (0 : fixedVec ρ H) 1) (r.m + 1) := L.trans o
  have hz : integralPullback (e : C(_, _)) (r.m + 1) z.generator = o.generator :=
    L.apply_symm_apply _
  have key (h : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1))) :
      integralPullback ((e : C(_, _)).comp
          (h.comp (c.symm : C(fixedSubMulAction H M, fixedPoints H M)))) (r.m + 1) z.generator =
        integralPullback (c.symm : C(fixedSubMulAction H M, fixedPoints H M)) (r.m + 1)
          (integralPullback h (r.m + 1) o.generator) := by
    rw [integralPullback_comp, hz, integralPullback_comp]
  refine (degree_eq_iff_integralPullback_eq r.o r.finrank_eq r.oS (by simp) z _ _).trans ?_
  rw [key, key]
  exact (Function.LeftInverse.injective
    (integralPullback_symm_comp c (r.m + 1))).eq_iff

end FixedRow

section Assumptions

variable (M ρ) in
/-- The number `n(H) - 1` for the equivariant Hopf theorem for maps from `M` to the unit sphere of
`V`: here `n(H)` is the dimension of `S^H` if `M^H` has the same dimension, and one less
otherwise. -/
def hopfIndex (H : Subgroup G) : ℕ :=
  haveI := Classical.dec
  if coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) then
    finrank ℝ (fixedVec ρ H) - 2 else finrank ℝ (fixedVec ρ H) - 3

omit hρ [FiniteDimensional ℝ V] [T2Space M] [MulAction G (sphere (0 : V) 1)] in
theorem hopfIndex_of_eq {n : ℕ} (h : finrank ℝ (fixedVec ρ H) = n + 2)
    (hd : coveringDim (fixedPoints H M) = (n + 1 : ℕ)) : hopfIndex M ρ H = n := by
  rw [hopfIndex, ite_eq_left (by rw [hd, h]; rfl), h]
  rfl

variable [Finite G] [TopologicalSpace G] [ContinuousSMul G M]
  [ContinuousSMul G (sphere (0 : V) 1)]

/-- **The assumptions of the relative equivariant Hopf theorem** for the maps from a `G`-complex `M`
to the unit sphere of `V`, relative to a subcomplex `E`, if for the isotropy groups `H` of the
points outside `E` the dimension of `M^H` is at most the dimension of `S^H`, and the latter is
positive. -/
theorem relativeExtensionAssumptions_sphere {K : RelGCWComplex.{0, 0} G (univ : Set M) ∅}
    {E : Set M} (hE : K.IsSubcomplex E ∅)
    (h2 : ∀ H ∈ isotropyTypesOff G E, 2 ≤ finrank ℝ (fixedVec ρ H))
    (hd : ∀ H ∈ isotropyTypesOff G E,
      coveringDim (fixedPoints H M) ≤ (finrank ℝ (fixedVec ρ H) - 1 : ℕ)) :
    RelativeExtensionAssumptions hE.rel (sphere (0 : V) 1) (hopfIndex M ρ) := by
  have hm {H : Subgroup G} (hH : H ∈ isotropyTypesOff G E) :
      hopfIndex M ρ H + 2 ≤ finrank ℝ (fixedVec ρ H) := by
    have := h2 H hH
    unfold hopfIndex
    split_ifs <;> omega
  refine ⟨fun H hH => nonempty_fixedPoints_sphere hρ (by have := h2 H hH; omega), fun H hH _ => ?_,
    fun H hH _ k hk y => subsingleton_homotopyGroup_fixedPoints_sphere hρ (by
      have := hm hH; omega) y, fun H hH hi => (hi.not_finite inferInstance).elim,
    fun H hH y => ?_⟩
  · have h₁ : coveringDim (fixedPoints H M) ≤ (hopfIndex M ρ H + 1 : ℕ) := by
      have h₂ := h2 H hH
      unfold hopfIndex
      split_ifs with h
      · rw [h]
        exact_mod_cast (by omega : finrank ℝ (fixedVec ρ H) - 1 ≤ _)
      · have h₃ := lt_of_le_of_ne (hd H hH) h
        obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ H) - 1 = n + 1 := ⟨_, (Nat.sub_add_cancel
          (by omega)).symm⟩
        rw [hn, Nat.cast_add_one, ENat.WithBot.lt_add_one_iff] at h₃
        refine h₃.trans ?_
        exact_mod_cast (by omega : n ≤ _)
    refine (K.fixedPoints_subset_of_hasCoveringDimLE (coveringDim_le_iff.1 h₁)).trans ?_
    rw [empty_union]
    exact fun x hx => .inr (.inr hx)
  · by_cases h : finrank ℝ (fixedVec ρ H) = hopfIndex M ρ H + 2
    · exact nonempty_homotopyGroup_fixedPoints_sphere hρ h y
    · obtain ⟨y', hy'⟩ := hH.2.1
      exact (not_subsingleton_iff_nontrivial.mpr hy'
        (subsingleton_homotopyGroup_fixedPoints_sphere hρ (k := hopfIndex M ρ H + 1)
          (by have := hm hH.1; omega) y')).elim

end Assumptions

end OrbitDegree

end TopComb
