module

public import TopComb.FramedManifolds.FibreComparison
public import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere

@[expose] public section

/-!
# Connected covers of odd spheres

Let `n` be even and let `k` be a field of characteristic zero in which the Eilenberg–Mac Lane spaces
`K(ℤ, n + 1)` have the cohomology of `Sⁿ⁺¹`. The `(n + 3)`-connected cover of `Sⁿ⁺³` then has no
cohomology with coefficients in `k` in positive degrees
(`TopComb.FramedManifolds.subsingleton_absH_cover`).

The loop space of the cover is the homotopy fibre of the map `Ω Sⁿ⁺³ → Ω K(ℤ, n + 3)`, and
`Ω² K(ℤ, n + 3)` is a space `K(ℤ, n + 1)`, so that
`TopComb.FramedManifolds.subsingleton_absH_endFiber` applies.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti AlgebraicTopology Module Metric unitInterval
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

section Cover

variable {N : ℕ} (s₀ : Sph N)

/-- The loops at distance less than `1` from the loop `γ₀`. -/
def nearLoops (γ₀ : Ω (Sph N) s₀) : Set (Ω (Sph N) s₀) :=
  {γ | dist γ.toContinuousMap γ₀.toContinuousMap < 1}

theorem isOpen_nearLoops (γ₀ : Ω (Sph N) s₀) : IsOpen (nearLoops s₀ γ₀) :=
  isOpen_lt (continuous_induced_dom.dist continuous_const) continuous_const

theorem iUnion_nearLoops : ⋃ γ₀, nearLoops s₀ γ₀ = univ :=
  eq_univ_of_forall fun γ => mem_iUnion.2 ⟨γ, by simp [nearLoops]⟩

/-- The segment from `γ(t)` to `γ₀(t)`. -/
def segmentPoint (γ₀ : Ω (Sph N) s₀) (z : (I × nearLoops s₀ γ₀) × I) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (γ₀ z.2 : EuclideanSpace ℝ (Fin (N + 1))) +
    (1 - (z.1.1 : ℝ)) • ((z.1.2.1 z.2 : EuclideanSpace ℝ (Fin (N + 1))) - γ₀ z.2)

theorem segmentPoint_ne_zero (γ₀ : Ω (Sph N) s₀) (z : (I × nearLoops s₀ γ₀) × I) :
    segmentPoint s₀ γ₀ z ≠ 0 := by
  obtain ⟨⟨s, γ, hγ⟩, t⟩ := z
  intro h
  have h₁ : ‖(γ t : EuclideanSpace ℝ (Fin (N + 1))) - γ₀ t‖ < 1 := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := γ.toContinuousMap) (g := γ₀.toContinuousMap)
      t).trans_lt hγ
  have h₂ : ‖(γ₀ t : EuclideanSpace ℝ (Fin (N + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 (γ₀ t).2
  have h₃ : (γ₀ t : EuclideanSpace ℝ (Fin (N + 1))) =
      -((1 - (s : ℝ)) • ((γ t : EuclideanSpace ℝ (Fin (N + 1))) - γ₀ t)) :=
    eq_neg_of_add_eq_zero_left h
  rw [h₃, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2])] at h₂
  nlinarith [s.2.1, s.2.2, norm_nonneg ((γ t : EuclideanSpace ℝ (Fin (N + 1))) - γ₀ t)]

/-- The normalized linear homotopy from `γ` to `γ₀`. -/
def nearLoop (γ₀ : Ω (Sph N) s₀) (z : I × nearLoops s₀ γ₀) : Ω (Sph N) s₀ where
  toFun t := ⟨‖segmentPoint s₀ γ₀ (z, t)‖⁻¹ • segmentPoint s₀ γ₀ (z, t),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (segmentPoint_ne_zero s₀ γ₀ _))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun t =>
      norm_ne_zero_iff.2 (segmentPoint_ne_zero s₀ γ₀ _)) ?_) _ <;>
    · unfold segmentPoint; fun_prop
  source' := by
    refine Subtype.ext ?_
    simp [segmentPoint, mem_sphere_zero_iff_norm.1 s₀.2]
  target' := by
    refine Subtype.ext ?_
    simp [segmentPoint, mem_sphere_zero_iff_norm.1 s₀.2]

theorem homotopic_nearLoops [PathConnectedSpace (Ω (Sph N) s₀)] (γ₀ : Ω (Sph N) s₀) :
    (ContinuousMap.subtypeVal (nearLoops s₀ γ₀)).Homotopic
      (ContinuousMap.const (nearLoops s₀ γ₀) (Path.refl s₀)) := by
  have h : Continuous (nearLoop s₀ γ₀) := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun t =>
      norm_ne_zero_iff.2 (segmentPoint_ne_zero s₀ γ₀ _)) ?_) _ <;>
    · unfold segmentPoint; fun_prop
  have h₁ : (ContinuousMap.subtypeVal (nearLoops s₀ γ₀)).Homotopic
      (ContinuousMap.const (nearLoops s₀ γ₀) γ₀) :=
    ⟨{  toFun := nearLoop s₀ γ₀
        continuous_toFun := h
        map_zero_left := fun γ => Path.ext (funext fun t => Subtype.ext (by
          simp [nearLoop, segmentPoint]))
        map_one_left := fun γ => Path.ext (funext fun t => Subtype.ext (by
          simp [nearLoop, segmentPoint])) }⟩
  refine h₁.trans ⟨{
    toFun := fun z => PathConnectedSpace.somePath γ₀ (Path.refl s₀) z.1
    map_zero_left := fun _ => Path.source _
    map_one_left := fun _ => Path.target _ }⟩

end Cover

section Sphere

/-- The two descriptions of the homotopy fibre. -/
def endFiberHomeo {B K : Type} [TopologicalSpace B] [TopologicalSpace K] (g : C(B, K)) (k₀ : K) :
    MappingPathFiber g k₀ ≃ₜ endFiber g k₀ where
  toFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The Eilenberg–Mac Lane spaces `K(ℤ, n)` have the cohomology of `Sⁿ` with coefficients in `k`. -/
def EilenbergMacLaneIsSphere (k : Type) [Field k] (n : ℕ) [NeZero n] : Prop :=
  ∀ (Q : TopCat.{0}) (q : Q), IsEilenbergMacLaneSpace (Multiplicative ℤ) n Q q →
    HasSphereCohomology k n Q

variable {k : Type} [Field k] {n : ℕ} (s₀ : Sph (n + 3))

/-- The space obtained from the sphere by killing the homotopy groups from dimension `n + 4` on. -/
abbrev KillSph : TopCat.{0} := killHomotopyGroups (n + 4) (TopCat.of (Sph (n + 3))) s₀

/-- The inclusion of the sphere. -/
abbrev killSphIncl : C(Sph (n + 3), KillSph s₀) :=
  (killHomotopyGroupsIncl (n + 4) (TopCat.of (Sph (n + 3))) s₀).hom

theorem isEilenbergMacLaneSpace_killSph :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) (n + 3) (KillSph s₀) (killSphIncl s₀ s₀) :=
  (isEilenbergMacLaneSpace_killHomotopyGroups (n + 3) (TopCat.of (Sph (n + 3))) s₀
    fun _ _ hk => subsingleton_homotopyGroup_sph hk s₀).of_mulEquiv
      (AddEquiv.toMultiplicativeRight
        (homotopyGroupSphereAddEquiv (n := n + 1) (EuclideanSpace.basisFun (Fin (n + 4)) ℝ) s₀))

theorem isNConnected_killSphIncl : (killSphIncl s₀).IsNConnected (n + 4) :=
  isNConnected_killHomotopyGroupsIncl (n + 4) (TopCat.of (Sph (n + 3))) s₀

/-- The `(n + 3)`-connected cover of `Sⁿ⁺³`. -/
abbrev CoverSph : TopCat.{0} := nConnectedCover (n + 3) (TopCat.of (Sph (n + 3))) s₀

theorem pathConnectedSpace_loopCover :
    PathConnectedSpace (Ω (CoverSph s₀) (fibreBase (killSphIncl s₀) s₀)) := by
  refine (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 _).2 ?_
  exact subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 3)
    (TopCat.of (Sph (n + 3))) s₀ _ (by omega)

instance pathConnectedSpace_cover :
    PathConnectedSpace (MappingPathFiber (killSphIncl s₀) (killSphIncl s₀ s₀)) :=
  pathConnectedSpace_nConnectedCover (n + 3) (TopCat.of (Sph (n + 3))) s₀

/-- The homotopy fibre of the map of the loop spaces has no cohomology in positive degrees. -/
theorem subsingleton_absH_loopFibre [CharZero k] (hn : Even n)
    (hk : EilenbergMacLaneIsSphere k (n + 1)) (m : ℕ) (hm : m ≠ 0) :
    Subsingleton (AbsH k (MappingPathFiber ((killSphIncl s₀).loopMap (rfl : killSphIncl s₀ s₀ = _))
      (Path.refl (killSphIncl s₀ s₀))) m) := by
  let g := (killSphIncl s₀).loopMap (rfl : killSphIncl s₀ s₀ = _)
  have hg : g.IsNConnected (n + 3) := (isNConnected_killSphIncl s₀).loopMap rfl
  have hg₀ : g (Path.refl s₀) = Path.refl (killSphIncl s₀ s₀) :=
    ContinuousMap.loopMap_refl _ _
  obtain ⟨p, hp⟩ := exists_isNConnected_loopSph n s₀
  have hE : IsEilenbergMacLaneSpace (Multiplicative ℤ) (n + 2)
      (Ω (KillSph s₀) (killSphIncl s₀ s₀)) (Path.refl _) :=
    (isEilenbergMacLaneSpace_killSph s₀).loopSpace
  have hE' : IsEilenbergMacLaneSpace (Multiplicative ℤ) (n + 1)
      (Ω (Ω (KillSph s₀) (killSphIncl s₀ s₀)) (g (Path.refl s₀))) (Path.refl _) :=
    (hE.of_basepoint _).loopSpace
  have hc := hE'.pathConnectedSpace
  have hK := hk (TopCat.of _) _ hE'
  have h₁ : finrank k (AbsH k (LoopSph n s₀) (n + 2)) = 1 := by
    have := finrank_absH_loopSph (k := k) n s₀ 1
    rwa [one_mul] at this
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 h₁
  obtain ⟨v, hv⟩ := (bijective_absPull_of_isNConnected (k := k) hg (n + 2).lt_succ_self).2 x
  obtain ⟨u, hu⟩ := (bijective_toAbs_point (k := k) (g (Path.refl s₀)) (Nat.succ_pos (n + 1))).2 v
  have hu' : absPull g (n + 2) (toAbs _ _ u) = x := (congrArg _ hu).trans hv
  have h := subsingleton_absH_endFiber g (Path.refl s₀) p hp u (hu'.trans_ne hx) hK
    (nearLoops s₀) (isOpen_nearLoops s₀) (iUnion_nearLoops s₀) (homotopic_nearLoops s₀)
    (fun q m h => by
      rw [hu']
      exact bijective_cohomologyCup_loopSph n s₀ hn hx h)
    (fun q hq hq' => subsingleton_absH_loopSph n s₀ fun hd =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd).not_gt hq') m hm
  rw [hg₀] at h
  exact (bijective_absPull_homeomorph (k := k)
    (endFiberHomeo g (Path.refl (killSphIncl s₀ s₀))) m).2.subsingleton

/-- **The connected cover of an odd sphere** has no cohomology in positive degrees. -/
theorem subsingleton_absH_cover [CharZero k] (hn : Even n)
    (hk : EilenbergMacLaneIsSphere k (n + 1)) (m : ℕ) (hm : m ≠ 0) :
    Subsingleton (AbsH k (CoverSph s₀) m) := by
  have := pathConnectedSpace_loopCover s₀
  refine subsingleton_absH_of_loopSpace (fibreBase (killSphIncl s₀) s₀) (fun q hq => ?_) m hm
  have := subsingleton_absH_loopFibre s₀ hn hk q hq
  exact (bijective_absPull_homeomorph (k := k) (loopFibreHomeo (killSphIncl s₀) s₀)
    q).2.subsingleton

/-- The space obtained from the sphere `Sⁿ⁺³` by killing the higher homotopy groups has the
cohomology of the sphere. -/
theorem hasSphereCohomology_killSph [CharZero k] (hn : Even n)
    (hk : EilenbergMacLaneIsSphere k (n + 1)) : HasSphereCohomology k (n + 3) (KillSph s₀) := by
  exact (hasSphereCohomology_sph (n + 3) (by omega)).of_bijective (killSphIncl s₀)
    (bijective_absPull_of_fibre (killSphIncl s₀) (killSphIncl s₀ s₀)
      (subsingleton_absH_cover s₀ hn hk))

/-- **The induction step**: from `K(ℤ, n + 1)` to `K(ℤ, n + 3)`. -/
theorem EilenbergMacLaneIsSphere.add_two [CharZero k] (hn : Even n)
    (hk : EilenbergMacLaneIsSphere k (n + 1)) : EilenbergMacLaneIsSphere k (n + 3) := by
  intro Q q hQ
  let s₀ : Sph (n + 3) := TauCeti.sphereNorthPole (n + 3)
  obtain ⟨ψ, hψ⟩ := EilenbergMacLane.exists_surjective_singularHomology_wedge ℤ (n + 1)
  obtain ⟨F, -, -, hF⟩ :=
    hQ.exists_isWeakHomotopyEquivalence_killHomotopyGroups hQ.nonempty_homotopyGroupMulEquiv.some hψ
  have hX := isEilenbergMacLaneSpace_killSph s₀
  obtain ⟨F', -, -, hF'⟩ :=
    hX.exists_isWeakHomotopyEquivalence_killHomotopyGroups hX.nonempty_homotopyGroupMulEquiv.some hψ
  have h {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
      (hf : f.IsWeakHomotopyEquivalence) (q : ℕ) : Function.Bijective (absPull (k := k) f q) :=
    (isIso_homPush_iff f q).1 (hf.isIso_singularHomologyMap (ModuleCat.of k k) q)
  exact ((hasSphereCohomology_killSph s₀ hn hk).of_bijective' F'.hom (h hF')).of_bijective
    F.hom (h hF)

end Sphere

end TopComb.FramedManifolds
