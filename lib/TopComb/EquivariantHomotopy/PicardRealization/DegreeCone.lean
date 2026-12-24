module

public import TopComb.EquivariantHomotopy.PicardRealization.BurnsideMatrix
public import TopComb.EquivariantHomotopy.PicardRealization.SphereDegrees
public import TopComb.EquivariantHomotopy.PicardRealization.WedgeHomology

/-!
# A complex with prescribed degrees

Let `u` be a function on the conjugacy classes of subgroups of the finite group `G` with values
prime to `o(G)`, and `A = S^V` the sphere of the representation `V = AllOrbitsRep G`. The matrix of
`TopComb.HomotopyRep.exists_burnside_matrix` over the Burnside ring defines a pointed `G`-map `r` of
a countable wedge of copies of `A` to itself. For each subgroup `H` the map `r^H` is surjective on
the homology, and its kernel is infinite cyclic. Therefore the fixed point sets of the mapping cone
of `r` have the homology of spheres. The projection of the cone to the suspension of `A` has the
degree `u(H)` on the `H`-fixed points (`TopComb.PointedGSpace.exists_degree_cone`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory OnePoint Module

namespace TopComb.PointedGSpace

attribute [local instance] continuousSMul_cone realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### Degrees on the homology of the fixed point sets -/

/-- The fixed point sets `X^H` and `Y^H` have the homology of the sphere of dimension `n`, and the
map `f` sends a generator to the `k`-fold multiple of a generator. -/
structure HasFixedDegree (H : Subgroup G) {X Y : PointedGSpace.{0} G} [ContinuousSMul G X]
    [ContinuousSMul G Y] (f : X ⟶ Y) (n : ℕ) (k : ℤ) : Prop where
  source : IsFixedSphere H X n
  target : IsFixedSphere H Y n
  exists_eq : ∃ (x : red (fixTheory H) (n : ℤ) X) (y : red (fixTheory H) (n : ℤ) Y),
    IsCyclicGenerator x ∧ IsCyclicGenerator y ∧ redMap (fixTheory H) (n : ℤ) f x = k • y

variable [LocallyCompactSpace G] {H : Subgroup G} {X Y : PointedGSpace.{0} G}
  [ContinuousSMul G X] [ContinuousSMul G Y] {n : ℕ} {k : ℤ}

theorem IsFixedSphere.susp (hX : IsFixedSphere H X n)
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) :
    IsFixedSphere H (coneSusp.obj X) (n + 1) := by
  obtain ⟨x, hx⟩ := hX.exists_generator
  refine ⟨⟨(suspEquiv (fixTheory H) hcof n).symm x, hx.map (suspEquiv (fixTheory H) hcof n).symm⟩,
    fun q hq ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by ring⟩
  have h1 := hX.subsingleton p fun h ↦ hq (by rw [h]; rfl)
  exact (suspEquiv (fixTheory H) hcof p).injective.subsingleton

/-- Suspension does not change the degrees. -/
theorem HasFixedDegree.susp {f : X ⟶ Y} (hf : HasFixedDegree H f n k)
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
    (hcof' : IsGCofibration G (ConeCylinder.ends Y.pt : Set (ConeCylinder Y))) :
    HasFixedDegree H (coneSusp.map f) (n + 1) k := by
  obtain ⟨x, y, hx, hy, h⟩ := hf.exists_eq
  let e := suspEquiv (fixTheory H) hcof (n : ℤ)
  let e' := suspEquiv (fixTheory H) hcof' (n : ℤ)
  refine ⟨hf.source.susp hcof, hf.target.susp hcof', e.symm x, e'.symm y, hx.map e.symm,
    hy.map e'.symm, ?_⟩
  refine e'.injective ((suspEquiv_map (fixTheory H) hcof hcof' f n _).trans ?_)
  rw [map_zsmul]
  refine (congrArg (redMap (fixTheory H) (n : ℤ) f) (e.apply_symm_apply x)).trans (h.trans ?_)
  exact congrArg (k • ·) (e'.apply_symm_apply y).symm

/-! ### The homology of the mapping cone -/

section Cone

variable (r : X ⟶ Y) (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
  (hX : ∀ q : ℤ, q ≠ n → Subsingleton (red (fixTheory H) q X))
  (hY : ∀ q : ℤ, q ≠ n → Subsingleton (red (fixTheory H) q Y))
  (hr : Surjective (redMap (fixTheory H) (n : ℤ) r))

include hcof hY hr in
theorem redMap_coneIncl_eq_zero (q : ℤ) (y : red (fixTheory H) q Y) :
    redMap (fixTheory H) q (coneIncl r) y = 0 := by
  by_cases hq : q = n
  · subst hq
    exact (exact_map_coneIncl (fixTheory H) r hcof (n : ℤ) y).2 (hr y)
  · have := hY q hq
    rw [Subsingleton.elim y 0, map_zero]

include hY hr in
theorem injective_coneBoundary (q : ℤ) : Injective (coneBoundary (fixTheory H) r hcof q) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := (exact_map_coneBoundary (fixTheory H) r hcof q z).1 hz
  exact redMap_coneIncl_eq_zero r hcof hY hr _ y

include hX hY hr in
/-- **The mapping cone of a map which is surjective on the homology with an infinite cyclic
kernel**: its homology is that of a sphere, and the boundary sends a generator to a generator of
the kernel. -/
theorem exists_generator_cone {κ : red (fixTheory H) (n : ℤ) X}
    (hκ : redMap (fixTheory H) (n : ℤ) r κ = 0)
    (hκ' : ∀ z, redMap (fixTheory H) (n : ℤ) r z = 0 → ∃ c : ℤ, z = c • κ)
    (hinj : Injective fun c : ℤ ↦ c • κ) :
    IsFixedSphere H (cone r) (n + 1) ∧ ∃ z : red (fixTheory H) ((n : ℤ) + 1) (cone r),
      IsCyclicGenerator z ∧ coneBoundary (fixTheory H) r hcof n z = κ := by
  have hi := injective_coneBoundary r hcof hY hr
  obtain ⟨z, hz⟩ := (exact_coneBoundary_map (fixTheory H) r hcof (n : ℤ) κ).1 hκ
  have hgen : IsCyclicGenerator z := by
    refine ⟨fun c d hcd ↦ hinj ?_, fun y ↦ ?_⟩
    · have h1 := congrArg (coneBoundary (fixTheory H) r hcof (n : ℤ)) hcd
      simpa only [map_zsmul, hz] using h1
    · obtain ⟨c, hc⟩ := hκ' (coneBoundary (fixTheory H) r hcof (n : ℤ) y)
        ((exact_coneBoundary_map (fixTheory H) r hcof (n : ℤ) _).2 ⟨y, rfl⟩)
      refine ⟨c, hi (n : ℤ) ?_⟩
      change coneBoundary (fixTheory H) r hcof (n : ℤ) (c • z) = _
      rw [map_zsmul, hz, hc]
  refine ⟨⟨⟨z, hgen⟩, fun q hq ↦ ?_⟩, z, hgen, hz⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by ring⟩
  have h1 := hX p fun h ↦ hq (by rw [h]; rfl)
  exact (hi p).subsingleton

end Cone

/-! ### The self-map of the wedge -/

section Realization

variable (G) [DiscreteTopology G] [Finite G]

/-- The sphere of the representation `AllOrbitsRep G`. -/
abbrev orbitSphere : PointedGSpace.{0} G := repSphere G (AllOrbitsRep G)

omit [LocallyCompactSpace G] in
theorem hasCellDim_orbitSphere : HasCellDim (orbitSphere G) (allOrbitsDim G) :=
  hasCellDim_onePoint

/-- The countable wedge of copies of the sphere. -/
abbrev orbitWedge : PointedGSpace.{0} G := wedge fun _ : ℕ × Fin 2 ↦ orbitSphere G

variable {G}

/-- The sum of two maps on the sphere. -/
abbrev orbitSum {B : PointedGSpace.{0} G} (f g : orbitSphere G ⟶ B) : orbitSphere G ⟶ B :=
  pinchSum (complexPinch G (SetRep (AllOrbits G))) isClosed_infty f g

theorem redMap_orbitSum {B : PointedGSpace.{0} G} [ContinuousSMul G B] (f g : orbitSphere G ⟶ B)
    (H : Subgroup G) (q : ℤ) (x : red (fixTheory H) q (orbitSphere G)) :
    redMap (fixTheory H) q (orbitSum f g) x =
      redMap (fixTheory H) q f x + redMap (fixTheory H) q g x :=
  redMap_pinchSum (fixTheory H) _ _ (isAdditive_fixedPointHomology _ _)
    (hasCellDim_orbitSphere G).nonempty complexPinch_left_homotopic complexPinch_right_homotopic
    f g q x

/-- A self-map of the sphere with the marks of `a` as degrees. -/
def burnsideMap (a : BurnsideRing G) : orbitSphere G ⟶ orbitSphere G :=
  (exists_sphereFixedDegree_eq_mark a).choose

omit [LocallyCompactSpace G] in
theorem redMap_burnsideMap (a : BurnsideRing G) (H : Subgroup G)
    (x : red (fixTheory H) (allOrbitsDim G H : ℤ) (orbitSphere G)) :
    redMap (fixTheory H) _ (burnsideMap a) x = BurnsideRing.mark H a • x := by
  refine (redMap_sphereSelfMap H (two_le_allOrbitsDim H) rfl _ x).trans ?_
  exact congrArg (· • x) ((exists_sphereFixedDegree_eq_mark a).choose_spec H)

variable (E D : Fin 2 → Fin 2 → BurnsideRing G)

/-- The inclusion of a summand of the wedge. -/
abbrev orbitIncl (j : ℕ × Fin 2) : orbitSphere G ⟶ orbitWedge G :=
  wedgeIncl (fun _ : ℕ × Fin 2 ↦ orbitSphere G) j

/-- The restriction of the self-map of the wedge to the summands. -/
def shiftSummand : ℕ × Fin 2 → (orbitSphere G ⟶ orbitWedge G)
  | (0, b) => orbitSum (burnsideMap (D 0 b) ≫ orbitIncl (0, 0))
      (burnsideMap (D 1 b) ≫ orbitIncl (0, 1))
  | (i + 1, b) => orbitSum
      (orbitSum (burnsideMap (D 0 b) ≫ orbitIncl (i + 1, 0))
        (burnsideMap (D 1 b) ≫ orbitIncl (i + 1, 1)))
      (orbitSum (burnsideMap (E 0 b) ≫ orbitIncl (i, 0)) (burnsideMap (E 1 b) ≫ orbitIncl (i, 1)))

/-- **The self-map of the wedge** defined by two matrices over the Burnside ring. -/
def shiftMap : orbitWedge G ⟶ orbitWedge G := wedgeDesc (shiftSummand E D)

/-- The homology of the wedge as a direct sum. -/
def orbitSumSystem (H : Subgroup G) (q : ℤ) :
    SumSystem (red (fixTheory H) q (orbitSphere G)) (red (fixTheory H) q (orbitWedge G)) where
  incl j := redMap (fixTheory H) q (orbitIncl j)
  proj j := redMap (fixTheory H) q (wedgeProj _ j)
  proj_incl_self j x := by rw [← redMap_comp, wedgeIncl_comp_wedgeProj_self, redMap_id]
  proj_incl_of_ne h x := by rw [← redMap_comp, wedgeIncl_comp_wedgeProj_of_ne h, redMap_constHom]
  exists_sum z := by
    obtain ⟨F, -, hF⟩ := eq_sum_wedge (fixTheory H) (isAdditive_fixedPointHomology _ _)
      (fun _ : ℕ × Fin 2 ↦ (hasCellDim_orbitSphere G).nonempty) q z
    exact ⟨F, hF⟩

theorem isShift_shiftMap (H : Subgroup G) {v w : Fin 2 → ℤ}
    (hE : ∀ b b', BurnsideRing.mark H (E b b') = idemCoeff v w b b')
    (hD : ∀ b b', BurnsideRing.mark H (D b b') = coidemCoeff v w b b') :
    (orbitSumSystem H (allOrbitsDim G H)).IsShift v w
      (redMap (fixTheory H) (allOrbitsDim G H : ℤ) (shiftMap E D)) := by
  have h1 (j : ℕ × Fin 2) (x) : redMap (fixTheory H) (allOrbitsDim G H : ℤ) (shiftMap E D)
      ((orbitSumSystem H (allOrbitsDim G H)).incl j x) =
        redMap (fixTheory H) (allOrbitsDim G H : ℤ) (shiftSummand E D j) x := by
    change redMap _ _ (shiftMap E D) (redMap _ _ (orbitIncl j) x) = _
    rw [← redMap_comp, shiftMap, wedgeIncl_comp_wedgeDesc]
  have h2 (a : BurnsideRing G) (j : ℕ × Fin 2) (x) :
      redMap (fixTheory H) (allOrbitsDim G H : ℤ) (burnsideMap a ≫ orbitIncl j) x =
        BurnsideRing.mark H a • (orbitSumSystem H (allOrbitsDim G H)).incl j x := by
    rw [redMap_comp, redMap_burnsideMap, map_zsmul]
    rfl
  constructor
  · intro b x
    rw [h1, shiftSummand, redMap_orbitSum, h2, h2, hD, hD]
  · intro i b x
    rw [h1, shiftSummand, redMap_orbitSum, redMap_orbitSum, redMap_orbitSum, h2, h2, h2, h2, hD,
      hD, hE, hE]

/-- **A complex with prescribed degrees.** Let `u` be a function on the conjugacy classes of
subgroups with values prime to `o(G)`. There is a pointed `G`-complex `C` and a pointed `G`-map from
`C` to the suspension of the sphere `S^V` such that the fixed point sets of `C` have the homology
of spheres and the degree on the `H`-fixed points is `u(H)`, for all `H`. -/
theorem exists_degree_cone {u : OrbitType G → ℤ}
    (hu : ∀ o, IsCoprime (u o) (HomotopyRep.weylLcm G : ℤ)) :
    ∃ (C : PointedGSpace.{0} G) (_ : ContinuousSMul G C) (f : C ⟶ coneSusp.obj (orbitSphere G)),
      HasCellDim C (allOrbitsDim G + 1) ∧
        ∀ H, HasFixedDegree H f (allOrbitsDim G H + 1) (u (OrbitType.mk H)) := by
  obtain ⟨w, E, D, hw, hE, hD⟩ := HomotopyRep.exists_burnside_matrix hu
  have hW : HasCellDim (orbitWedge G) (allOrbitsDim G) := .wedge fun _ ↦ hasCellDim_orbitSphere G
  obtain ⟨r, hr, hC⟩ := exists_hasCellDim_cone hW hW (shiftMap E D)
  have hcof := isGCofibration_ends hW.nonempty
  have hcofA := isGCofibration_ends (hasCellDim_orbitSphere G).nonempty
  refine ⟨cone r, inferInstance, collapse r ≫ coneSusp.map (wedgeProj _ (0, 0)), hC, fun H ↦ ?_⟩
  let n := allOrbitsDim G H
  let v : Fin 2 → ℤ := ![u (OrbitType.mk H), HomotopyRep.weylLcm G]
  have hA : IsFixedSphere H (orbitSphere G) n :=
    isFixedSphere_repSphere H (V := AllOrbitsRep G) (two_le_allOrbitsDim H)
  have hWs (q : ℤ) (hq : q ≠ n) : Subsingleton (red (fixTheory H) q (orbitWedge G)) :=
    subsingleton_red_wedge (fixTheory H) (isAdditive_fixedPointHomology _ _)
      (fun _ ↦ (hasCellDim_orbitSphere G).nonempty) fun _ ↦ hA.subsingleton q hq
  let S := orbitSumSystem H (n : ℤ)
  have hsh : S.IsShift v (w (OrbitType.mk H)) (redMap (fixTheory H) (n : ℤ) r) := by
    rw [← redMap_homotopic (fixTheory H) (n : ℤ) hr]
    exact isShift_shiftMap E D H
      (fun b b' ↦ (BurnsideRing.ghostHom_apply_mk _ _).symm.trans (hE b b' _))
      fun b b' ↦ (BurnsideRing.ghostHom_apply_mk _ _).symm.trans (hD b b' _)
  have hvw : v 0 * w (OrbitType.mk H) 0 + v 1 * w (OrbitType.mk H) 1 = 1 := hw _
  obtain ⟨g, hg⟩ := hA.exists_generator
  let κ : red (fixTheory H) (n : ℤ) (orbitWedge G) :=
    v 0 • S.incl (0, 0) g + v 1 • S.incl (0, 1) g
  have hκ1 : S.proj (0, 1) κ = v 1 • g := by
    rw [map_add, map_zsmul, map_zsmul, S.proj_incl_of_ne (by simp), S.proj_incl_self, smul_zero,
      zero_add]
  have hκ0 : S.proj (0, 0) κ = v 0 • g := by
    rw [map_add, map_zsmul, map_zsmul, S.proj_incl_self, S.proj_incl_of_ne (by simp), smul_zero,
      add_zero]
  obtain ⟨hs, z, hz, hzκ⟩ := exists_generator_cone r hcof hWs hWs (hsh.surjective hvw)
    (κ := κ) (hsh.map_kernel hvw g) (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hsh.exists_of_map_eq_zero hvw hy
      obtain ⟨c, rfl⟩ := hg.2 x
      refine ⟨c, ?_⟩
      simp only [map_zsmul, κ, smul_add]
      rw [smul_comm c (v 0), smul_comm c (v 1)])
    (fun c d hcd ↦ by
      have h1 : c • S.proj (0, 1) κ = d • S.proj (0, 1) κ := by
        rw [← map_zsmul, ← map_zsmul]
        exact congrArg _ hcd
      rw [hκ1, smul_smul, smul_smul] at h1
      exact mul_right_cancel₀ (Int.natCast_ne_zero.2 (HomotopyRep.weylLcm_ne_zero G)) (hg.1 h1))
  let e := suspEquiv (fixTheory H) hcofA (n : ℤ)
  refine ⟨hs, hA.susp hcofA, z, e.symm g, hz, hg.map e.symm, e.injective ?_⟩
  refine (congrArg e (redMap_comp (fixTheory H) ((n : ℤ) + 1) _ _ z)).trans ?_
  refine (suspEquiv_map (fixTheory H) hcof hcofA _ (n : ℤ) _).trans ?_
  refine (congrArg _ ((suspEquiv_collapse (fixTheory H) r hcof (n : ℤ) z).trans hzκ)).trans ?_
  refine hκ0.trans (Eq.trans ?_ (map_zsmul e _ _).symm)
  exact congrArg (v 0 • ·) (e.apply_symm_apply g).symm

end Realization

end TopComb.PointedGSpace
