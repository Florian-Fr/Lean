module

public import TopComb.EquivariantHomotopy.WirthmullerLie.IndexNeighbourhoods
public import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTransfer
public import TopComb.EquivariantHomotopy.StableStemInduction.StemInduction

/-!
# Induced self-maps of spheres and their degrees

Let `H` be a closed subgroup of a compact Lie group `G`, let `V` and `U` be representations of `G`,
and let `T` be a tubular neighbourhood of an orbit `G/H = G v ⊂ V` with normal representation `W`.

* `TopComb.OrbitTube.inducedSphereMap`: the pointed `G`-map `S^{V ⊕ U} → S^{V ⊕ U}` of a pointed
  `H`-map `f : S^U → S^U`, `(g(v + w), u) ↦ (g w^, g f(g⁻¹ u))` on the tube, where
  `w^ = w / (1 - ‖w‖)`, and constant outside of the tube (T. tom Dieck, *Transformation Groups*,
  de Gruyter, 1987, p. 244).
* `TopComb.OrbitTube.indexNeighbourhood`: an index neighbourhood of `K ⊂ U` for `f` defines an index
  neighbourhood of `G ×_H K = {(g v, g k)} ⊂ V ⊕ U` for the induced map.
* `TopComb.OrbitTube.sphereFixedDegree_inducedSphereMap`: if `f` is an index map of the compact
  `H`-space `X`, then the degrees of the induced map are the numbers `χ((G ×_H X)^K)`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval

namespace TopComb

/-- The trivial action of a topological group on `S⁰` is continuous. -/
instance continuousSMul_sphereZero (G : Type*) [Group G] [TopologicalSpace G] :
    ContinuousSMul G (SphereZero G) :=
  ⟨continuous_snd.congr fun p ↦ by rcases sphereZero_cases p.2 with h | h <;> rw [h] <;> rfl⟩

namespace OrbitTube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {s : LocalSection H L} {V : Type} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [DistribMulAction H W] (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V]
  [SMulCommClass H ℝ W] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U]

/-! ### The induced map -/

/-- **The induced map** `S^{V ⊕ U} → S^{V ⊕ U}` of a pointed `H`-map `f : S^U → S^U`, for a tubular
neighbourhood of an orbit `G/H` in `V`: `(g(v + w), u) ↦ (g w^, g f(g⁻¹ u))` on the tube and
constant outside of the tube. -/
def inducedSphereMap (f : SphereSelfMap H U) : SphereSelfMap G (V × U) :=
  ofSmashZero ((assocMap (smul_infty_sphereZero G)).comp ((T.orbitMap (smul_infty_sphereZero G)
    (smul_infty_sphereZero G) (subgroupSmashMap H f)).comp (assocInv (smul_infty_sphereZero G))))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G V]
  [ContinuousSMul G U] in
theorem assocInv_mk_zeroPoint (p : V × U) : (assocInv (smul_infty_sphereZero G)).1
    (Smash.mk (p : OnePoint (V × U)) (zeroPoint G)) =
      Smash.mk (p.1 : OnePoint V) (Smash.mk (p.2 : OnePoint U) (zeroPoint G)) :=
  (congrArg (assocInv (smul_infty_sphereZero G)).1 (assocMap_mk (smul_infty_sphereZero G) p.1 p.2
    (zeroPoint G)).symm).trans (assocInv_assocMap _ _)

/-- The value of the induced map in the points `(g(v + w), u)`. -/
theorem inducedSphereMap_mk (f : SphereSelfMap H U) (g : G) {w : W} (hw : ‖w‖ ≤ 1) (u : U) :
    (T.inducedSphereMap f).1 (((g • T.slice w, u) : V × U) : OnePoint (V × U)) =
      sphereAdd (LinearEquiv.refl ℝ (V × U)) (g • sphereAdd T.sum (((0 : L) : OnePoint L),
        ballExpand w), g • f.1 ((g⁻¹ • u : U) : OnePoint U)) := by
  have h1 : (T.orbitMap (smul_infty_sphereZero G) (smul_infty_sphereZero G)
      (subgroupSmashMap H f)).1 (Smash.mk ((g • T.slice w : V) : OnePoint V)
        (Smash.mk (u : OnePoint U) (zeroPoint G))) =
      Smash.mk (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w))
        (Smash.mk (g • f.1 ((g⁻¹ • u : U) : OnePoint U)) (zeroPoint G)) := by
    refine (T.orbitMap_mk (smul_infty_sphereZero G) (smul_infty_sphereZero G) _ g hw _).trans ?_
    refine congrArg (Smash.mk _) ?_
    change g • (Smash.mk (f.1 ((g⁻¹ • u : U) : OnePoint U)) (g⁻¹ • zeroPoint G) :
      RepSuspension G U (smul_infty_sphereZero G)) = _
    rw [Smash.smul_mk, smul_inv_smul]
  refine (congrArg (fun z ↦ smashZeroOut.1 ((assocMap (smul_infty_sphereZero G)).1 ((T.orbitMap
    (smul_infty_sphereZero G) (smul_infty_sphereZero G) (subgroupSmashMap H f)).1 z)))
      (assocInv_mk_zeroPoint (G := G) (g • T.slice w, u))).trans ?_
  refine (congrArg (fun z ↦ smashZeroOut.1 ((assocMap (smul_infty_sphereZero G)).1 z)) h1).trans ?_
  exact congrArg smashZeroOut.1 (sphereSumHomeomorph_mk (smul_infty_sphereZero G)
    (LinearEquiv.refl ℝ (V × U)) _ _ (zeroPoint G))

/-- The induced map is constant outside of the tube. -/
theorem inducedSphereMap_of_forall_ne (f : SphereSelfMap H U) {x : V}
    (hx : ∀ (g : G) (w : W), ‖w‖ < 1 → (x : OnePoint V) ≠ ((g • T.slice w : V) : OnePoint V))
    (u : U) : (T.inducedSphereMap f).1 (((x, u) : V × U) : OnePoint (V × U)) = ∞ := by
  refine (congrArg (fun z ↦ smashZeroOut.1 ((assocMap (smul_infty_sphereZero G)).1 ((T.orbitMap
    (smul_infty_sphereZero G) (smul_infty_sphereZero G) (subgroupSmashMap H f)).1 z)))
      (assocInv_mk_zeroPoint (G := G) (x, u))).trans ?_
  refine (congrArg (fun z ↦ smashZeroOut.1 ((assocMap (smul_infty_sphereZero G)).1 z))
    (T.orbitMap_of_forall_ne (smul_infty_sphereZero G) (smul_infty_sphereZero G)
      (subgroupSmashMap H f) hx (Smash.mk (u : OnePoint U) (zeroPoint G)))).trans ?_
  exact (congrArg smashZeroOut.1 (assocMap (smul_infty_sphereZero G)).2).trans smashZeroOut.2

/-- The value of the induced map in the points `(g(v + w), u)` for which `f(g⁻¹ u)` is finite. -/
theorem inducedSphereMap_coe {f : SphereSelfMap H U} {g : G} {w : W} (hw : ‖w‖ < 1) {u y : U}
    (h : f.1 ((g⁻¹ • u : U) : OnePoint U) = (y : OnePoint U)) :
    (T.inducedSphereMap f).1 (((g • T.slice w, u) : V × U) : OnePoint (V × U)) =
      (((g • T.sum (0, (1 - ‖w‖)⁻¹ • w), g • y) : V × U) : OnePoint (V × U)) := by
  rw [T.inducedSphereMap_mk f g hw.le, h, ballExpand_of_lt hw]
  rfl

/-! ### The index neighbourhood of the induced map -/

/-- The map `((g, w), u) ↦ (g(v + w), u)`. -/
def tubeProd (U : Type) (a : (G × UnitBall W) × U) : V × U := (a.1.1 • T.slice (a.1.2 : W), a.2)

/-- The points `((g, w), u)` with `‖w‖ < 1` and `g⁻¹ u ∈ D`. -/
def tubeDomain (D : Set U) : Set ((G × UnitBall W) × U) :=
  {a | ‖(a.1.2 : W)‖ < 1 ∧ a.1.1⁻¹ • a.2 ∈ D}

omit [IsTopologicalGroup G] [CompactSpace H] [SMulCommClass H ℝ W] [FiniteDimensional ℝ V]
  [NormedSpace ℝ U] [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U] in
theorem isClosedMap_tubeProd : IsClosedMap (T.tubeProd U) := by
  have h : Continuous fun a : G × UnitBall W ↦ a.1 • T.slice (a.2 : W) :=
    continuous_fst.smul (T.continuous_slice.comp (continuous_subtype_val.comp continuous_snd))
  exact (h.isProperMap.prodMap isProperMap_id).isClosedMap

omit [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [SMulCommClass H ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [DistribMulAction G U]
  [ContinuousSMul G U] in
/-- The fibres of `((g, w), u) ↦ (g(v + w), u)`. -/
theorem exists_of_tubeProd_eq {a a' : (G × UnitBall W) × U}
    (h : T.tubeProd U a = T.tubeProd U a') :
    ∃ k : H, a'.1.1 = a.1.1 * k ∧ (a.1.2 : W) = k • (a'.1.2 : W) ∧ a.2 = a'.2 := by
  have h3 : (T.tubeProd U a).1 = (T.tubeProd U a').1 := congrArg Prod.fst h
  have h4 : (T.tubeProd U a).2 = (T.tubeProd U a').2 := congrArg Prod.snd h
  obtain ⟨k, h1, h2⟩ := T.exists_of_smul_slice_eq a.1.2.2 a'.1.2.2 h3
  exact ⟨k, h1, h2, h4⟩

omit [CompactSpace H] [FiniteDimensional ℝ V] [SMulCommClass H ℝ W] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] in
/-- The image of the domain, and continuity on it. -/
theorem isOpen_tubeProd_image {D : Set U} (hD : IsOpen D) (hDH : ∀ (h : H), ∀ u ∈ D, h • u ∈ D)
    {Z : Type*} [TopologicalSpace Z] : IsOpen (T.tubeProd U '' tubeDomain D) ∧
      ∀ f : V × U → Z, ContinuousOn (f ∘ T.tubeProd U) (tubeDomain D) →
        ContinuousOn f (T.tubeProd U '' tubeDomain D) := by
  refine isOpen_image_and_continuousOn (T.isClosedMap_tubeProd (U := U)) ?_ ?_
    (N := {x : V | ∃ g ∈ (univ : Set G), ∃ w : W, ‖w‖ < 1 ∧ x = g • (T.point + T.sum (0, w))} ×ˢ
      (univ : Set U)) ((T.isOpen_image univ isOpen_univ).prod isOpen_univ) ?_ ?_
  · have h1 : IsOpen {a : (G × UnitBall W) × U | ‖(a.1.2 : W)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : Continuous fun a : (G × UnitBall W) × U ↦ a.1.1⁻¹ • a.2 := by fun_prop
    exact h1.inter (hD.preimage h2)
  · intro a ha a' h
    obtain ⟨k, h1, h2, h3⟩ := T.exists_of_tubeProd_eq h
    refine ⟨?_, ?_⟩
    · rw [← T.norm_smul k, ← h2]
      exact ha.1
    · rw [h1, ← h3, mul_inv_rev, mul_smul]
      exact hDH k⁻¹ _ ha.2
  · rintro ⟨x, u⟩ ⟨⟨g, -, w, hw, rfl⟩, -⟩
    exact ⟨((g, ⟨w, hw.le⟩), u), rfl⟩
  · exact fun a ha ↦ ⟨⟨a.1.1, mem_univ _, a.1.2, ha.1, rfl⟩, mem_univ _⟩

/-- The subset `G ×_H K = {(g v, g k)}` of `V ⊕ U`. -/
def inducedSet (K : Set U) : Set (V × U) := {p | ∃ g : G, ∃ k ∈ K, p = (g • T.point, g • k)}

open Classical in
/-- The function `(g(v + w), u) ↦ (g v, g r(g⁻¹ u))`, extended by `0`. -/
def inducedRetr (r : U → U) (D : Set U) (p : V × U) : V × U :=
  if h : ∃ a ∈ tubeDomain (G := G) (W := W) D, T.tubeProd U a = p then
    (h.choose.1.1 • T.point, h.choose.1.1 • r (h.choose.1.1⁻¹ • h.choose.2)) else 0

omit [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [SMulCommClass H ℝ W]
  [NormedSpace ℝ U] [FiniteDimensional ℝ U] [ContinuousSMul G U] in
theorem inducedRetr_tubeProd {r : U → U} {D : Set U}
    (hr : ∀ (h : H), ∀ u ∈ D, r (h • u) = h • r u) {a : (G × UnitBall W) × U}
    (ha : a ∈ tubeDomain (G := G) (W := W) D) :
    T.inducedRetr r D (T.tubeProd U a) = (a.1.1 • T.point, a.1.1 • r (a.1.1⁻¹ • a.2)) := by
  have h : ∃ a' ∈ tubeDomain (G := G) (W := W) D, T.tubeProd U a' = T.tubeProd U a := ⟨a, ha, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨k, h1, -, h3⟩ := T.exists_of_tubeProd_eq h.choose_spec.2.symm
  rw [h1, ← h3]
  refine Prod.ext ?_ ?_
  · change (a.1.1 * (k : G)) • T.point = a.1.1 • T.point
    rw [mul_smul, T.smul_point]
  · change (a.1.1 * (k : G)) • r ((a.1.1 * (k : G))⁻¹ • a.2) = a.1.1 • r (a.1.1⁻¹ • a.2)
    have h4 : (a.1.1 * (k : G))⁻¹ • a.2 = k⁻¹ • a.1.1⁻¹ • a.2 := by
      rw [mul_inv_rev, mul_smul]
      rfl
    rw [h4, hr k⁻¹ _ ha.2, mul_smul]
    exact congrArg (a.1.1 • ·) (smul_inv_smul k _)

/-- **The index neighbourhood of the induced map**: if `K ⊂ U` has an index neighbourhood for the
pointed `H`-map `f : S^U → S^U`, then `G ×_H K = {(g v, g k)} ⊂ V ⊕ U` has an index neighbourhood
for the induced pointed `G`-map `S^{V ⊕ U} → S^{V ⊕ U}`. The retraction is
`(g(v + w), u) ↦ (g v, g r(g⁻¹ u))`. -/
def indexNeighbourhood [SMulCommClass G ℝ V] [SMulCommClass G ℝ U] {f : SphereSelfMap H U}
    {K : Set U} (d : IndexNeighbourhood f K) :
    IndexNeighbourhood (T.inducedSphereMap f) (T.inducedSet K) :=
  have hmem : ∀ {g : G} {k : U}, k ∈ K → ((g, (⟨0, norm_zero.trans_le zero_le_one⟩ : UnitBall W)),
      g • k) ∈ tubeDomain (G := G) (W := W) d.domain := fun {g k} hk ↦
    ⟨norm_zero.trans_lt zero_lt_one, by
      change g⁻¹ • g • k ∈ _
      rw [inv_smul_smul]
      exact d.subset_domain hk⟩
  have hslice : T.slice 0 = T.point := by
    rw [slice, Prod.mk_zero_zero, map_zero, add_zero]
  have hzero : ∀ (g : G) (k : U), T.tubeProd U ((g, ⟨0, norm_zero.trans_le zero_le_one⟩), g • k) =
      (g • T.point, g • k) := fun g k ↦ Prod.ext (congrArg (g • ·) hslice) rfl
  have hval : ∀ a ∈ tubeDomain (G := G) (W := W) d.domain,
      (T.inducedSphereMap f).1 (T.tubeProd U a : OnePoint (V × U)) =
        (((a.1.1 • T.sum (0, (1 - ‖(a.1.2 : W)‖)⁻¹ • (a.1.2 : W)),
          a.1.1 • d.map (a.1.1⁻¹ • a.2)) : V × U) : OnePoint (V × U)) := fun a ha ↦
    T.inducedSphereMap_coe ha.1 (d.apply_eq _ ha.2)
  have hsmul : ∀ (g : G), ∀ a ∈ tubeDomain (G := G) (W := W) d.domain,
      ((g * a.1.1, a.1.2), g • a.2) ∈ tubeDomain (G := G) (W := W) d.domain ∧
        T.tubeProd U ((g * a.1.1, a.1.2), g • a.2) = g • T.tubeProd U a := fun g a ha ↦
    ⟨⟨ha.1, by
      change (g * a.1.1)⁻¹ • g • a.2 ∈ _
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
      exact ha.2⟩, Prod.ext (mul_smul g a.1.1 _) rfl⟩
  { domain := T.tubeProd U '' tubeDomain d.domain
    retr := T.inducedRetr d.retr d.domain
    map := fun p ↦ ((T.inducedSphereMap f).1 (p : OnePoint (V × U))).elim 0 id
    isCompact := by
      have h : T.inducedSet K = (fun p : G × U ↦ (p.1 • T.point, p.1 • p.2)) '' (univ ×ˢ K) := by
        ext p
        constructor
        · rintro ⟨g, k, hk, rfl⟩
          exact ⟨(g, k), ⟨mem_univ _, hk⟩, rfl⟩
        · rintro ⟨⟨g, k⟩, ⟨-, hk⟩, rfl⟩
          exact ⟨g, k, hk, rfl⟩
      rw [h]
      exact (isCompact_univ.prod d.isCompact).image (by fun_prop)
    isOpen_domain := (T.isOpen_tubeProd_image d.isOpen_domain d.smul_mem_domain (Z := U)).1
    subset_domain := by
      rintro _ ⟨g, k, hk, rfl⟩
      exact ⟨_, hmem hk, hzero g k⟩
    smul_mem_domain := by
      rintro g _ ⟨a, ha, rfl⟩
      exact ⟨_, (hsmul g a ha).1, (hsmul g a ha).2⟩
    continuousOn_retr := by
      refine (T.isOpen_tubeProd_image d.isOpen_domain d.smul_mem_domain).2 _ ?_
      refine ContinuousOn.congr (f := fun a : (G × UnitBall W) × U ↦
        (a.1.1 • T.point, a.1.1 • d.retr (a.1.1⁻¹ • a.2))) ?_
          fun a ha ↦ T.inducedRetr_tubeProd d.retr_smul ha
      have h1 : ContinuousOn (fun a : (G × UnitBall W) × U ↦ d.retr (a.1.1⁻¹ • a.2))
          (tubeDomain (G := G) (W := W) d.domain) :=
        d.continuousOn_retr.comp (f := fun a : (G × UnitBall W) × U ↦ a.1.1⁻¹ • a.2)
          (by fun_prop) fun a ha ↦ ha.2
      have h2 : ContinuousOn (fun a : (G × UnitBall W) × U ↦ a.1.1)
          (tubeDomain (G := G) (W := W) d.domain) := by fun_prop
      exact (h2.smul continuousOn_const).prodMk (h2.smul h1)
    retr_mem := by
      rintro _ ⟨a, ha, rfl⟩
      rw [T.inducedRetr_tubeProd d.retr_smul ha]
      exact ⟨a.1.1, _, d.retr_mem _ ha.2, rfl⟩
    retr_eq := by
      rintro _ ⟨g, k, hk, rfl⟩
      rw [← hzero, T.inducedRetr_tubeProd d.retr_smul (hmem hk), hzero]
      change (g • T.point, g • d.retr (g⁻¹ • g • k)) = _
      rw [inv_smul_smul, d.retr_eq k hk]
    retr_smul := by
      rintro g _ ⟨a, ha, rfl⟩
      rw [← (hsmul g a ha).2, T.inducedRetr_tubeProd d.retr_smul (hsmul g a ha).1,
        T.inducedRetr_tubeProd d.retr_smul ha]
      refine Prod.ext (mul_smul g a.1.1 _) ?_
      change (g * a.1.1) • d.retr ((g * a.1.1)⁻¹ • g • a.2) = g • a.1.1 • d.retr (a.1.1⁻¹ • a.2)
      rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
    apply_eq := by
      rintro _ ⟨a, ha, rfl⟩
      rw [hval a ha]
      rfl
    mem_of_apply_eq_zero := by
      rintro ⟨x, u⟩ h
      rcases T.tube_cases (B := U) (x : OnePoint V) with ⟨g, w, hw, hx⟩ | ⟨h1, -⟩
      · obtain rfl : x = g • T.slice w := OnePoint.coe_injective hx
        cases hy : f.1 ((g⁻¹ • u : U) : OnePoint U) with
        | infty =>
          rw [T.inducedSphereMap_mk f g hw.le, hy, onePoint_smul_infty, sphereAdd_infty_right] at h
          exact absurd h.symm (OnePoint.coe_ne_infty _)
        | coe y =>
          rw [T.inducedSphereMap_coe hw hy] at h
          have h1 := OnePoint.coe_injective h
          have h2 : g • T.sum (0, (1 - ‖w‖)⁻¹ • w) = 0 := congrArg Prod.fst h1
          have h3 : g • y = 0 := congrArg Prod.snd h1
          have h4 : ((0 : L), (1 - ‖w‖)⁻¹ • w) = 0 :=
            T.sum.map_eq_zero_iff.1 ((smul_eq_zero_iff_eq g).1 h2)
          have h5 : w = 0 := (smul_eq_zero_iff_right (inv_ne_zero (sub_pos.2 hw).ne')).1
            (congrArg Prod.snd h4)
          rw [(smul_eq_zero_iff_eq g).1 h3] at hy
          refine ⟨g, g⁻¹ • u, d.mem_of_apply_eq_zero _ hy, ?_⟩
          rw [h5, hslice, smul_inv_smul]
      · exact absurd ((T.inducedSphereMap_of_forall_ne f h1 u).symm.trans h).symm
          (OnePoint.coe_ne_infty _)
    segment_ne := by
      rintro _ ⟨⟨⟨g, w⟩, u⟩, ha, rfl⟩ hK t h
      rw [T.inducedRetr_tubeProd d.retr_smul ha, hval _ ha] at h
      obtain ⟨hw, hu⟩ : ‖(w : W)‖ < 1 ∧ g⁻¹ • u ∈ d.domain := ha
      have h1 : (1 - (t : ℝ)) • g • T.sum (0, (1 - ‖(w : W)‖)⁻¹ • (w : W)) +
          (t : ℝ) • (g • T.slice w - g • T.point) = 0 := congrArg Prod.fst h
      have h2 : (1 - (t : ℝ)) • g • d.map (g⁻¹ • u) + (t : ℝ) • (u - g • d.retr (g⁻¹ • u)) = 0 :=
        congrArg Prod.snd h
      have h3 : (1 - (t : ℝ)) • d.map (g⁻¹ • u) + (t : ℝ) • (g⁻¹ • u - d.retr (g⁻¹ • u)) = 0 := by
        refine (smul_eq_zero_iff_eq g).1 ?_
        rw [smul_add, smul_comm g, smul_comm g, smul_sub, smul_inv_smul]
        exact h2
      have hk : g⁻¹ • u ∈ K := by
        by_contra hk
        exact d.segment_ne _ hu hk t h3
      have h4 : (1 - (t : ℝ)) • T.sum (0, (1 - ‖(w : W)‖)⁻¹ • (w : W)) +
          (t : ℝ) • T.sum (0, (w : W)) = 0 := by
        refine (smul_eq_zero_iff_eq g).1 ?_
        rw [smul_add, smul_comm g, smul_comm g]
        rw [← smul_sub, slice, add_sub_cancel_left] at h1
        exact h1
      rw [← map_smul, ← map_smul, ← map_add] at h4
      have h5 : (1 - (t : ℝ)) • (1 - ‖(w : W)‖)⁻¹ • (w : W) + (t : ℝ) • (w : W) = 0 :=
        congrArg Prod.snd (T.sum.map_eq_zero_iff.1 h4)
      have h6 : (0 : ℝ) < (1 - (t : ℝ)) * (1 - ‖(w : W)‖)⁻¹ + t := by
        have h7 : 1 ≤ (1 - ‖(w : W)‖)⁻¹ :=
          (one_le_inv₀ (sub_pos.2 hw)).2 (by linarith [norm_nonneg (w : W)])
        nlinarith [t.2.1, t.2.2]
      rw [smul_smul, ← add_smul] at h5
      have h8 : (w : W) = 0 := (smul_eq_zero_iff_right h6.ne').1 h5
      refine hK ⟨g, g⁻¹ • u, hk, ?_⟩
      change (g • T.slice (w : W), u) = _
      rw [h8, hslice, smul_inv_smul] }

/-! ### The degrees of the induced map -/

/-- **The degrees of the induced map** (T. tom Dieck, *Transformation Groups*, p. 244): if the
pointed `H`-map `f : S^U → S^U` is an index map for the compact `H`-space `X`, embedded in `U` by
`i`, then the degrees of the induced pointed `G`-map are the Euler characteristics
`χ((G ×_H X)^K)`. -/
theorem sphereFixedDegree_inducedSphereMap [SMulCommClass G ℝ V] [SMulCommClass G ℝ U]
    {X : Type} [TopologicalSpace X] [MulAction H X]
    [CompactSpace (TwistedProduct H X)] {f : SphereSelfMap H U} {i : X → U}
    (d : IndexNeighbourhood f (range i)) (hi : Continuous i) (hi' : Function.Injective i)
    (hiH : ∀ (h : H) x, i (h • x) = h • i x) {K : Subgroup G}
    (hK : 2 ≤ finrank ℝ (repFixed (V × U) K)) :
    sphereFixedDegree (T.inducedSphereMap f) K =
      Cech.eulerChar (fixedSubMulAction K (TwistedProduct H X)) ∅ := by
  let F : EquivariantMap H X (V × U) := ⟨⟨fun x ↦ (T.point, i x), continuous_const.prodMk hi⟩,
    fun h x ↦ Prod.ext (T.smul_point h).symm (hiH h x)⟩
  let j : EquivariantMap G (TwistedProduct H X) (V × U) := TwistedProduct.extendInduction F
  have hj : ∀ g x, j (TwistedProduct.mk g x) = (g • T.point, g • i x) :=
    fun g x ↦ TwistedProduct.extendInduction_mk F g x
  have hr : T.inducedSet (range i) = range j := by
    ext p
    constructor
    · rintro ⟨g, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨TwistedProduct.mk g x, hj g x⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective z
      exact ⟨g, i x, mem_range_self x, hj g x⟩
  have hslice : ∀ g : G, g • (T.point + T.sum (0, (0 : W))) = g • T.point := fun g ↦ by
    rw [Prod.mk_zero_zero, map_zero, add_zero]
  have hj' : Function.Injective j := fun z z' h ↦ by
    obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨g', x', rfl⟩ := TwistedProduct.mk_surjective z'
    rw [hj, hj] at h
    have h1 : g • T.point = g' • T.point := congrArg Prod.fst h
    have h2 : g • i x = g' • i x' := congrArg Prod.snd h
    have h3 : g⁻¹ * g' ∈ H := T.mem_of_smul_eq _ (0 : W) (0 : W) (norm_zero.trans_le zero_le_one)
      (norm_zero.trans_le zero_le_one) (by
        rw [hslice, mul_smul, ← h1, inv_smul_smul, Prod.mk_zero_zero, map_zero, add_zero])
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨_, h3⟩, (mul_inv_cancel_left g g').symm, hi' ?_⟩
    rw [hiH]
    change i x = (g⁻¹ * g') • i x'
    rw [mul_smul, ← h2, inv_smul_smul]
  have d' : IndexNeighbourhood (T.inducedSphereMap f) (range j) := hr ▸ T.indexNeighbourhood d
  exact d'.sphereFixedDegree_eq_of_range j.continuous hj' j.map_smul hK

end OrbitTube

end TopComb
