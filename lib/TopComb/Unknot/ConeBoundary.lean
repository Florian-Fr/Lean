module

public import TopComb.Unknot.LinkPairUse
public import TopComb.Unknot.Glue

@[expose] public section

/-!
# Boundaries of PL balls and spheres in the cone sense

`TopComb.boundaryStmt : BoundaryStmt`. For a PL `(n+1)`-ball `B`, the cone-neighbourhood boundary
`plManifoldBoundary n B` (points with a cone neighbourhood on a PL ball) is the boundary
`plBoundary (n+1) B`; for a PL `(n+1)`-sphere it is empty.

## Proof

* **Invariance** (`TopComb.PLEquiv.mem_plManifoldBoundary_iff`): triangulate with the point a vertex
  and the PL homeomorphism affine on simplices; the image of the vertex star is a cone neighbourhood
  of the image point on the image of the link (as in `TopComb.IsPLManifold.vertexLink`).
* **The cross-polytope** (`TopComb.mem_plManifoldBoundary_crossBall_iff`): an interior point is the
  apex of the cross-polytope as a cone on its boundary sphere; a boundary point has no cone
  neighbourhood on a sphere, because coning would make it an interior point of `ℝ^{n+1}`
  (invariance of domain, `TopComb.mem_interior_of_homeomorph`).
* **Spheres**: in the cross-polytope sphere, a point with `x₀ ≠ 0` lies in the open hemisphere
  `{s x₀ > 0}`; a small cone neighbourhood on a ball would lie in the closed hemisphere, a PL ball
  with boundary the equator. Other points are moved there by a coordinate swap.
-/

noncomputable section

open Set Metric Topology Filter TauCeti Geometry

namespace TopComb

/-! ### Invariance under PL homeomorphisms -/

section Invariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A PL homeomorphism carries boundary points (in the cone sense) to boundary points. -/
theorem PLEquiv.mem_plManifoldBoundary_of {n : ℕ} {X : Set F} {Y : Set E}
    (hX : IsPLManifold (n + 1) X) (e : PLEquiv X Y) (x : X)
    (hx : (x : F) ∈ plManifoldBoundary n X) :
    (e.toHomeomorph x : E) ∈ plManifoldBoundary n Y := by
  classical
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  set p : F := (x : F)
  have hpX : p ∈ X := x.2
  set v : E := (e.toHomeomorph x : E)
  have hfp : f p = v := hfe x
  have hfinj : InjOn f X := fun z hz w hw h => by
    rw [hfe ⟨z, hz⟩, hfe ⟨w, hw⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have hfX : MapsTo f X Y := fun z hz => by rw [hfe ⟨z, hz⟩]; exact Subtype.coe_prop _
  -- triangulate `X` with `p` a vertex and `f` affine on simplices
  have hpoly_p : IsCompactPolyhedron ({p} : Set F) := by
    simpa using isCompactPolyhedron_convexHull_finset ({p} : Finset F)
  obtain ⟨J, hJ, hJp, hJA⟩ := hX.1.exists_triangulation (ι := Unit) (Y := fun _ => {p})
    (fun _ => hpoly_p) (fun _ => singleton_subset_iff.2 hpX) (M := Unit) (f := fun _ => f)
    (fun _ => hf)
  have hpJ : p ∈ J.vertices := by
    have hp' : p ∈ (subcomplexIn J {p}).space := by rw [(hJp ()).2]; rfl
    obtain ⟨ρ, ⟨hρJ, hρp⟩, hpρ⟩ := SimplicialComplex.mem_space_iff.1 hp'
    have hρ : ρ = {p} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun w hw => hρp (subset_convexHull ℝ _ hw)⟩
      obtain ⟨w, hw⟩ := J.nonempty_of_mem_faces hρJ
      have := hρp (subset_convexHull ℝ _ hw)
      rw [mem_singleton_iff] at this
      rwa [← this]
    rw [SimplicialComplex.mem_vertices, ← hρ]
    exact hρJ
  -- the link of `p` is a ball
  have hNJ := hX.isConeNbhd_vertexLink hJ hpJ
  have hball : IsPLBallE n (TopComb.faceLink J {p}).space := (hX.isPLBall_vertexLink_iff hJ hpJ).2 hx
  -- transport the star of `p` by `f`
  set LJ := (TopComb.faceLink J {p}).space
  have hLJX : LJ ⊆ X := hJ.2 ▸ SimplicialComplex.space_mono (faceLink_le J _)
  have hconeX : coneSet p LJ ⊆ X := hNJ.2.2.2.1
  have hkey : ∀ y ∈ LJ, ∀ t ∈ Icc (0 : ℝ) 1, f (t • y + (1 - t) • p) = t • f y + (1 - t) • v := by
    intro y hy t ht
    obtain ⟨ρ, ⟨-, -, hρp⟩, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨A, hA⟩ := hJA _ hρp ()
    rw [← hfp]
    exact eq_combo_of_eqOn (convex_convexHull ℝ _) hA
      (convexHull_mono (by simp) hyρ) (subset_convexHull ℝ _ (by simp)) ht
  set L' := f '' LJ
  have hLJpoly : IsCompactPolyhedron LJ := ⟨TopComb.faceLink J {p}, finite_faces_faceLink hJ.1 _, rfl⟩
  let φ₂ : PLEquiv LJ L' := PLEquiv.ofInjOn' hLJpoly (hf.mono hLJX) (hfinj.mono hLJX) rfl
  have hcone : coneSet v L' = f '' coneSet p LJ := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hkey y hy t ht⟩
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, t, ht, hkey y hy t ht⟩
  have hNY : IsConeNbhd Y v L' := by
    refine ⟨φ₂.isCompactPolyhedron hLJpoly, ?_, ?_, ?_, ?_⟩
    · rintro ⟨y, hy, hfy⟩
      rw [← hfp] at hfy
      have := hfinj (hLJX hy) hpX hfy
      exact notMem_space_faceLink (this ▸ hy)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ t ht t' ht' hEq
      rw [← hkey z hz t ht, ← hkey z' hz' t' ht'] at hEq
      have h := hfinj (hconeX ⟨z, hz, t, ht, rfl⟩) (hconeX ⟨z', hz', t', ht', rfl⟩) hEq
      rcases isConeInjective_faceLink z hz z' hz' t ht t' ht' h with h0 | ⟨htt, rfl⟩
      · exact .inl h0
      · exact .inr ⟨htt, rfl⟩
    · rw [hcone]
      rintro _ ⟨z, hz, rfl⟩
      exact hfX (hconeX hz)
    · rw [hcone]
      have h := e.image_mem_nhdsWithin hfe hconeX hpX hNJ.2.2.2.2
      rwa [hfp] at h
  exact ⟨(e.toHomeomorph x).2, L', hNY, hball.of_plEquiv φ₂⟩

/-- **PL homeomorphisms preserve the boundary** (in the cone sense). -/
theorem PLEquiv.mem_plManifoldBoundary_iff {n : ℕ} {X : Set F} {Y : Set E}
    (hX : IsPLManifold (n + 1) X) (e : PLEquiv X Y) (x : X) :
    (e.toHomeomorph x : E) ∈ plManifoldBoundary n Y ↔ (x : F) ∈ plManifoldBoundary n X := by
  refine ⟨fun h => ?_, e.mem_plManifoldBoundary_of hX x⟩
  have := e.symm.mem_plManifoldBoundary_of (hX.of_plEquiv e) (e.toHomeomorph x) h
  rwa [show e.symm.toHomeomorph (e.toHomeomorph x) = x from e.toHomeomorph.symm_apply_apply x]
    at this

end Invariance

/-! ### The cross-polytope -/

section Model

variable {n : ℕ}

theorem isPLManifold_crossBall (q : ℕ) : IsPLManifold q (crossBall q) :=
  (isPLBall_crossBall q).isPLManifold

/-- An interior point of the cross-polytope is the apex of a cone neighbourhood on the boundary
sphere. -/
theorem isConeNbhd_crossBall_of_lt {z : Fin (n + 1) → ℝ} (hz : l1Norm z < 1) :
    IsConeNbhd (crossBall (n + 1)) z (crossSphere (n + 1)) := by
  have hc := coneSet_crossSphere_of_lt (Nat.succ_pos n) hz
  refine ⟨isCompactPolyhedron_crossSphere n, fun h => ?_, isConeInjective_crossSphere_of_lt hz,
    hc.subset, ?_⟩
  · rw [mem_crossSphere] at h; linarith
  · rw [hc]; exact self_mem_nhdsWithin

/-- **A boundary point of the cross-polytope has no cone neighbourhood on a sphere**: coning the
sphere would make the point interior (invariance of domain). -/
theorem not_isPLSphere_of_isConeNbhd_crossBall {z : Fin (n + 1) → ℝ}
    (hz : z ∈ crossSphere (n + 1)) {L : Set (Fin (n + 1) → ℝ)}
    (hN : IsConeNbhd (crossBall (n + 1)) z L) : ¬ IsPLSphere n L := by
  rintro ⟨φL⟩
  obtain ⟨c⟩ := isPLSphere_crossSphere n
  obtain ⟨Φ, hΦ⟩ := (c.symm.trans φL).exists_coneExtension (isPLSphere_crossSphere n)
    (isConeInjective_zero_crossSphere (n + 1)) hN.2.2.1
  obtain ⟨y, hy⟩ := crossSphere_nonempty (q := n + 1) (Nat.succ_pos n)
  have h0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • (0 : Fin (n + 1) → ℝ) ∈
      coneSet 0 (crossSphere (n + 1)) := ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hΦ0 := hΦ y hy 0 ⟨le_rfl, zero_le_one⟩ h0
  simp only [zero_smul, sub_zero, one_smul, zero_add] at hΦ0 h0
  have hX : coneSet 0 (crossSphere (n + 1)) = crossBall (n + 1) :=
    coneSet_zero_crossSphere (Nat.succ_pos n)
  have h0int : ((⟨0, h0⟩ : coneSet 0 (crossSphere (n + 1))) : Fin (n + 1) → ℝ) ∈
      interior (coneSet 0 (crossSphere (n + 1))) := by
    show (0 : Fin (n + 1) → ℝ) ∈ interior (coneSet 0 (crossSphere (n + 1)))
    rw [hX]; exact zero_mem_interior_crossBall _
  have hzint := mem_interior_of_homeomorph Φ.toHomeomorph h0int
  rw [hΦ0] at hzint
  have : z ∈ interior (crossBall (n + 1)) := interior_mono hN.2.2.2.1 hzint
  rw [← frontier_crossBall] at hz
  exact hz.2 this

/-- **The boundary of the cross-polytope in the cone sense is its boundary sphere.** -/
theorem mem_plManifoldBoundary_crossBall_iff {z : Fin (n + 1) → ℝ} (hz : z ∈ crossBall (n + 1)) :
    z ∈ plManifoldBoundary n (crossBall (n + 1)) ↔ z ∈ crossSphere (n + 1) := by
  classical
  constructor
  · rintro ⟨-, L, hN, hL⟩
    by_contra hzs
    have hlt : l1Norm z < 1 := lt_of_le_of_ne (mem_crossBall.1 hz) hzs
    obtain ⟨e⟩ := hN.nonempty_plEquiv (isConeNbhd_crossBall_of_lt hlt)
    exact ((isPLSphere_crossSphere n).of_plEquiv e).not_isPLBall hL
  · intro hzs
    have hpz : IsCompactPolyhedron ({z} : Set (Fin (n + 1) → ℝ)) := by
      simpa using isCompactPolyhedron_convexHull_finset ({z} : Finset (Fin (n + 1) → ℝ))
    obtain ⟨K, -, hK, -, -, hzK⟩ := exists_triangulation_full (isCell_crossBall _).isCompactPolyhedron
      hpz (singleton_subset_iff.2 hz) rfl
    have hM := isPLManifold_crossBall (n + 1)
    rcases hM.vertexLink hK hzK with h | h
    · exact absurd h (not_isPLSphere_of_isConeNbhd_crossBall hzs (hM.isConeNbhd_vertexLink hK hzK))
    · exact (hM.isPLBall_vertexLink_iff hK hzK).1 h

end Model

/-! ### Balls -/

section Balls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **For a PL ball the cone-sense boundary is the boundary.** -/
theorem IsPLBallE.plManifoldBoundary_eq {n : ℕ} {B : Set E} (hB : IsPLBallE (n + 1) B) :
    plManifoldBoundary n B = plBoundary (n + 1) B := by
  obtain ⟨c⟩ := isPLBall_crossBall (n + 1)
  obtain ⟨eB⟩ := hB
  set e : PLEquiv (crossBall (n + 1)) B := c.symm.trans eB
  have hM := isPLManifold_crossBall (n + 1)
  have key : ∀ v ∈ B, (v ∈ plManifoldBoundary n B ↔ v ∈ plBoundary (n + 1) B) := by
    intro v hv
    set z := e.toHomeomorph.symm ⟨v, hv⟩
    have hvz : (e.toHomeomorph z : E) = v := by simp [z]
    rw [← hvz, e.mem_plManifoldBoundary_iff hM z, mem_plManifoldBoundary_crossBall_iff z.2,
      e.mapsPair_crossSphere_plBoundary z]
  ext v
  constructor
  · intro h; exact (key v h.1).1 h
  · intro h; exact (key v (plBoundary_subset _ _ h)).2 h

end Balls

/-! ### Spheres -/

section Spheres

variable {n : ℕ}

/-- A point of the model sphere with `x₀ ≠ 0` is not a boundary point: it lies in the open
hemisphere `{s x₀ > 0}`, inside the closed hemisphere, a PL ball with boundary the equator. -/
theorem notMem_plManifoldBoundary_crossSphere_of {w : Fin (n + 2) → ℝ}
    (hw : w ∈ crossSphere (n + 2)) (hw0 : w 0 ≠ 0) :
    w ∉ plManifoldBoundary n (crossSphere (n + 2)) := by
  set s : ℝ := if 0 < w 0 then 1 else -1 with hsdef
  have hs : |s| = 1 := by rw [hsdef]; split_ifs <;> simp
  have hsw : 0 < s * w 0 := by
    rw [hsdef]
    split_ifs with h
    · simpa using h
    · have : w 0 < 0 := lt_of_le_of_ne (not_lt.1 h) hw0
      linarith
  obtain ⟨Ψ, -, hΨ, -⟩ := exists_plEquiv_hemisphere (m := n) (n := 0) (Nat.zero_le _) hs
  have hHball : IsPLBallE (n + 1) (hemisphere (n + 1) s) := (isPLBall_crossBall _).of_plEquiv Ψ
  have hHS : hemisphere (n + 1) s ⊆ crossSphere (n + 2) := fun x hx => hx.1
  have hwH : w ∈ hemisphere (n + 1) s := ⟨hw, hsw.le⟩
  -- `w` is not on the boundary of the hemisphere
  have hwb : w ∉ plBoundary (n + 1) (hemisphere (n + 1) s) := by
    intro hb
    set x := Ψ.toHomeomorph.symm ⟨w, hwH⟩
    have hx : (Ψ.toHomeomorph x : Fin (n + 2) → ℝ) = w := by simp [x]
    have h1 := (Ψ.mapsPair_crossSphere_plBoundary x).1 (by rw [hx]; exact hb)
    have h2 := (hΨ x).2 h1
    rw [hx] at h2
    exact hw0 h2.2
  have hwb' : w ∉ plManifoldBoundary n (hemisphere (n + 1) s) := by
    rw [hHball.plManifoldBoundary_eq]; exact hwb
  rintro ⟨-, L, hN, hL⟩
  have hε : 0 < |w 0| := abs_pos.2 hw0
  obtain ⟨L', hN', ⟨eL⟩, hsub⟩ := hN.exists_shrink hε
  apply hwb'
  refine ⟨hwH, L', ⟨hN'.1, hN'.2.1, hN'.2.2.1, fun x hx => ?_,
    nhdsWithin_mono w hHS hN'.2.2.2.2⟩, hL.of_plEquiv eL⟩
  refine ⟨hN'.2.2.2.1 hx, ?_⟩
  have hxw := hsub hx
  rw [mem_ball, dist_eq_norm] at hxw
  have h0 : |x 0 - w 0| < |w 0| := by
    have := (norm_le_pi_norm (x - w) 0).trans_lt hxw
    simpa [Real.norm_eq_abs] using this
  show 0 ≤ s * x 0
  rw [hsdef]
  split_ifs with h
  · rw [abs_of_pos h] at h0
    have := (abs_lt.1 h0).1
    linarith
  · have hneg : w 0 < 0 := lt_of_le_of_ne (not_lt.1 h) hw0
    rw [abs_of_neg hneg] at h0
    have := (abs_lt.1 h0).2
    linarith

/-- The coordinate swap `x ↦ x ∘ swap 0 i`, as a PL self-homeomorphism of the model sphere. -/
theorem exists_plEquiv_crossSphere_swap (i : Fin (n + 2)) :
    ∃ P : PLEquiv (crossSphere (n + 2)) (crossSphere (n + 2)),
      ∀ x : crossSphere (n + 2), (P.toHomeomorph x : Fin (n + 2) → ℝ) =
        fun j => (x : Fin (n + 2) → ℝ) (Equiv.swap 0 i j) := by
  let σ := Equiv.swap (0 : Fin (n + 2)) i
  let A : (Fin (n + 2) → ℝ) →ᴬ[ℝ] (Fin (n + 2) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap.toContinuousLinearMap.toContinuousAffineMap
  have hA : ∀ x, A x = fun j => x (σ j) := fun x => rfl
  have hl1 : ∀ x, l1Norm (A x) = l1Norm x := fun x => by
    rw [hA, l1Norm, l1Norm]
    exact Equiv.sum_comp σ (fun j => |x j|)
  have hAA : ∀ x, A (A x) = x := fun x => by
    funext j; simp [hA, σ, Equiv.swap_apply_self]
  have himg : A '' crossSphere (n + 2) = crossSphere (n + 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_crossSphere, hl1]; exact hx
    · intro hy
      exact ⟨A y, by rw [mem_crossSphere, hl1]; exact hy, hAA y⟩
  have hinj : Function.Injective A := fun x y h => by
    have := congrArg A h
    rwa [hAA, hAA] at this
  refine ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_crossSphere (n + 1))
    (isPLOn_continuousAffineMap A _) hinj.injOn himg, fun x => ?_⟩
  rw [PLEquiv.ofInjOn'_apply]
  rfl

/-- **The model sphere has empty boundary in the cone sense.** -/
theorem plManifoldBoundary_crossSphere : plManifoldBoundary n (crossSphere (n + 2)) = ∅ := by
  have hM : IsPLManifold (n + 1) (crossSphere (n + 2)) := (isPLSphere_crossSphere (n + 1)).isPLManifold
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have hzS : z ∈ crossSphere (n + 2) := hz.1
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    have : l1Norm z = 0 := by simp [l1Norm, h]
    rw [mem_crossSphere] at hzS
    linarith
  obtain ⟨P, hP⟩ := exists_plEquiv_crossSphere_swap (n := n) i
  have h1 := (P.mem_plManifoldBoundary_iff hM ⟨z, hzS⟩).2 hz
  rw [hP] at h1
  refine notMem_plManifoldBoundary_crossSphere_of ?_ ?_ h1
  · have := (P.toHomeomorph ⟨z, hzS⟩).2
    rwa [hP] at this
  · simpa [Equiv.swap_apply_left] using hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A PL sphere has empty boundary in the cone sense.** -/
theorem IsPLSphere.plManifoldBoundary_eq_empty {S : Set E} (hS : IsPLSphere (n + 1) S) :
    plManifoldBoundary n S = ∅ := by
  obtain ⟨c⟩ := isPLSphere_crossSphere (n + 1)
  obtain ⟨eS⟩ := hS
  set e : PLEquiv (crossSphere (n + 2)) S := c.symm.trans eS
  have hM : IsPLManifold (n + 1) (crossSphere (n + 2)) := (isPLSphere_crossSphere (n + 1)).isPLManifold
  refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
  set z := e.toHomeomorph.symm ⟨v, hv.1⟩
  have hvz : (e.toHomeomorph z : E) = v := by simp [z]
  have := (e.mem_plManifoldBoundary_iff hM z).1 (hvz ▸ hv)
  rw [plManifoldBoundary_crossSphere] at this
  exact this

end Spheres

/-- **`BoundaryStmt` holds**. -/
theorem boundaryStmt : BoundaryStmt := fun _ _ _ _ _ =>
  ⟨fun _ hB => hB.plManifoldBoundary_eq, fun _ hS => hS.plManifoldBoundary_eq_empty⟩

/-- **B3 for sphere pairs** (`LocallyFlatSphereStmt n`) from `S_{n−1}` alone. -/
theorem locallyFlatSphereStmt {n : ℕ} (hS : UnknotSphereStmt (n - 1)) : LocallyFlatSphereStmt n :=
  locallyFlatSphereStmt_of_boundary boundaryStmt hS

/-- **B3 for sphere pairs at `n = 0`**, with no hypothesis (the input of `S₀`). -/
theorem locallyFlatSphereStmt_zero : LocallyFlatSphereStmt 0 := by
  intro q hq E _ _ _ S T h
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact isLocallyFlatPair_sphere_zero (smallConeNbhdSphereStmt_of boundaryStmt) h

/-- **`S₀`** from the complement of a ball in a sphere alone. -/
theorem unknotSphereStmt_zero' (hBC : BallComplementStmt) : UnknotSphereStmt 0 :=
  unknotSphereStmt_zero locallyFlatSphereStmt_zero hBC

end TopComb
