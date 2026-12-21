module

public import TopComb.HW.SBMoveBall
public import TopComb.HW.GlobalMove

@[expose] public section

/-!
# Step B by the single ball: the move

The move of the single-ball proof of Step B.

* `BallMoveStmt`, `ballMoveStmt_of`: **the move.** For proper ball pairs `(D, D_P)`, `(D, D_Q)`
  in the range of Lemma 4 whose boundary spheres meet in a collapsible set `A`, there is an
  injective PL map `H` of `ℝ^d`, the identity off `D \ ∂D` and mapping `D` into `D`, with
  `H(D_P) ∩ D_Q = A`. By relative unknotting of proper balls rel the whole boundary
  (`exists_cubeMove`, from `exists_relUnknot_cube`), in a cube chart of `D`, the inclusion of
  `D_P` is carried to the embedding of Lemma 4 (`exists_ballFill`). The intersection test is
  between `H(D_P)` and the stationary `D_Q`. `FillEmbStmt` (Lemma 4 in the cube model) is the
  hypothesis.
* `isPiecewiseAffineOn_of_eq_id`: a map piecewise affine on `Y ∩ D` and the identity on the
  points of a compact polyhedron `Y` outside the interior of `D` is piecewise affine on `Y`
  (a triangulation of `Y` with `Y ∩ D` a subcomplex: a simplex meeting `int D` lies in `D`).
-/

noncomputable section

open Set Metric Filter Topology Geometry

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

/-! ### Gluing with the identity -/

/-- **Gluing with the identity.** Let `Y` and `Y ∩ D` be compact polyhedra. A map piecewise affine
on `Y ∩ D` that is the identity at the points of `Y` outside the interior of `D` is piecewise
affine on `Y`. -/
theorem isPiecewiseAffineOn_of_eq_id {d : ℕ} {Y D : Set (Fin d → ℝ)}
    {H : (Fin d → ℝ) → Fin d → ℝ} (hY : IsCompactPolyhedron Y)
    (hYD : IsCompactPolyhedron (Y ∩ D)) (hH : TauCeti.IsPiecewiseAffineOn H (Y ∩ D))
    (hid : ∀ y ∈ Y, y ∉ interior D → H y = y) : TauCeti.IsPiecewiseAffineOn H Y := by
  classical
  obtain ⟨T, hT, hsub, -⟩ := TopComb.triangFullFamily d Y {Y ∩ D} ∅ (finite_singleton _)
    (empty_subset _) hY (by rintro X rfl; exact ⟨hYD, inter_subset_left⟩)
  obtain ⟨J, hJT, hJ⟩ := hsub (Y ∩ D) rfl
  have hsY : ∀ s ∈ T.faces, convexHull ℝ (s : Set (Fin d → ℝ)) ⊆ Y := fun s hs =>
    hT.2 ▸ T.convexHull_subset_space hs
  -- a simplex meeting the interior of `D` lies in `D`
  have key : ∀ s ∈ T.faces, (∃ x ∈ convexHull ℝ (s : Set (Fin d → ℝ)), x ∈ interior D) →
      convexHull ℝ (s : Set (Fin d → ℝ)) ⊆ Y ∩ D := by
    rintro s hs ⟨x, hxs, hxD⟩
    obtain ⟨w, hw⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) ⟨x, hxs⟩
    have hseg := Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ (s : Set (Fin d → ℝ))) hw (subset_intrinsicClosure hxs)
    have hcont : Continuous fun θ : ℝ => (1 - θ) • w + θ • x := by fun_prop
    have hev : ∀ᶠ θ in 𝓝 (1 : ℝ), (1 - θ) • w + θ • x ∈ interior D := by
      have := hcont.tendsto 1
      simp only [sub_self, zero_smul, one_smul, zero_add] at this
      exact this (isOpen_interior.mem_nhds hxD)
    obtain ⟨θ, hθ, hθ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    have hz : (1 - θ) • w + θ • x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin d → ℝ))) :=
      hseg ⟨1 - θ, θ, by linarith [hθ1.2], hθ1.1, by ring, rfl⟩
    have hzJ : (1 - θ) • w + θ • x ∈ J.space := by
      rw [hJ.2]
      exact ⟨hsY s hs (intrinsicInterior_subset hz), interior_subset hθ⟩
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.1 hzJ
    obtain ⟨t', ht', -, hzt'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior ht hzt
    have heq : t' = s := SimplicialComplex.eq_of_mem_intrinsicInterior (hJT ht') hs hzt' hz
    subst heq
    exact hJ.2 ▸ J.convexHull_subset_space ht'
  have hpiece : ∀ s : T.faces, TauCeti.IsPiecewiseAffineOn H
      (convexHull ℝ ((s : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
    rintro ⟨s, hs⟩
    by_cases hx : ∃ x ∈ convexHull ℝ (s : Set (Fin d → ℝ)), x ∈ interior D
    · exact hH.mono (key s hs hx)
    · push Not at hx
      exact (isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ)) _).congr fun y hy => by
        rw [AffineMap.id_apply]
        exact hid y (hsY s hs hy) (hx y hy)
  have : Finite T.faces := hT.1.to_subtype
  refine (isPiecewiseAffineOn_iUnion (fun s : T.faces =>
    (T.indep s.2).isConvexPolyhedron_convexHull) hpiece).mono fun y hy => ?_
  rw [← hT.2] at hy
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
  exact mem_iUnion.2 ⟨⟨s, hs⟩, hys⟩

/-! ### The move -/

/-- **The move**. Let `(D, D_P)` and `(D, D_Q)` be proper ball pairs of
dimensions `(d, p)` and `(d, q)` in the range of Lemma 4, whose boundary spheres meet in a
collapsible set `A`. Then there is an injective PL map `H` of `ℝ^d`, the identity off
`D \ ∂D`, mapping `D` into `D`, such that `H(D_P)` meets `D_Q` exactly in `A`. -/
def BallMoveStmt : Prop :=
  ∀ (p q d : ℕ) (D DP DQ A : Set (Fin d → ℝ)), 1 ≤ p → 1 ≤ q → p + 3 ≤ d → q + 3 ≤ d →
    3 * p + 3 ≤ 2 * d → 2 * p + q + 3 ≤ 2 * d →
    IsProperBallPair d p D DP → IsProperBallPair d q D DQ →
    plBoundary p DP ∩ plBoundary q DQ = A → (∃ a ∈ A, Collapses A {a}) →
    ∃ H : (Fin d → ℝ) → Fin d → ℝ, TauCeti.IsPLOn H univ ∧ Function.Injective H ∧
      (∀ y, y ∉ D \ plBoundary d D → H y = y) ∧ MapsTo H D D ∧ H '' DP ∩ DQ = A

/-- **The move from Lemma 4 in the cube model**: relative unknotting rel the whole boundary in a
cube chart of `D` carries the inclusion of `D_P` to the embedding of `exists_ballFill`. -/
theorem ballMoveStmt_of (hFE : FillEmbStmt) : BallMoveStmt := by
  classical
  intro p q d D DP DQ A hp _ hpd hqd h3 hpq hP hQ hA hcol
  obtain ⟨e, he, hei, hem, hefix, heB, heQ⟩ :=
    exists_ballFill hFE hp hpd hqd h3 hpq hP hQ hA hcol
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hΨm, hΨ'm, hΨl, hΨr, -, hΨB⟩ := exists_wDiskChart hqd hQ
  obtain ⟨ι, κ, hι, -, hιm, hκm, hκι, hικ, hιB⟩ := exists_cubeChart hP.1.2.1
  have hDPD : DP ⊆ D := hP.1.2.2
  have hDc : IsCompactPolyhedron D := hP.1.1.isCompactPolyhedron'
  have hbdP : ∀ x ∈ DP, x ∈ plBoundary d D ↔ x ∈ plBoundary p DP := fun x hx => by
    rw [← hP.2]; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  -- the two proper embeddings of the cube
  set φ : (Fin p → ℝ) → Fin d → ℝ := Ψ ∘ ι with hφdef
  set ψ : (Fin p → ℝ) → Fin d → ℝ := Ψ ∘ e ∘ ι with hψdef
  have hφpl : TauCeti.IsPLOn φ (Cube p) := hΨ.comp hι fun u hu => hDPD (hιm hu)
  have hψpl : TauCeti.IsPLOn ψ (Cube p) :=
    hΨ.comp (he.comp hι fun u hu => hιm hu) fun u hu => hem (hιm hu)
  have hφ : MW.R2.IsProperMap φ := ⟨hφpl.continuousOn, fun u hu => hΨm (hDPD (hιm hu)),
    fun u hu => by
      show Ψ (ι u) ∈ CubeBd d ↔ u ∈ CubeBd p
      rw [hΨB _ (hDPD (hιm hu)), hbdP _ (hιm hu), hιB u hu]⟩
  have hψ : MW.R2.IsProperMap ψ := ⟨hψpl.continuousOn, fun u hu => hΨm (hem (hιm hu)),
    fun u hu => by
      show Ψ (e (ι u)) ∈ CubeBd d ↔ u ∈ CubeBd p
      rw [hΨB _ (hem (hιm hu)), heB _ (hιm hu), hιB u hu]⟩
  have hφi : InjOn φ (Cube p) := hΨl.injOn.comp hκι.injOn fun u hu => hDPD (hιm hu)
  have hψi : InjOn ψ (Cube p) :=
    hΨl.injOn.comp (hei.comp hκι.injOn hιm) fun u hu => hem (hιm hu)
  have hb : EqOn φ ψ (sphere 0 1) := fun u hu => by
    show Ψ (ι u) = Ψ (e (ι u))
    rw [hefix _ ((hιB u (sphere_subset_closedBall hu)).2 hu)]
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_cubeMove hp hpd hφ hψ
    (hφpl.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _))
    (hψpl.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _)) hφi hψi hb
  -- the move in `D`
  set G : (Fin d → ℝ) → Fin d → ℝ := Ψ' ∘ Φ ∘ Ψ with hGdef
  have hGm : MapsTo G D D := fun y hy => hΨ'm (hΦ.mapsTo (hΨm hy))
  have hGi : InjOn G D :=
    hΨr.injOn.comp (hΦ.injOn.comp hΨl.injOn hΨm) fun y hy => hΦ.mapsTo (hΨm hy)
  have hGfix : ∀ y ∈ plBoundary d D, G y = y := fun y hy => by
    have hyD : y ∈ D := by
      have := (plBoundary_eq_frontier hP.1.1 hDc.isCompact.isClosed) ▸ hy
      exact hDc.isCompact.isClosed.frontier_subset this
    show Ψ' (Φ (Ψ y)) = y
    rw [hΦ.fix _ ((hΨB y hyD).2 hy), hΨl hyD]
  have hGpl : TauCeti.IsPLOn G D :=
    hΨ'.comp (hΦ.pl.isPLOn.comp hΨ fun y hy => hΨm hy) fun y hy => hΦ.mapsTo (hΨm hy)
  set H : (Fin d → ℝ) → Fin d → ℝ := fun y => if y ∈ D then G y else y with hHdef
  have hHD : ∀ y ∈ D, H y = G y := fun y hy => by rw [hHdef]; simp [hy]
  have hHo : ∀ y, y ∉ D → H y = y := fun y hy => by rw [hHdef]; simp [hy]
  have hHfix : ∀ y, y ∉ D \ plBoundary d D → H y = y := fun y hy => by
    by_cases hyD : y ∈ D
    · rw [hHD y hyD, hGfix y (by by_contra h; exact hy ⟨hyD, h⟩)]
    · exact hHo y hyD
  -- `H` agrees with `e` on `D_P`
  have hHe : EqOn H e DP := fun x hx => by
    rw [hHD x (hDPD hx)]
    have h1 : Φ (Ψ (ι (κ x))) = Ψ (e (ι (κ x))) := hΦφ _ (hκm hx)
    rw [hικ hx] at h1
    show Ψ' (Φ (Ψ x)) = e x
    rw [h1, hΨl (hem hx)]
  have hDcl : IsClosed D := hDc.isCompact.isClosed
  have hHpl : TauCeti.IsPLOn H univ := by
    refine TauCeti.isPLOn_iff.2 fun x _ => ?_
    have hr : (0 : ℝ) < ‖x‖ + 1 := by positivity
    refine ⟨closedBall 0 (‖x‖ + 1), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
        ball_subset_closedBall), ?_⟩
    refine isPiecewiseAffineOn_of_eq_id (isCompactPolyhedron_closedBall_of_pos hr)
      ((isCompactPolyhedron_closedBall_of_pos hr).inter hDc)
      (((hGpl.isPiecewiseAffineOn_of_isCompact hDc.isCompact).mono inter_subset_right).congr
        fun y hy => hHD y hy.2) fun y _ hy => ?_
    by_cases hyD : y ∈ D
    · have hyb : y ∈ plBoundary d D := by
        rw [plBoundary_eq_frontier hP.1.1 hDcl, hDcl.frontier_eq]
        exact ⟨hyD, hy⟩
      rw [hHD y hyD, hGfix y hyb]
    · exact hHo y hyD
  refine ⟨H, hHpl, fun y y' hyy' => ?_, hHfix, fun y hy => by rw [hHD y hy]; exact hGm hy,
    by rw [hHe.image_eq]; exact heQ⟩
  by_cases hy : y ∈ D <;> by_cases hy' : y' ∈ D
  · rw [hHD y hy, hHD y' hy'] at hyy'
    exact hGi hy hy' hyy'
  · rw [hHD y hy, hHo y' hy'] at hyy'
    exact absurd (hyy' ▸ hGm hy) hy'
  · rw [hHo y hy, hHD y' hy'] at hyy'
    exact absurd (hyy' ▸ hGm hy') hy
  · rwa [hHo y hy, hHo y' hy'] at hyy'

end TopComb.HW
