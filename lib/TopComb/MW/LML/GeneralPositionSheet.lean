module

public import TopComb.MW.LML.GeneralPosition
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# Spanning balls inside the embedded moving sheet

General position is applied in the parameter cube of the moving sheet. Its PL
inverse preserves the dimension bound on the trace of the obstacles, even when
the obstacles have larger ambient dimension.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A sphere in the interior of a PL embedded cube bounds a PL ball there
whose contact with the obstacle is exactly the prescribed boundary trace. -/
theorem exists_spanningBall_in_sheet {n k : ℕ} {f : (Fin n → ℝ) → E}
    (hf : TauCeti.IsPiecewiseAffineOn f (Cube n)) (hfi : InjOn f (Cube n))
    {S Y : Set E} {j b : ℤ} (hS : IsPLSphere k S) (hSd : DimLE S j)
    (hSi : S ⊆ f '' ball 0 1) (hY : DimLE (Y ∩ f '' ball 0 1) b)
    (hsec : 2 * j + 1 < n) (hjoin : j + b + 1 < n) :
    ∃ B : Set E, IsPLBallE (k + 1) B ∧ plBoundary (k + 1) B = S ∧
      B ⊆ f '' ball 0 1 ∧ B ∩ Y = S ∩ Y := by
  classical
  have hcube := (isPLBall_closedBall n).some.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  let e := PLEquiv.ofInjOn hcube hf.isPLOn hfi
  obtain ⟨g, hg, hge⟩ := e.exists_isPLOn_invFun
  have hgf (x) (hx : x ∈ Cube n) : g (f x) = x := by
    rw [hge ⟨f x, mem_image_of_mem f hx⟩]
    exact congrArg Subtype.val (e.toHomeomorph.symm_apply_apply ⟨x, hx⟩)
  have hfg (y) (hy : y ∈ f '' Cube n) : f (g y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf x hx]
  have hgi : InjOn g (f '' Cube n) := fun x hx y hy he => by rw [← hfg x hx, he, hfg y hy]
  have hsub : f '' ball 0 1 ⊆ f '' Cube n := image_mono ball_subset_closedBall
  have hSc := hS.some.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  have hSp := hS.of_plEquiv (PLEquiv.ofInjOn hSc (hg.mono (hSi.trans hsub)) (hgi.mono (hSi.trans hsub)))
  have hp := hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_closedBall 0 1).image_of_continuousOn hf.continuousOn)
  have hdS := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hp (hSi.trans hsub) hSd
  have hdY := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hp (inter_subset_right.trans hsub) hY
  have hSV : g '' S ⊆ ball 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hSi hy
    rwa [hgf x (ball_subset_closedBall hx)]
  obtain ⟨P, hP, hbd, hPV, hPY⟩ := exists_spanningBall hSp hdS hdY
    (by rwa [Module.finrank_fin_fun]) (by rwa [Module.finrank_fin_fun]) isOpen_ball
    (nonempty_ball.2 one_pos) (convex_ball 0 1) hSV
  have hPc := hP.some.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hPcub : P ⊆ Cube n := hPV.trans ball_subset_closedBall
  let φ := PLEquiv.ofInjOn hPc (hf.isPLOn.mono hPcub) (hfi.mono hPcub)
  have hbd' : plBoundary (k + 1) (f '' P) = S := by
    rw [φ.plBoundary_target hP, hbd]
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, he⟩, rfl⟩
      change f (x : Fin n → ℝ) ∈ S
      rwa [← he, hfg z (hsub (hSi hz))]
    · intro hy
      have hgS : g y ∈ g '' S := mem_image_of_mem g hy
      have hgP := plBoundary_subset _ _ (hbd.symm ▸ hgS)
      exact ⟨⟨g y, hgP⟩, hgS, (hfg y (hsub (hSi hy))).symm⟩
  refine ⟨f '' P, hP.of_plEquiv φ, hbd', image_mono hPV, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hyY⟩
    have hyV : f x ∈ f '' ball 0 1 := mem_image_of_mem _ (hPV hx)
    have hxg : x ∈ g '' (Y ∩ f '' ball 0 1) := ⟨f x, ⟨hyY, hyV⟩, hgf x (hPcub hx)⟩
    obtain ⟨⟨z, hz, he⟩, -⟩ := hPY ▸ (show x ∈ P ∩ g '' (Y ∩ f '' ball 0 1) from ⟨hx, hxg⟩)
    exact ⟨by rwa [← he, hfg z (hsub (hSi hz))], hyY⟩
  · intro y hy
    exact ⟨plBoundary_subset _ _ (hbd'.symm ▸ hy.1), hy.2⟩

section Slices

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The straight strip from a core sphere up to its translate in direction `v`. -/
def coreStrip (S : Set E) (v : F) : Set (E × F) :=
  {p | p.1 ∈ S ∧ ∃ t ∈ Icc (0 : ℝ) 1, p.2 = t • v}

omit [FiniteDimensional ℝ F] in
private theorem dimLE_slice {S : Set E} {b : ℤ} (hS : DimLE S b) (v : F) :
    DimLE (S ×ˢ {v}) b := by
  apply (hS.image ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E v))).mono _ le_rfl
  rintro ⟨x, y⟩ ⟨hx, rfl⟩
  exact ⟨x, hx, rfl⟩

private theorem isPLSphere_slice {m : ℕ} {S : Set E} (hS : IsPLSphere m S) (v : F) :
    IsPLSphere m (S ×ˢ {v}) := by
  let f : E → E × F := fun x => (x, v)
  have hPL : TauCeti.IsPLOn f S := (TauCeti.isPLOn_id S).prodMk (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E v) S)
  apply hS.of_plEquiv (PLEquiv.ofInjOn' (hS.some.isCompactPolyhedron
    (isCompactPolyhedron_frontier_unitCube _)) hPL (fun _ _ _ _ h => congrArg Prod.fst h) ?_)
  ext ⟨x, y⟩
  constructor
  · rintro ⟨x', hx, h⟩
    cases h
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private theorem dimLE_coreStrip {S : Set E} {b : ℤ} (hS : DimLE S b) (v : F) :
    DimLE (coreStrip S v) (b + b + 1) := by
  apply (PushOffK.dimLE_lineSet (dimLE_slice hS (0 : F)) (dimLE_slice hS v)).mono _ le_rfl
  rintro ⟨p, y⟩ ⟨hp, t, ht, rfl⟩
  have h := PushOffK.mem_lineSet (mk_mem_prod hp (mem_singleton (0 : F)))
    (mk_mem_prod hp (mem_singleton v)) t
  have he : (1 - t) • (p, (0 : F)) + t • (p, v) = (p, t • v) := by
    apply Prod.ext
    · change (1 - t) • p + t • p = p
      rw [← add_smul, sub_add_cancel, one_smul]
    · change (1 - t) • (0 : F) + t • v = t • v
      simp
  rwa [he] at h

end Slices

/-- Properness identifies the interior of the moving sheet by either parameter
cube or ambient cube coordinates. -/
theorem mem_openSheet_iff {d ni nr k : ℕ} (D : LinearFrame.SurgeryData d ni nr k)
    {z : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)} :
    z ∈ D.fi '' ball 0 1 ↔ z ∈ D.fi '' Cube ni ∧ z ∈ ball 0 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hc := ball_subset_closedBall hx
    refine ⟨⟨x, hc, rfl⟩, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (D.fi_maps hc)) ?_)⟩
    intro he
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 ((D.fi_proper x hc).1 (mem_sphere_zero_iff_norm.2 he)))
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    refine ⟨x, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx) ?_), rfl⟩
    intro he
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 ((D.fi_proper x hx).2 (mem_sphere_zero_iff_norm.2 he)))

/-- The raised core bounds a disk in the moving sheet before the scale of the
cut is chosen. The disk misses the zero section and every other sheet, and
meets the entire prescribed strip exactly in the raised core. -/
theorem exists_raisedMovingDisk {d ni nr k : ℕ} (D : LinearFrame.SurgeryData d ni nr k)
    (hm : 2 * k + 3 ≤ ni + nr - d) {v : Fin (d - nr) → ℝ}
    (hv : v ∈ D.U) (hvball : v ∈ ball 0 1) (hv0 : v ≠ 0) :
    let S := D.u '' CubeBd (k + 1)
    ∃ B : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)), IsPLBallE (k + 1) B ∧
      plBoundary (k + 1) B = S ×ˢ {v} ∧ B ⊆ D.fi '' ball 0 1 ∧
      Disjoint B D.others ∧ (0 : Fin (d - nr) → ℝ) ∉ Prod.snd '' B ∧
      B ∩ coreStrip S v = S ×ˢ {v} := by
  let S := D.u '' CubeBd (k + 1)
  let R := S ×ˢ {v}
  let Z := D.M ×ˢ ({0} : Set (Fin (d - nr) → ℝ))
  let Y := D.others ∪ Z ∪ coreStrip S v
  have hwi := D.whitney_i
  have hwr := D.whitney_r
  have hkw := D.k_le
  have hS : IsPLSphere k S := (isPLSphere_sphere k).of_plEquiv
    (PLEquiv.ofInjOn ((plEquivCubeFrontierSphere (k + 1)).isCompactPolyhedron
      (isCompactPolyhedron_frontier_unitCube _)) D.u_pl.isPLOn D.u_inj)
  have hSd := L4.CutDown.dimLE_image' D.u_pl
  have hR : R ⊆ D.fi '' ball 0 1 := by
    rintro ⟨p, y⟩ ⟨⟨x, hx, rfl⟩, rfl⟩
    have hp := D.u_mem hx
    exact (mem_openSheet_iff D).2 ⟨(D.vert _ (D.M_sub hp.1) _ hv).2 hp.1,
      mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hp.2) (mem_ball_zero_iff.1 hvball))⟩
  have hYd : DimLE (Y ∩ D.fi '' ball 0 1) ((ni : ℤ) - k - 3) := by
    have hz := dimLE_slice (dimLE_surgeryManifold D) (0 : Fin (d - nr) → ℝ)
    have ht := dimLE_coreStrip hSd v
    apply ((D.others_i.union (hz.mono subset_rfl (by omega))).union (ht.mono subset_rfl (by omega))).mono _ le_rfl
    rintro p ⟨(ho | hz) | ht, hi⟩
    · have hp := (mem_openSheet_iff D).1 hi
      exact Or.inl (Or.inl ⟨⟨ho, hp.1⟩, hp.2⟩)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr ht
  have hRT : R ⊆ coreStrip S v := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    exact ⟨hx, 1, ⟨zero_le_one, le_rfl⟩, (one_smul ℝ _).symm⟩
  obtain ⟨B, hB, hbd, hBi, hBY⟩ := exists_spanningBall_in_sheet D.fi_pl D.fi_inj
    (isPLSphere_slice hS v) (dimLE_slice hSd v) hR hYd (by omega) (by omega)
  have he : B ∩ Y = R := hBY.trans (inter_eq_left.2 (hRT.trans subset_union_right))
  refine ⟨B, hB, hbd, hBi, disjoint_left.2 ?_, ?_, Subset.antisymm ?_ ?_⟩
  · intro p hp ho
    have hpR : p ∈ R := he ▸ (show p ∈ B ∩ Y from ⟨hp, Or.inl (Or.inl ho)⟩)
    rcases p with ⟨p, y⟩
    obtain ⟨⟨x, hx, rfl⟩, rfl⟩ := hpR
    exact D.not_mem_others_of_slab (D.M_sub (D.u_mem hx).1) hv
      (disjoint_left.1 D.u_Ξ ⟨x, hx, rfl⟩) ho
  · rintro ⟨⟨p, y⟩, hp, rfl⟩
    have hi := (mem_openSheet_iff D).1 (hBi hp)
    have hpi : p ∈ Cube nr := ball_subset_closedBall (mem_ball_zero_iff.2
      ((le_max_left _ _).trans_lt (mem_ball_zero_iff.1 hi.2)))
    have hM := (D.vert p hpi 0 (mem_of_mem_nhds D.U_nhds)).1 hi.1
    have hR' : (p, 0) ∈ R := he ▸ (show (p, 0) ∈ B ∩ Y from ⟨hp, Or.inl (Or.inr ⟨hM, rfl⟩)⟩)
    exact hv0 (mem_singleton_iff.1 hR'.2).symm
  · intro p hp
    change p ∈ R
    rw [← he]
    exact ⟨hp.1, Or.inr hp.2⟩
  · intro p hp
    exact ⟨plBoundary_subset _ _ (hbd.symm ▸ hp), hRT hp⟩

end TopComb.MW.LML
