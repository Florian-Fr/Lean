module

public import TopComb.MW.GenPos.PushOffK.Coord
public import TopComb.MW.LinearFrame.SurgeryData
public import TopComb.MW.PLB.CutDown.Dim
public import TopComb.PLMfd.Absorb
public import TopComb.Unknot.ConeTrick
public import TopComb.Unknot.CubeBridge
public import TopComb.PLTop.DiskCone

@[expose] public section

/-!
# A spanning disk in the fixed sheet of the relative local model

The core sphere lies in the intersection manifold `M`. To span it inside the fixed
sheet, choose the apex of a cone off the secants of the sphere and off the lines
joining the sphere to either `M` or the obstacle. The open cone then avoids both
sets even arbitrarily close to the prescribed boundary. This gives the disk of
the fixed-sheet construction.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An apex off the secants of a set sees its cone injectively. -/
theorem isConeInjective_of_notMem_secants {S : Set E} {a : E}
    (ha : a ∉ PushOffK.lineSet S S) : IsConeInjective a S := by
  apply isConeInjective_of_le_one
  · intro h
    exact ha (by simpa using PushOffK.mem_lineSet (A := S) (B := S) h h (0 : ℝ))
  · intro y hy z hz c _ he
    by_contra! hlt
    apply ha
    simp only [PushOffK.lineSet, mem_iUnion]
    refine ⟨y, hy, z, hz, TopComb.mem_of_lineMap_mem (a := a) (z := y) hlt.ne' ?_ ?_⟩
    · exact subset_affineSpan ℝ _ (by simp)
    · rw [AffineMap.lineMap_apply_module, add_comm, ← he]
      exact subset_affineSpan ℝ _ (by simp)

/-- A generic apex in any prescribed open set sees the base injectively and
adds no contact with the obstacle on any half-open generating segment. -/
theorem exists_relativeConeApex {S Y W : Set E} {j b : ℤ} (hS : DimLE S j) (hY : DimLE Y b)
    (hsec : 2 * j + 1 < finrank ℝ E) (hjoin : j + b + 1 < finrank ℝ E)
    (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ a ∈ W, IsConeInjective a S ∧
      ∀ y ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, t • y + (1 - t) • a ∉ Y := by
  have hss := (PushOffK.dimLE_lineSet hS hS).eventually_genericFilter_not_mem (by linarith)
  have hsy := (PushOffK.dimLE_lineSet hS hY).eventually_genericFilter_not_mem hjoin
  obtain ⟨a, ha, hi, hy⟩ := genericFilter.exists_mem hW hWne (hss.and hsy)
  exact ⟨a, ha, isConeInjective_of_notMem_secants hi, fun y hys t ht hz =>
    hy (PushOffK.mem_lineSet_of_cone hys hz ht.2 rfl)⟩

/-- In a convex open set a sufficiently low-dimensional PL sphere bounds an
embedded PL ball whose intersection with a thin set is exactly its boundary
trace. The boundary may lie partially or wholly in the thin set. -/
theorem exists_spanningBall {k : ℕ} {S Y V : Set E} {j b : ℤ} (hS : IsPLSphere k S)
    (hSd : DimLE S j) (hY : DimLE Y b) (hsec : 2 * j + 1 < finrank ℝ E)
    (hjoin : j + b + 1 < finrank ℝ E) (hV : IsOpen V) (hVne : V.Nonempty)
    (hc : Convex ℝ V) (hSV : S ⊆ V) :
    ∃ B : Set E, IsPLBallE (k + 1) B ∧ plBoundary (k + 1) B = S ∧
      B ⊆ V ∧ B ∩ Y = S ∩ Y := by
  obtain ⟨a, haV, hi, hfree⟩ := exists_relativeConeApex hSd hY hsec hjoin hV hVne
  refine ⟨coneSet a S, hS.isPLBall_coneSet hi, plBoundary_coneSet hS hi, ?_, ?_⟩
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    exact hc (hSV hy) haV ht.1 (sub_nonneg.2 ht.2) (by ring)
  · ext z
    constructor
    · rintro ⟨⟨y, hy, t, ht, he⟩, hzY⟩
      refine ⟨?_, hzY⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht'
      · simpa [he] using hy
      · exact False.elim (hfree y hy t ⟨ht.1, ht'⟩ (he ▸ hzY))
    · rintro ⟨hzS, hzY⟩
      exact ⟨⟨z, hzS, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩, hzY⟩

/-- Exact verticality cuts the dimension of the intersection manifold down by
all the transverse directions. -/
theorem dimLE_surgeryManifold {d ni nr k : ℕ} (D : LinearFrame.SurgeryData d ni nr k) :
    DimLE D.M ((ni : ℤ) - ↑(d - nr)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 D.U_nhds
  have hslab : D.M ×ˢ ball (0 : Fin (d - nr) → ℝ) δ ⊆ D.fi '' Cube ni := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact (D.vert x (D.M_sub hx) t (hδU ht)).2 hx
  have hMd := L4.CutDown.dimLE_of_prod_subset isOpen_ball (nonempty_ball.2 hδ)
    ((L4.CutDown.dimLE_image' D.fi_pl).mono hslab le_rfl)
  simpa only [Module.finrank_fin_fun] using hMd

/-- **The fixed-sheet disk of LML.** The ball spans the original core sphere,
meets the intersection manifold exactly on that sphere, and misses the obstacle.
The extra comparison of the two normal ranks in `LMLInput` is unused here. -/
theorem exists_fixedSheetDisk {d ni nr k : ℕ} (D : LinearFrame.SurgeryData d ni nr k)
    (hm : 2 * k + 3 ≤ ni + nr - d) :
    ∃ B : Set (Fin nr → ℝ), IsPLBallE (k + 1) B ∧
      plBoundary (k + 1) B = D.u '' CubeBd (k + 1) ∧ B ⊆ ball 0 1 ∧
      B ∩ D.M = D.u '' CubeBd (k + 1) ∧
      Disjoint ((fun x => (x, (0 : Fin (d - nr) → ℝ))) '' B) D.Ξ := by
  let S := D.u '' CubeBd (k + 1)
  let Z : Set (Fin nr → ℝ) := {x | (x, (0 : Fin (d - nr) → ℝ)) ∈ D.Ξ}
  have hS : IsPLSphere k S := (isPLSphere_sphere k).of_plEquiv
    (PLEquiv.ofInjOn
      ((plEquivCubeFrontierSphere (k + 1)).isCompactPolyhedron
        (isCompactPolyhedron_frontier_unitCube _)) D.u_pl.isPLOn D.u_inj)
  have hSM : S ⊆ D.M := by
    rintro _ ⟨x, hx, rfl⟩
    exact (D.u_mem hx).1
  have hSV : S ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (D.u_mem hx).2
  have hSZ : Disjoint S Z := by
    apply disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ hz
    exact disjoint_left.1 D.u_Ξ ⟨x, hx, rfl⟩ hz
  have hZd : DimLE Z ((nr : ℤ) - k - 3) :=
    (D.Ξ_dim.image (LinearMap.fst ℝ (Fin nr → ℝ) (Fin (d - nr) → ℝ)).toAffineMap).mono
      (fun x hx => ⟨(x, 0), hx, rfl⟩) le_rfl
  have hMd := dimLE_surgeryManifold D
  have hwi := D.whitney_i
  have hwr := D.whitney_r
  have hkw := D.k_le
  have hY : DimLE (D.M ∪ Z) ((nr : ℤ) - k - 3) :=
    (hMd.mono subset_rfl (by omega)).union hZd
  obtain ⟨B, hb, hbd, hbV, hBY⟩ := exists_spanningBall hS (L4.CutDown.dimLE_image' D.u_pl) hY
    (by rw [Module.finrank_fin_fun]; omega) (by rw [Module.finrank_fin_fun]; omega)
    isOpen_ball (nonempty_ball.2 one_pos) (convex_ball 0 1) hSV
  have hBS : B ∩ (D.M ∪ Z) = S := hBY.trans (inter_eq_left.2 (hSM.trans subset_union_left))
  refine ⟨B, hb, hbd, hbV, Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    change x ∈ S
    rw [← hBS]
    exact ⟨hx.1, Or.inl hx.2⟩
  · intro x hx
    exact ⟨(show x ∈ B ∩ (D.M ∪ Z) from hBS.symm ▸ hx).1, hSM hx⟩
  · apply disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ hz
    exact disjoint_left.1 hSZ (hBS ▸ (show x ∈ B ∩ (D.M ∪ Z) from ⟨hx, Or.inr hz⟩)) hz

end TopComb.MW.LML
