module

public import TopComb.MW.LML.FixedRegularWall
public import TopComb.Unknot.SublevelChart
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-! # Regular levels of a height on a PL manifold

Finitely many ball charts suffice on the compact part of the manifold in the
chosen height interval. A single finite set of exceptional heights works for
all these charts, including those cut out on previous regular levels.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology Filter TauCeti TopComb

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n m : ℕ} {M : Set (V n)} {h : V n → ℝ}

private theorem level_chart_image (P : ChartPiece n m M) {t : ℝ} {x : V n}
    (hx : x ∈ M ∩ P.Δ) (ht : h x = t)
    (chart : IsPLInteriorPoint (m-1) {z ∈ unitCube m | h (P.g z) = t} (P.h x)) :
    IsPLInteriorPoint (m-1) {z ∈ M | h z = t} x := by
  let L := {z ∈ M | h z = t}
  let L' := {z ∈ unitCube m | h (P.g z) = t}
  have near : x ∈ ball P.x P.r :=
    closedBall_subset_ball (by linarith [P.r_pos] : P.r/2 < P.r) (P.Δ_sub hx.2)
  have xb : x ∈ P.B := P.ball_sub ⟨ball_subset_closedBall near,hx.1⟩
  have xl : P.h x ∈ L' := ⟨P.h_maps xb,(congrArg h (P.gh xb)).trans ht⟩
  obtain ⟨D,sub,hD,dnear,interiorD⟩ := chart
  have xd : P.h x ∈ D := mem_of_mem_nhdsWithin xl dnear
  have dCube : D ⊆ unitCube m := fun _ hz => (sub hz).1
  let e := PLEquiv.ofInjOn hD.isCompactPolyhedron' (P.g_pl.mono dCube) (P.hg.injOn.mono dCube)
  have ez (z : D) : (e.toHomeomorph z : V n) = P.g z := rfl
  refine ⟨P.g '' D,fun _ hy => ?_,hD.of_plEquiv e,?_,?_⟩
  · obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨P.B_sub (P.g_maps (dCube hz)),(sub hz).2⟩
  · obtain ⟨U,hU,hUD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 dnear
    have bn : P.B ∈ 𝓝[L] x := mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨_,isOpen_ball.mem_nhds near,fun y hy => P.ball_sub ⟨ball_subset_closedBall hy.1,hy.2.1⟩⟩
    have pre : P.h ⁻¹' U ∈ 𝓝[P.B] x := P.h_pl.continuousOn x xb hU
    refine Filter.mem_of_superset (inter_mem (inter_mem bn (nhdsWithin_le_of_mem bn pre))
      (self_mem_nhdsWithin (s:=L) (a:=x))) ?_
    rintro y ⟨⟨yb,yU⟩,yl⟩
    exact ⟨P.h y,hUD ⟨yU,P.h_maps yb,(congrArg h (P.gh yb)).trans yl.2⟩,P.gh yb⟩
  · let z : D := ⟨P.h x,xd⟩
    have eq : (e.toHomeomorph z : V n) = x := (ez z).trans (P.gh xb)
    exact fun hb => interiorD ((e.image_plBoundary hD z).1 (eq.symm ▸ hb))

/-- Every nonexceptional level in the open interval consists of PL interior
points in the required codimension. The same finite set works at every point. -/
theorem exists_relative_regular_charts (hM : IsPLManifold m M) (hp : TauCeti.IsPLOn h M)
    (inner : ∀ x ∈ M, h x ∈ Icc (-1:ℝ) 1 → IsPLInteriorPoint m M x) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ t ∈ Ioo (-1:ℝ) 1, t ∉ bad →
      ∀ x ∈ M, h x=t → IsPLInteriorPoint (m-1) {z ∈ M | h z=t} x := by
  classical
  let X := M ∩ h ⁻¹' Icc (-1:ℝ) 1
  have hX : IsCompact X := (hM.1.inter_preimage hp (isCompactPolyhedron_Icc (-1) 1)).isCompact
  obtain ⟨J,inst,P,cover⟩ := exists_chartPieces hX inter_subset_left (fun x hx => inner x hx.1 hx.2)
  let _ : Fintype J := inst
  have hc (j : J) : IsPiecewiseAffineOn (h ∘ (P j).g) (unitCube m) :=
    (hp.comp (P j).g_pl (fun _ hz => (P j).B_sub ((P j).g_maps hz))).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_unitCube m)
  choose bad finite charts using fun j => exists_regular_level_charts (hc j)
  refine ⟨⋃ j, bad j,finite_iUnion finite,fun t ht htbad x hx eq => ?_⟩
  have xX : x ∈ X := ⟨hx,show h x ∈ Icc (-1:ℝ) 1 from eq.symm ▸ ⟨ht.1.le,ht.2.le⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.1 (cover xX)
  have xb : x ∈ closedBall (P j).x (P j).r ∩ M :=
    ⟨closedBall_subset_closedBall (by linarith [(P j).r_pos] : (P j).r/2 ≤ (P j).r) ((P j).Δ_sub hj),hx⟩
  exact level_chart_image (P j) ⟨hx,hj⟩ eq (charts j t (fun he => htbad (mem_iUnion.2 ⟨j,he⟩))
    _ ((P j).h_int xb) ((congrArg h ((P j).gh ((P j).ball_sub xb))).trans eq))

end TopComb.MW.LinearFrame.LML
