module

public import TopComb.Unknot.LocatedRefine
public import TopComb.Unknot.AmbientStar
public import TopComb.PLMfd.BallBoundary

@[expose] public section

/-!
# Chart pieces around a set of interior points

Let `M ⊆ ℝˢ` and let `X ⊆ M` be compact, consisting of PL interior points of `M`
(`IsPLInteriorPoint m M`). `exists_chartPieces` covers `X` by finitely many convex polyhedra
`Δ j`, each with a **chart piece** (`ChartPiece`): a PL ball `B ⊆ M` with PL maps
`g : [0,1]^m ⇄ B : h`, a radius `r` with `closedBall x r ∩ M ⊆ B` sent by `h` into the open
cube, `Δ ⊆ closedBall x (r / 2)`, and an affine map `A` with `h = A` on `M ∩ Δ`.

Route. At `x ∈ X`, take a PL ball neighbourhood `B` with `x ∉ plBoundary`; then `h x` is in the
open cube (`PLEquiv.plBoundary_eq`), and continuity of `h` gives `r`. The pieces at `x` are the
cells of a piecewise-affine decomposition of `h` on `B`, cut by `closedBall x (r / 2)`. By
compactness finitely many balls `ball x (r / 2)` cover `X`.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb

/-- A chart piece: a convex polyhedron `Δ` near `x`, inside a PL ball chart `g ⇄ h` of `M`
which is affine on `M ∩ Δ` and maps `closedBall x r ∩ M` into the open cube. -/
structure ChartPiece (s m : ℕ) (M : Set (Fin s → ℝ)) where
  Δ : Set (Fin s → ℝ)
  x : Fin s → ℝ
  r : ℝ
  B : Set (Fin s → ℝ)
  g : (Fin m → ℝ) → Fin s → ℝ
  h : (Fin s → ℝ) → Fin m → ℝ
  A : (Fin s → ℝ) →ᴬ[ℝ] (Fin m → ℝ)
  r_pos : 0 < r
  convex : TauCeti.IsConvexPolyhedron Δ
  Δ_sub : Δ ⊆ closedBall x (r / 2)
  B_sub : B ⊆ M
  ball_sub : closedBall x r ∩ M ⊆ B
  g_pl : TauCeti.IsPLOn g (unitCube m)
  h_pl : TauCeti.IsPLOn h B
  g_maps : MapsTo g (unitCube m) B
  h_maps : MapsTo h B (unitCube m)
  hg : LeftInvOn h g (unitCube m)
  gh : LeftInvOn g h B
  h_int : MapsTo h (closedBall x r ∩ M) (interior (unitCube m))
  affine : ∀ y ∈ M ∩ Δ, h y = A y

/-- **Chart pieces cover a compact set of interior points.** -/
theorem exists_chartPieces {s m : ℕ} {M X : Set (Fin s → ℝ)} (hXc : IsCompact X) (hXM : X ⊆ M)
    (hint : ∀ x ∈ X, IsPLInteriorPoint m M x) :
    ∃ (J : Type) (_ : Fintype J) (P : J → ChartPiece s m M), X ⊆ ⋃ j, (P j).Δ := by
  classical
  -- the chart at each point
  have hloc : ∀ x ∈ X, ∃ (B : Set (Fin s → ℝ)) (g : (Fin m → ℝ) → Fin s → ℝ)
      (h : (Fin s → ℝ) → Fin m → ℝ) (r : ℝ), 0 < r ∧ B ⊆ M ∧ closedBall x r ∩ M ⊆ B ∧
      TauCeti.IsPLOn g (unitCube m) ∧ TauCeti.IsPLOn h B ∧ MapsTo g (unitCube m) B ∧
      MapsTo h B (unitCube m) ∧ LeftInvOn h g (unitCube m) ∧ LeftInvOn g h B ∧
      MapsTo h (closedBall x r ∩ M) (interior (unitCube m)) ∧ IsCompact B := by
    intro x hx
    obtain ⟨B, hBM, ⟨e⟩, hBx, hxb⟩ := hint x hx
    obtain ⟨g, h, hg, hh, hge, hhe⟩ := e.exists_maps
    have hgB : MapsTo g (unitCube m) B := fun z hz => by
      rw [hge ⟨z, hz⟩]; exact (e.toHomeomorph ⟨z, hz⟩).2
    have hhB : MapsTo h B (unitCube m) := fun y hy => by
      rw [hhe ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
    have hhg : LeftInvOn h g (unitCube m) := fun z hz => by
      have h1 : g z = (e.toHomeomorph ⟨z, hz⟩ : Fin s → ℝ) := hge ⟨z, hz⟩
      have h2 := hhe (e.toHomeomorph ⟨z, hz⟩)
      rw [h1, h2, Homeomorph.symm_apply_apply]
    have hgh : LeftInvOn g h B := fun y hy => by
      have h1 : h y = (e.toHomeomorph.symm ⟨y, hy⟩ : Fin m → ℝ) := hhe ⟨y, hy⟩
      have h2 := hge (e.toHomeomorph.symm ⟨y, hy⟩)
      rw [h1, h2, Homeomorph.apply_symm_apply]
    have hxB : x ∈ B := by
      have := mem_of_mem_nhdsWithin (hXM hx) hBx
      exact this
    -- `h x` is in the open cube
    have hhx : h x ∈ interior (unitCube m) := by
      have hxc : h x ∈ unitCube m := hhB hxB
      by_contra hni
      have hfr : h x ∈ frontier (unitCube m) := by
        rw [frontier, (isCompact_unitCube m).isClosed.closure_eq]
        exact ⟨hxc, hni⟩
      refine hxb ?_
      rw [e.plBoundary_eq]
      refine ⟨⟨h x, hxc⟩, hfr, ?_⟩
      rw [← hge, hgh hxB]
    -- a radius
    have hcont : ContinuousWithinAt h B x := hh.continuousOn x hxB
    have hpre : h ⁻¹' interior (unitCube m) ∈ 𝓝[B] x :=
      hcont.preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hhx)
    have hmem : B ∩ h ⁻¹' interior (unitCube m) ∈ 𝓝[M] x :=
      Filter.inter_mem hBx (nhdsWithin_le_of_mem hBx hpre)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    have hBc : IsCompact B := by
      have : B = g '' unitCube m := by
        refine Subset.antisymm (fun y hy => ⟨h y, hhB hy, hgh hy⟩) (image_subset_iff.2 hgB)
      rw [this]
      exact (isCompact_unitCube m).image_of_continuousOn hg.continuousOn
    refine ⟨B, g, h, ε / 2, by positivity, hBM, fun y hy => (hεsub ⟨?_, hy.2⟩).1, hg, hh, hgB,
      hhB, hhg, hgh, fun y hy => (hεsub ⟨?_, hy.2⟩).2, hBc⟩
    · exact closedBall_subset_ball (by linarith) hy.1
    · exact closedBall_subset_ball (by linarith) hy.1
  choose! B g h r hr hBM hball hg hh hgB hhB hhg hgh hhint hBc using hloc
  -- piecewise-affine decompositions of the charts
  have hdec : ∀ x ∈ X, ∃ (N : ℕ) (C : Fin N → Set (Fin s → ℝ))
      (A : Fin N → (Fin s → ℝ) →ᴬ[ℝ] (Fin m → ℝ)), (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
      B x ⊆ ⋃ i, C i ∧ ∀ i, EqOn (h x) (A i) (B x ∩ C i) := fun x hx =>
    TauCeti.isPiecewiseAffineOn_iff.1
      ((hh x hx).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (hBc x hx))
  choose! N C A hC hcovC heqC using hdec
  -- finitely many balls
  obtain ⟨t, htX, htf, hcov⟩ := hXc.elim_finite_subcover_image (b := X)
    (c := fun x => ball x (r x / 2)) (fun x _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_ball_self (by have := hr x hx; positivity)⟩)
  have : Finite t := htf.to_subtype
  let J := Σ x : t, Fin (N x)
  have : Fintype J := Fintype.ofFinite J
  refine ⟨J, this, fun j => ?_, ?_⟩
  · obtain ⟨⟨x, hxt⟩, i⟩ := j
    have hx : x ∈ X := htX hxt
    exact
      { Δ := closedBall x (r x / 2) ∩ C x i
        x := x
        r := r x
        B := B x
        g := g x
        h := h x
        A := A x i
        r_pos := hr x hx
        convex := (TauCeti.isConvexPolyhedron_closedBall_pi x
          (by have := hr x hx; positivity)).inter (hC x hx i)
        Δ_sub := inter_subset_left
        B_sub := hBM x hx
        ball_sub := hball x hx
        g_pl := hg x hx
        h_pl := hh x hx
        g_maps := hgB x hx
        h_maps := hhB x hx
        hg := hhg x hx
        gh := hgh x hx
        h_int := hhint x hx
        affine := fun y hy => heqC x hx i ⟨hball x hx ⟨closedBall_subset_closedBall
          (by have := hr x hx; linarith) hy.2.1, hy.1⟩, hy.2.2⟩ }
  · intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    have hx : x ∈ X := htX hxt
    have hyB : y ∈ B x := hball x hx ⟨closedBall_subset_closedBall
      (by have := hr x hx; linarith) (ball_subset_closedBall hyx), hXM hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcovC x hx hyB)
    exact mem_iUnion.2 ⟨⟨⟨x, hxt⟩, i⟩, ball_subset_closedBall hyx, hi⟩

end TopComb
