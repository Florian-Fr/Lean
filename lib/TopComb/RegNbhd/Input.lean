module

public import TopComb.RegNbhd.ArcBall

@[expose] public section

/-!
# C3(b) for cone disks

`exists_regNbhd_of_isConeDisk d : RegNbhdConeStatement d`. Take the neighbourhood function `ρ` of
the cone disk `D` (`exists_coneDisk_fn`: PL, vanishing exactly on `D`, every `{ρ ≤ ε}` a PL ball
with interior `{ρ < ε}`) and `h = ρ - ε` for a small `ε > 0`:
* `{ρ ≤ ε}` lies in `O` for small `ε` (compactness);
* each pullback `{u ∈ I^m | ρ (g u) ≤ ε}` is a ball in the interior of the cube with interior
  `{ρ ∘ g < ε}` for small `ε`, because `ρ ∘ g ≥ 0` is PL and vanishes exactly on the point or arc
  `g⁻¹(D)` (`sublevelBalls_of_isPLBallIn`).
Finitely many "small enough" conditions hold together.

The proof avoids the general theory of regular neighbourhoods [RS72, Ch. 3]. Its ingredients:
* comparison (`Derived.lean`, `DerivedMap.lean`, `Sublevel.lean`, `Compare.lean`): if two PL
  functions `ψ₁, ψ₂ ≥ 0` on a compact convex polyhedron have the same zero set, then for small `ε`
  a PL self-bijection of the polyhedron carries `{ψ₁ ≤ ε}` onto `{ψ₂ ≤ ε}`. A point of a
  triangulated polyhedron has a unique derived representation, the derived map between two
  choices of points in the open simplices is PL, and sublevel sets are read off the
  representation;
* models (`Ball.lean`, `StarBody.lean`): boxes, and star bodies with a homogeneous PL gauge, are
  PL balls;
* arcs (`ConeMove.lean`, `Straighten.lean`, `Arc.lean`, `ArcBall.lean`): cone moves carry a PL arc
  in an open subset of `ℝ^m`, `m ≥ 2`, onto a straight segment, so the small sublevel sets around
  a point or an arc are balls;
* the cone disk (`Wedge.lean`, `ConeNbhd.lean`): it is a union of triangles or segments at the
  apex, each the zero set of a wedge function, and the minimum of these functions has star-body
  sublevel sets.
-/

noncomputable section

open Set Filter Topology

namespace TopComb

open RegNbhd

/-- Eventually the sublevel set lies in a given open set containing the zero set. -/
theorem RegNbhd.eventually_sublevel_subset_open {d : ℕ} {P : Set (Fin d → ℝ)} (hPc : IsCompact P)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContinuousOn ψ P) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hZ : ∀ x ∈ P, ψ x ≤ 0 → x ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | x ∈ P ∧ ψ x ≤ ε} ⊆ U := by
  set B := P \ U
  rcases B.eq_empty_or_nonempty with hB | hB
  · exact Eventually.of_forall fun ε x hx => by
      by_contra h
      have : x ∈ B := ⟨hx.1, h⟩
      rw [hB] at this
      exact this
  obtain ⟨x0, hx0, hmin⟩ := (hPc.diff hU).exists_isMinOn hB (hψ.mono sdiff_subset)
  have hpos : 0 < ψ x0 := by
    by_contra h
    exact hx0.2 (hZ x0 hx0.1 (not_lt.1 h))
  filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with ε hε x hx
  by_contra h
  have := hmin ⟨hx.1, h⟩
  simp only [mem_ofPred_eq] at this
  linarith [hx.2]

/-- **C3(b) for cone disks.** -/
theorem exists_regNbhd_of_isConeDisk (d : ℕ) : RegNbhdConeStatement d := by
  intro D O hD hO hDO ι _ m g hg hgA hgi
  obtain ⟨ρ, hρ, hρn, hρZ, hρB⟩ := exists_coneDisk_fn hD
  -- the pullbacks
  have hB : ∀ i, SublevelBalls (unitCube (m i)) (ρ ∘ g i) := fun i =>
    sublevelBalls_of_isPLBallIn (hρ.comp (hg i) (mapsTo_univ _ _)) (fun x _ => hρn _)
      (A := g i ⁻¹' D ∩ unitCube (m i))
      (fun x hx => by
        rw [Function.comp_apply, hρZ]
        exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩) (hgA i) (hgi i)
  -- small sublevel sets of `ρ` lie in `O`
  have hcpt : IsCompact {z | ρ z ≤ 1} := (hρB 1 one_pos).1.isCompact
  have hcont : ContinuousOn ρ {z | ρ z ≤ 1} := hρ.continuousOn.mono (subset_univ _)
  have hO' := eventually_sublevel_subset_open hcpt hcont hO fun x _ hx =>
    hDO ((hρZ x).1 (le_antisymm hx (hρn x)))
  obtain ⟨ε, ⟨hεO, hε1⟩, hεpos, hεB⟩ := ((hO'.and ((eventually_lt_nhds one_pos).filter_mono
    nhdsWithin_le_nhds)).and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      (eventually_all.2 hB))).exists
  have hε : 0 < ε := hεpos
  have hle : {z | ρ z - ε ≤ 0} = {z | ρ z ≤ ε} := by
    ext z
    simp
  have hlt : {z | ρ z - ε < 0} = {z | ρ z < ε} := by
    ext z
    simp [sub_neg]
  refine ⟨fun z => ρ z - ε, hρ.sub (TauCeti.isPiecewiseAffineOn_const ε _), ?_, ?_, ?_, ?_,
    fun i => ?_⟩
  · rw [hle]
    exact (hρB ε hε).1
  · rw [hle]
    intro x hx
    exact hεO ⟨le_trans hx hε1.le, hx⟩
  · intro x hx
    simp only [mem_ofPred_eq]
    rw [(hρZ x).2 hx]
    linarith
  · rw [hle, hlt]
    exact (hρB ε hε).2
  · obtain ⟨hball, hsub, hint⟩ := hεB i
    have hle' : {u | u ∈ unitCube (m i) ∧ ρ (g i u) - ε ≤ 0} =
        {u | u ∈ unitCube (m i) ∧ (ρ ∘ g i) u ≤ ε} := by
      ext u
      simp
    have hlt' : {u | u ∈ unitCube (m i) ∧ ρ (g i u) - ε < 0} =
        {u | u ∈ unitCube (m i) ∧ (ρ ∘ g i) u < ε} := by
      ext u
      simp [sub_neg]
    rw [hle', hlt']
    exact ⟨hball, hsub, hint⟩

@[deprecated (since := "2026-12-13")] alias regNbhdConeInput := exists_regNbhd_of_isConeDisk

end TopComb
