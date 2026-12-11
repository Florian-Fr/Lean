module

public import TopComb.MW.LML.UpperSpineNeighborhood
public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.CubeBridge

@[expose] public section

/-!
# The collapse of the upper sheet onto the prescribed disk

Zeeman's unknotting theorem for proper ball pairs gives a product chart with
the disk as zero section. Transporting the cube-fiber collapse across this
chart gives a geometric collapse of the full trace, relative to that disk.
-/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

/-- Collapse the full cube onto any initial coordinate cube. -/
theorem collapses_cube_coordinate_section {q n : ℕ} (hn : n ≤ q) :
    Collapses (Cube q) (Cube q ∩ coordSub q n) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  let f := appendCLM n c
  have hc := (collapses_prod_cube_zero (isCell_closedBall_zero (q := n) 1).isCompactPolyhedron
    zero_lt_one c).image_of_isPLOn ((isCompact_closedBall _ _).prod isCompact_singleton)
    (isPLOn_continuousAffineMap f.toContinuousAffineMap _) (appendHomeomorph n c).injective.injOn
  have hfull : f '' (Cube n ×ˢ Cube c) = Cube (n + c) := by
    change appendHomeomorph n c '' (closedBall 0 1 ×ˢ closedBall 0 1) = _
    rw [closedBall_prod_same]
    exact image_appendHomeomorph n c
  have hcoord (p : (Fin n → ℝ) × (Fin c → ℝ)) : f p ∈ coordSub (n+c) n ↔ p.2 = 0 := by
    constructor
    · intro hp
      ext j
      have h := hp (Fin.natAdd n j) (by simp)
      simpa [f, appendCLM_apply] using h
    · intro hp j hj
      change Fin.append p.1 p.2 j = 0
      rw [hp]
      cases j using Fin.addCases with
      | left i => exact False.elim (Nat.not_le_of_gt i.isLt hj)
      | right j => simp
  have hbase : f '' (Cube n ×ˢ {(0 : Fin c → ℝ)}) = Cube (n + c) ∩ coordSub (n+c) n := by
    ext p
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,rfl : y = 0⟩,rfl⟩
      exact ⟨hfull ▸ mem_image_of_mem f (show (x,0) ∈ Cube n ×ˢ Cube c from ⟨hx,mem_closedBall_self zero_le_one⟩),
        (hcoord _).2 rfl⟩
    · rintro ⟨hx,ha⟩
      obtain ⟨v,hv,rfl⟩ := hfull.symm ▸ hx
      exact ⟨v,⟨hv.1,(hcoord _).1 ha⟩,rfl⟩
  change Collapses (f '' (Cube n ×ˢ Cube c)) (f '' (Cube n ×ˢ {0})) at hc
  rwa [hfull,hbase] at hc

/-- The outer ball of a standard ball pair collapses onto its entire inner ball. -/
theorem collapses_of_stdBallPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q n : ℕ} {P J : Set E} (h : IsStdBallPair q n P J) : Collapses P J := by
  obtain ⟨hn,hJP,e,he⟩ := isStdBallPair_iff_cube.1 h
  obtain ⟨f,hf,hfe⟩ := e.exists_isPLOn_toFun
  have hi : InjOn f (Cube q) := fun x hx y hy h => by
    rw [hfe ⟨x,hx⟩,hfe ⟨y,hy⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have hfull : f '' Cube q = P := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [hfe ⟨x,hx⟩]
      exact (e.toHomeomorph _).2
    · intro y hy
      let x := e.toHomeomorph.symm ⟨y,hy⟩
      exact ⟨x,x.2,(hfe x).trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨y,hy⟩))⟩
  have hb (x) (hx : x ∈ Cube q) : f x ∈ J ↔ x ∈ coordSub q n := (hfe ⟨x,hx⟩) ▸ he ⟨x,hx⟩
  have hbase : f '' (Cube q ∩ coordSub q n) = J := by
    apply Subset.antisymm
    · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
      exact (hb x hx).2 hx'
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hfull.symm ▸ hJP hy
      exact ⟨x,⟨hx,(hb x hx).1 hy⟩,rfl⟩
  have hc := (collapses_cube_coordinate_section hn).image_of_isPLOn
    ((isCompact_closedBall _ _).inter_right (isConvexPolyhedron_coordSub q n).isClosed) hf hi
  rwa [hfull,hbase] at hc

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LML.UpperSpine

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable {C : CutCoordinates D} {Q : FixedChart T} (S : UpperSpine Q C)

/-- After recognition of the sheet ball, proper-pair unknotting gives its
collapse onto the moving disk required in the framing step. -/
theorem collapses_trace_of_balls {W : Set ((Fin nr → ℝ) × (Fin (d-nr) → ℝ))}
    (B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) W)
    (hN : IsPLBallE d B.upper) (hP : IsPLBallE ni B.trace) (hm : 2*k+3 ≤ ni+nr-d)
    (unknot : UnknotBallStmt (k+1)) : Collapses B.trace S.moving := by
  apply collapses_of_stdBallPair (q := ni) (n := k+1)
  apply unknot ni _ _ _ _ (S.proper_moving_of_balls B hN hP)
  have := D.whitney_r
  omega

end TopComb.MW.LML.UpperSpine
