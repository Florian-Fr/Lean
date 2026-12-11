module

public import TopComb.MW.Main.LMLTubePhysicalWall
public import TopComb.MW.LML.TubeEquatorBoundedRay

@[expose] public section

/-! # A compact marked representative of the physical wall transition -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeWall

open Set Metric TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "P" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p : ℕ} {t : ℝ} {S T : Set (P k p)}

/-- A single closed-rim automorphism equals the physical change on a whole disk
about the equator and fixes every point on the prescribed longitudinal ray. -/
structure CompactRepresentative (t : ℝ) (g : PLEquiv S T) where
  map : PLEquiv (window k p) (window k p)
  radius : ℝ
  positive : 0<radius
  lt_one : radius<1
  in_source : MapsTo (embed t) (TubeEquator.normalDisk (CubeBd k) (p+1) radius) S
  agrees : ∀ z : TubeEquator.normalDisk (CubeBd k) (p+1) radius,
    embed t (map.toHomeomorph ⟨z.val,z.2.1,closedBall_subset_closedBall lt_one.le z.2.2⟩).val =
      (g.toHomeomorph ⟨embed t z.val,in_source z.2⟩).val
  fixes : ∀ z : window k p, z.val.2 ∈ poleRay (northPole p) → map.toHomeomorph z=z

/-- A physical signed wall provides a compact representative, including its exact
pointwise compatibility with the two original charts near every core point. -/
theorem Germ.nonempty_compactRepresentative {g : PLEquiv S T} (G : Germ t g) : Nonempty (CompactRepresentative t g) := by
  have zero {w : V (p+1)} (hw : w ∈ poleRay (northPole p)) : Fin.init w=0 := by
    obtain ⟨s,_,rfl⟩ := hw
    funext i
    change s * (Fin.snoc (0:V p) (1:ℝ) : V (p+1)) i.castSucc=0
    rw [Fin.snoc_castSucc]
    exact mul_zero _
  obtain ⟨σ,hσ,margin⟩ := G.margin
  obtain ⟨F,r,hr,h1,sub,eq,fix⟩ := TubeEquator.exists_bounded_northRay (L4.isCompactPolyhedron_sphere k) G.source_poly
    G.source_sub G.target_sub G.map hσ margin (fun z hz => G.source_axis z (zero hz)) (fun z hz => G.target_axis z (zero hz))
  refine ⟨⟨F,r,hr,h1,fun _ hz => G.in_source (sub hz),fun z => ?_,fix⟩⟩
  exact (congrArg (embed t) (eq z)).trans (G.realizes ⟨z.val,sub z.2⟩)

end TopComb.MW.LinearFrame.LML.TubeWall
