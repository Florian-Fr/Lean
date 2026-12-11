module

public import TopComb.MW.LML.TubeDouble
public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.BallLocal

@[expose] public section

/-!
# Euclidean stabilization of the doubled annulus

Each cubical sphere, crossed with an open interval, is PL homeomorphic to an
open shell in Euclidean space. Taking this construction on both factors gives
one Euclidean chart for the whole doubled base after adding two interval
directions, including when the first sphere is zero-dimensional.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Two PL equivalences give a PL equivalence on the Cartesian product. -/
theorem nonempty_prodEquiv {X : Set E} {Y : Set F} {U : Set G} {V : Set H}
    (e : PLEquiv X Y) (j : PLEquiv U V) : Nonempty (PLEquiv (X ×ˢ U) (Y ×ˢ V)) := by
  obtain ⟨f,g,hf,hg,hm,hm',hl,hr,_⟩ := UKCollar.exists_maps' e
  obtain ⟨l,m,h₁,h₂,hlm,hmm,hl',hr',_⟩ := UKCollar.exists_maps' j
  exact ⟨PLEquiv.ofInverse (Prod.map f l) (Prod.map g m) (hf.prodMap h₁) (hg.prodMap h₂)
    (hm.prodMap hlm) (hm'.prodMap hmm) (fun ⟨_,_⟩ h => Prod.ext (hl _ h.1) (hl' _ h.2))
    (fun ⟨_,_⟩ h => Prod.ext (hr _ h.1) (hr' _ h.2))⟩

/-- Regard a given linear isomorphism carrying one subset onto another as a PL chart. -/
private def linearSetEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E ≃ₗ[ℝ] F) (X : Set E) (Y : Set F)
    (hf : MapsTo L X Y) (hg : MapsTo L.symm Y X) : PLEquiv X Y :=
  PLEquiv.ofInverse L L.symm (isPLOn_continuousAffineMap L.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap L.symm.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap _)
    hf hg (fun _ _ => L.symm_apply_apply _) (fun _ _ => L.apply_symm_apply _)

/-- The shell between two strictly positive levels of the cross-polytope norm. -/
def openShell (q : ℕ) : Set (Fin q → ℝ) := {y | 1/2 < l1Norm y ∧ l1Norm y < 1}

theorem isOpen_openShell (q : ℕ) : IsOpen (openShell q) :=
  (isOpen_lt continuous_const continuous_l1Norm).inter (isOpen_lt continuous_l1Norm continuous_const)

/-- A cubical sphere with one stabilizing coordinate has an open Euclidean chart. -/
theorem nonempty_stableSphereChart (q : ℕ) :
    Nonempty (PLEquiv (CubeBd q ×ˢ Ioo (0:ℝ) 1) (openShell q)) := by
  obtain ⟨T,_,hboundary⟩ := exists_plEquiv_crossBall_cube q
  let C := (T.restrictPair crossSphere_subset_crossBall sphere_subset_closedBall hboundary).symm
  obtain ⟨P⟩ := nonempty_prodEquiv C (PLEquiv.refl (Ioo (0:ℝ) 1))
  have hp : (0:ℝ) < 1/2 := by norm_num
  have h1 : (1:ℝ)/2 < 1 := by norm_num
  let S := UKCollar.shellEquiv (q:=q) hp h1
  have hs : (crossSphere q ×ˢ Ioo (0:ℝ) 1) ⊆ crossSphere q ×ˢ Icc 0 1 :=
    Set.prod_mono_right Ioo_subset_Icc_self
  have ht : openShell q ⊆ crossShell q (1/2) := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have hpair : S.MapsPair (crossSphere q ×ˢ Ioo (0:ℝ) 1) (openShell q) := by
    rintro ⟨⟨y,t⟩,hy,ht⟩
    change (1/2 < l1Norm (UKCollar.shellMap (1/2) (y,t)) ∧
      l1Norm (UKCollar.shellMap (1/2) (y,t)) < 1) ↔ y ∈ crossSphere q ∧ t ∈ Ioo 0 1
    rw [UKCollar.l1Norm_shellMap hp.le hy ht]
    constructor
    · intro h
      exact ⟨hy, by linarith [h.2], by linarith [h.1]⟩
    · rintro ⟨_,h₀,h₁⟩
      exact ⟨by linarith, by linarith⟩
  exact ⟨P.trans (S.restrictPair hs ht hpair)⟩

private theorem two_norm (z : Fin 2 → ℝ) : ‖(z 0,z 1)‖ = ‖z‖ := by
  refine le_antisymm (norm_prod_le_iff.mpr ⟨norm_le_pi_norm z 0,norm_le_pi_norm z 1⟩) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · exact norm_fst_le (z 0,z 1)
  · exact norm_snd_le (z 0,z 1)

private theorem nonempty_squareEquiv : Nonempty (PLEquiv timeCircle (CubeBd 2)) := by
  let L := LinearEquiv.finTwoArrow ℝ ℝ
  have hnorm (z : Fin 2 → ℝ) : ‖L z‖ = ‖z‖ := two_norm z
  refine ⟨(linearSetEquiv L (CubeBd 2) timeCircle ?_ ?_).symm⟩
  · intro z hz
    exact mem_sphere_zero_iff_norm.mpr ((hnorm z).trans (mem_sphere_zero_iff_norm.mp hz))
  · intro z hz
    rw [mem_sphere_zero_iff_norm, ← hnorm, L.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mp hz

/-- The product of two sphere collars is a stable Euclidean chart on the actual
doubled base used for the normal bundle. The Euclidean dimension of its target
is `(k+1)+2`. -/
theorem nonempty_stableDoubleChart (k : ℕ) :
    Nonempty (PLEquiv ((doubleBase k) ×ˢ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1))
      (openShell (k+1) ×ˢ openShell 2)) := by
  let I := Ioo (0:ℝ) 1
  let U := Fin (k+1) → ℝ
  let V := ℝ × ℝ
  have hswitch : Nonempty (PLEquiv (doubleBase k ×ˢ (I ×ˢ I))
      ((CubeBd (k+1) ×ˢ I) ×ˢ (timeCircle ×ˢ I))) := by
    exact ⟨linearSetEquiv (LinearEquiv.prodProdProdComm ℝ U V ℝ ℝ) _ _
      (fun _ hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2,hx.2.2⟩)
      (fun _ hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2,hx.2.2⟩)⟩
  obtain ⟨Q⟩ := nonempty_squareEquiv
  obtain ⟨Q'⟩ := nonempty_prodEquiv Q (PLEquiv.refl I)
  obtain ⟨S⟩ := nonempty_stableSphereChart (k+1)
  obtain ⟨T⟩ := nonempty_stableSphereChart 2
  exact ⟨hswitch.some.trans (nonempty_prodEquiv S (Q'.trans T)).some⟩

/-- A continued cylinder requires only one stabilizing direction. The closed
time interval is retained as an independent factor of the chart. -/
theorem nonempty_stableContinuedChart (k : ℕ) :
    Nonempty (PLEquiv ((CubeBd (k+1) ×ˢ Icc (0:ℝ) 2) ×ˢ Ioo (0:ℝ) 1)
      (openShell (k+1) ×ˢ Icc (0:ℝ) 2)) := by
  let F := Fin (k+1) → ℝ
  let L := (LinearEquiv.prodAssoc ℝ F ℝ ℝ).trans
    (((LinearEquiv.refl ℝ F).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)).trans
      (LinearEquiv.prodAssoc ℝ F ℝ ℝ).symm)
  let P := linearSetEquiv L ((CubeBd (k+1) ×ˢ Icc (0:ℝ) 2) ×ˢ Ioo (0:ℝ) 1)
    ((CubeBd (k+1) ×ˢ Ioo (0:ℝ) 1) ×ˢ Icc (0:ℝ) 2)
    (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  obtain ⟨E⟩ := nonempty_prodEquiv (nonempty_stableSphereChart (k+1)).some (PLEquiv.refl (Icc (0:ℝ) 2))
  exact ⟨P.trans E⟩

end TopComb.MW.LinearFrame.LML
