module

public import TopComb.Manifold.OrientationCover
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.Basic

/-!
# Lifting group actions to the orientation double cover

A group `G` acting on a Hausdorff space `M` by homeomorphisms acts on the orientation double
cover `TopComb.OrientationCover M E d`: an element `g` acts by the lift of the homeomorphism
`x ↦ g • x`, carrying a local orientation at `x` to its image at `g • x`. This lifted action
covers the action on `M` and commutes with the deck involution. On a manifold modelled on `E` it
is by orientation preserving homeomorphisms for the canonical orientation of the cover; it is
continuous when `G` is a locally path connected topological group acting continuously on `M`; and
it is the only action by orientation preserving homeomorphisms covering the action on `M`. Over a
connected nonorientable manifold the orientation cover is connected
(`TopComb.OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation`): it is the
orientable double covering, and the lifted action is the covering action of Bredon's
Corollary I.9.4.

## Main results

* `TopComb.OrientationCover.instMulAction`: the lifted action, with
  `TopComb.OrientationCover.proj_smul`.
* `TopComb.OrientationCover.comap_smul_canonicalOrientation`: the lifted action preserves the
  canonical orientation.
* `TopComb.OrientationCover.instContinuousSMul`: the lifted action of a locally path connected
  topological group is continuous.
* `TopComb.OrientationCover.eq_smul_of_comap_eq`: uniqueness of the lifted action among families
  of orientation preserving open embeddings covering the action on `M`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Corollary I.9.4 (p. 67).
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti

universe w

namespace TopComb.OrientationCover

variable {G : Type*} [Group G]
  {M : Type w} [TopologicalSpace M] [T2Space M] {E : Type w} {d : ℕ}
  [MulAction G M] [ContinuousConstSMul G M]

/-- **The lifted action** of a group acting by homeomorphisms on `M` on the orientation cover: an
element `g` acts by the lift of the homeomorphism `x ↦ g • x`. -/
instance instMulAction : MulAction G (OrientationCover M E d) where
  smul g p := lift (Homeomorph.smul g : M ≃ₜ M).isOpenEmbedding p
  one_smul p := (lift_congr _ IsOpenEmbedding.id (funext (one_smul G)) p).trans (lift_id p)
  mul_smul g h p := (lift_congr _ _ (funext (mul_smul g h)) p).trans (lift_comp _ _ p)

theorem smul_def (g : G) (p : OrientationCover M E d) :
    g • p = lift (Homeomorph.smul g : M ≃ₜ M).isOpenEmbedding p :=
  (rfl)

/-- The lifted action covers the action on `M`. -/
@[simp]
theorem proj_smul (g : G) (p : OrientationCover M E d) : (g • p).proj = g • p.proj :=
  (rfl)

/-- The lifted action commutes with the deck involution. -/
theorem smul_deck (g : G) (p : OrientationCover M E d) : g • deck p = deck (g • p) :=
  lift_deck _ p

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- Each element of `G` acts on the orientation cover by the lift of a homeomorphism. -/
theorem smul_eq_liftHomeomorph (g : G) :
    (fun p : OrientationCover M E d ↦ g • p) = liftHomeomorph (Homeomorph.smul g : M ≃ₜ M) :=
  (rfl)

/-- Each element of `G` acts on the orientation cover by an open embedding. -/
theorem isOpenEmbedding_smul (g : G) :
    IsOpenEmbedding fun p : OrientationCover M E d ↦ g • p :=
  (liftHomeomorph (Homeomorph.smul g : M ≃ₜ M)).isOpenEmbedding

/-- **The lifted action is by orientation preserving homeomorphisms** of the orientation cover with
its canonical orientation. -/
theorem comap_smul_canonicalOrientation (g : G) :
    (canonicalOrientation (M := M) (E := E) (d := d)).comap (isOpenEmbedding_smul g) =
      canonicalOrientation :=
  comap_liftHomeomorph_canonicalOrientation _

/-- **Uniqueness of the lifted action.** A family of open embeddings `Φ g` of the orientation cover
into itself (for instance an action by homeomorphisms), each covering `x ↦ g • x` and preserving
the canonical orientation, is the lifted action. -/
theorem eq_smul_of_comap_eq (hd : Module.finrank ℝ E = d)
    {Φ : G → OrientationCover M E d → OrientationCover M E d} (hΦ : ∀ g, IsOpenEmbedding (Φ g))
    (hproj : ∀ g p, (Φ g p).proj = g • p.proj)
    (ho : ∀ g, canonicalOrientation.comap (hΦ g) = canonicalOrientation) (g : G) :
    Φ g = fun p ↦ g • p :=
  eq_of_comap_canonicalOrientation_eq hd (hΦ g) (isOpenEmbedding_smul g) (hproj g) (ho g)
    (comap_smul_canonicalOrientation g)

section Continuous

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyPathConnectedSpace G]
  [ContinuousSMul G M]

/-- **The lifted action is continuous**, for a locally path connected topological group `G`. Near
`(g₀, p₀)`, the elements `g` are joined to `g₀` by short paths in `G`, along which the maps
`x ↦ g • x` are homotopic through maps of pairs; so they induce the same map of local homology
along a chart ball, and the lifted action takes the points near `(g₀, p₀)` into one sheet. -/
instance instContinuousSMul : ContinuousSMul G (OrientationCover M E d) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g₀, p₀⟩ ↦ ?_⟩
  obtain ⟨B, -, -, -, μ, hp₀, -⟩ := exists_mem_sheet (E := E) p₀ univ_mem
  -- The pairs `(g, z)` with `g⁻¹ • z` in the interior of `B` form a neighbourhood of
  -- `(g₀, g₀ • p₀.proj)`.
  have hW : IsOpen {q : G × M | q.1⁻¹ • q.2 ∈ interior B} :=
    isOpen_interior.preimage (by fun_prop)
  have hmem : (g₀, g₀ • p₀.proj) ∈ {q : G × M | q.1⁻¹ • q.2 ∈ interior B} := by
    simpa using hp₀.1
  obtain ⟨NG, hNG, Nz, hNz, hprod⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hmem)
  obtain ⟨C, -, hCx, hCN⟩ := exists_isChartBall (E := E) (g₀ • p₀.proj) hNz
  obtain ⟨N', ⟨hN', hN'pc⟩, hN'NG⟩ := (path_connected_basis g₀).mem_iff.1 hNG
  have hsub (g : G) (hg : g ∈ NG) : (fun x : M ↦ g • x) ⁻¹' C ⊆ B := fun z hz ↦
    interior_subset (by simpa using hprod (mk_mem_prod hg (hCN hz)))
  have hg₀ : g₀ ∈ NG := mem_of_mem_nhds hNG
  -- For `g` in the path connected neighbourhood `N'` of `g₀`, `x ↦ g • x` and `x ↦ g₀ • x` induce
  -- the same map of local homology from `B` to `C`.
  have hν (g : G) (hg : g ∈ N') :
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) ⟨fun x : M ↦ g • x, continuous_const_smul g⟩
          (hsub g (hN'NG hg)) d μ =
        localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
          ⟨fun x : M ↦ g₀ • x, continuous_const_smul g₀⟩ (hsub g₀ hg₀) d μ := by
    have hJ := hN'pc.joinedIn g hg g₀ (mem_of_mem_nhds hN')
    let γ := hJ.somePath
    let F : ContinuousMap.Homotopy (⟨fun x : M ↦ g • x, continuous_const_smul g⟩ : C(M, M))
        ⟨fun x : M ↦ g₀ • x, continuous_const_smul g₀⟩ :=
      { toFun := fun q ↦ γ q.1 • q.2
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ by simp [γ]
        map_one_left := fun x ↦ by simp [γ] }
    exact CategoryTheory.ConcreteCategory.congr_hom (localHomologyMap_eq_of_homotopy
      (ModuleCat.of ℤ (ULift.{w} ℤ)) F (fun τ y hy hC ↦
        hy (hsub (γ τ) (hN'NG (hJ.somePath_mem τ)) hC)) _ _ d) μ
  refine continuousAt_of_eventually_mem_sheet (E := E) (S := C)
    (μ := localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
      ⟨fun x : M ↦ g₀ • x, continuous_const_smul g₀⟩ (hsub g₀ hg₀) d μ)
    (continuous_fst.smul (continuous_proj.comp continuous_snd)).continuousAt ?_
  have hcont : ContinuousAt (fun q : G × OrientationCover M E d ↦ q.1 • q.2.proj) (g₀, p₀) :=
    (continuous_fst.smul (continuous_proj.comp continuous_snd)).continuousAt
  filter_upwards [prod_mem_nhds hN' ((isOpen_sheet B μ).mem_nhds hp₀),
    hcont.preimage_mem_nhds (interior_mem_nhds.2 hCx)] with ⟨g, p⟩ ⟨hg, hp⟩ hgp
  rw [← hν g hg]
  exact lift_mem_sheet_of_preimage_subset (Homeomorph.smul g : M ≃ₜ M).isOpenEmbedding
    (hsub g (hN'NG hg)) μ hp hgp

end Continuous

end TopComb.OrientationCover
