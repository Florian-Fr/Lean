module

public import TopComb.Hocolim.Skeleton
public import TopComb.Homotopy.CofibrationGluing
public import TauCeti.Topology.Homotopy.Extension.Tower

/-!
# Levelwise homotopy equivalences of semisimplicial spaces

A map `φ : X ⟶ Y` of semisimplicial spaces whose components `Xₙ ⟶ Yₙ` are homotopy equivalences
induces a homotopy equivalence `‖X‖ ⟶ ‖Y‖` of the fat realizations
(`TopComb.FatRealization.exists_homotopyEquiv_map`), which restricts to homotopy equivalences of all
skeleta (`TopComb.FatRealization.exists_homotopyEquiv_skeletonLT`). No condition on the spaces `Xₙ`
and `Yₙ` is needed, and the dimension may be infinite.

The proof is by induction on the skeleta: the gluing lemma for pushouts along cofibrations
(`TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`) gives the step, and the theorem on towers
of cofibrations (`TauCeti.exists_homotopyEquiv_of_isCoherentWith`) the passage to the union.

## References

* G. Segal, *Categories and cohomology theories*, Topology **13** (1974), 293–312, Appendix A.
* J. Ebert and O. Randal-Williams, *Semi-simplicial spaces*, Algebraic & Geometric Topology **19**
  (2019), Theorem 2.2.
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.12.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite TauCeti Convexity Set Topology

open scoped Simplicial ContinuousMap

namespace TopComb.FatRealization

variable {X Y : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u}} (φ : X ⟶ Y)

@[simp]
theorem dim_map (z : fatRealization X) : dim (fatRealization.map φ z) = dim z := by
  obtain ⟨n, x, t, ht, rfl⟩ := exists_isInterior_point z
  rw [map_point, dim_point_of_isInterior _ ht, dim_point_of_isInterior _ ht]

theorem map_mem_skeletonLT_iff {n : ℕ} {z : fatRealization X} :
    fatRealization.map φ z ∈ skeletonLT Y n ↔ z ∈ skeletonLT X n := by
  rw [mem_skeletonLT, mem_skeletonLT, dim_map]

/-- The map of skeleta induced by a map of semisimplicial spaces. -/
def skeletonMap (n : ℕ) : C(skeletonLT X n, skeletonLT Y n) :=
  ⟨fun z => ⟨fatRealization.map φ z, (map_mem_skeletonLT_iff φ).mpr z.2⟩,
    ((fatRealization.map φ).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem skeletonMap_apply_coe {n : ℕ} (z : skeletonLT X n) :
    (skeletonMap φ n z).1 = fatRealization.map φ z := rfl

variable {φ}

/-- **A levelwise homotopy equivalence is a homotopy equivalence on every skeleton.** -/
theorem exists_homotopyEquiv_skeletonLT
    (hφ : ∀ n : ℕ, ∃ e : X.obj (op ⦋n⦌ₛ) ≃ₕ Y.obj (op ⦋n⦌ₛ), e.toFun = (φ.app (op ⦋n⦌ₛ)).hom)
    (n : ℕ) : ∃ e : skeletonLT X n ≃ₕ skeletonLT Y n, e.toFun = skeletonMap φ n := by
  induction n with
  | zero =>
    have : IsEmpty (skeletonLT X 0) := by rw [skeletonLT_zero]; infer_instance
    have : IsEmpty (skeletonLT Y 0) := by rw [skeletonLT_zero]; infer_instance
    let e : skeletonLT X 0 ≃ₜ skeletonLT Y 0 :=
      { Equiv.equivOfIsEmpty _ _ with
        continuous_toFun := continuous_iff_continuousAt.mpr isEmptyElim
        continuous_invFun := continuous_iff_continuousAt.mpr isEmptyElim }
    exact ⟨e.toHomotopyEquiv, ContinuousMap.ext fun z => isEmptyElim z⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := hφ n
    have hd' (x) : d x = φ.app (op ⦋n⦌ₛ) x := ContinuousMap.congr_fun hd x
    refine exists_homotopyEquiv_of_isPushout_of_isPushout (isPushout_skeletonLT X n)
      (isPushout_skeletonLT Y n)
      (isClosedEmbedding_boundaryInclusion X n).isEmbedding
      (hasHomotopyExtensionProperty_range_boundaryInclusion X n)
      (isClosedEmbedding_boundaryInclusion Y n).isEmbedding
      (hasHomotopyExtensionProperty_range_boundaryInclusion Y n)
      (d.prodCongr (.refl (simplexBoundary n)))
      (d.prodCongr (.refl (StdSimplex ℝ (Fin (n + 1))))) e (skeletonMap φ (n + 1))
      (fun _ => rfl) (fun p => ?_) (fun p => ?_) fun z => ?_
    · refine (ContinuousMap.congr_fun he _).trans (Subtype.ext ?_)
      refine (map_point φ p.1 p.2.1).trans ?_
      exact congrArg (point · p.2.1) (hd' p.1).symm
    · refine Subtype.ext ((map_point φ p.1 p.2).trans ?_)
      exact congrArg (point · p.2) (hd' p.1).symm
    · exact Subtype.ext (congrArg (fun w : skeletonLT Y n => w.1)
        (ContinuousMap.congr_fun he z).symm)

/-- **A levelwise homotopy equivalence of semisimplicial spaces induces a homotopy equivalence of
the fat realizations.** -/
theorem exists_homotopyEquiv_map
    (hφ : ∀ n : ℕ, ∃ e : X.obj (op ⦋n⦌ₛ) ≃ₕ Y.obj (op ⦋n⦌ₛ), e.toFun = (φ.app (op ⦋n⦌ₛ)).hom) :
    ∃ e : fatRealization X ≃ₕ fatRealization Y, e.toFun = (fatRealization.map φ).hom := by
  choose e he using exists_homotopyEquiv_skeletonLT hφ
  obtain ⟨h, hh, -⟩ := exists_homotopyEquiv_of_isCoherentWith (skeletonLT_mono X)
    (skeletonLT_mono Y) (iUnion_skeletonLT X) (iUnion_skeletonLT Y) (isCoherentWith_skeletonLT X)
    (isCoherentWith_skeletonLT Y) (hasHomotopyExtensionProperty_skeletonLT X)
    (hasHomotopyExtensionProperty_skeletonLT Y) (fatRealization.map φ).hom e
    fun n a => congrArg Subtype.val (ContinuousMap.congr_fun (he n) a)
  exact ⟨h, DFunLike.coe_injective hh⟩

end TopComb.FatRealization
