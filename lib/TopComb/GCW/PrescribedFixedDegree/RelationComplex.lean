module

public import TopComb.GCW.PrescribedFixedDegree.CellHomology
public import TopComb.GCW.PrescribedFixedDegree.WedgeCells
public import Mathlib.Algebra.Group.Action.Sigma
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import PaperLib.AlgebraicTopology.Sphere.Degree

@[expose] public section

/-!
# The complex of a family of equivariant relations

Let `G` act on a set `ι` and let `e u ∈ ℤ[ι]`, `u ∈ U`, be a family of elements. We attach free
`G`-cells `G × D^{m+3}`, one for each `u ∈ U`, to the wedge `⋁_ι S^{m+2}`, along equivariant maps
whose classes in the homology `ℤ[ι]` of the wedge are, up to a common sign, the translates of the
elements `e u` (`TopComb.RelationSpace`).

Let `π : ℤ[ι] → ℤ` be a surjection such that the translates of the elements `e u` form a basis of
its kernel over `ℤ`. Then this space is homotopy equivalent to `S^{m+2}`
(`TopComb.exists_homotopyEquiv_relationSpace`), and the sphere of the wedge with index `i` is
included in it with degree `π(i)`. If `i` is the only fixed index and `G` is not trivial, this
sphere is the fixed point set (`TopComb.fixedPoints_relationSpace`).
-/

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex Set Metric TauCeti AlgebraicTopology
open scoped Pointwise Topology.Homotopy unitInterval

namespace TopComb

variable {G : Type} [Group G] {ι : Type} [MulAction G ι] {U : Type} {m : ℕ}

/-- Every element of the homology `ℤ[ι]` of the wedge is the class of a map of the sphere. -/
theorem exists_wedgeLoop_class (w : ι →₀ ℤ) :
    ∃ p : Ω^ (Fin (m + 2)) (WedgeSpace G ι (m + 2)) (wedgeBase G ι (m + 2)),
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 =
        (wedgeHomologyBasis G ι m).repr.symm w := by
  obtain ⟨a, ha⟩ := (HomotopyGroup.hurewiczAddEquiv (fun _ hk ↦
    subsingleton_homotopyGroup_wedgeSpace (G := G) (ι := ι) (m := m) hk)).surjective
      ((wedgeHomologyBasis G ι m).repr.symm w)
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
  refine ⟨p, ?_⟩
  rw [← ha, ← HomotopyGroup.hurewiczAddEquiv_ofMul_mk (fun _ hk ↦
    subsingleton_homotopyGroup_wedgeSpace (G := G) (ι := ι) (m := m) hk)]
  exact congrArg _ (congrArg Additive.ofMul hp)

variable (G m) in
/-- A map of the sphere into the wedge with a given class in homology. -/
def relationLoop (e : U → (ι →₀ ℤ)) (u : U) :
    Ω^ (Fin (m + 2)) (WedgeSpace G ι (m + 2)) (wedgeBase G ι (m + 2)) :=
  (exists_wedgeLoop_class (e u)).choose

theorem hurewicz_relationLoop (e : U → (ι →₀ ℤ)) (u : U) :
    (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (relationLoop G m e u)).hom 1 =
      (wedgeHomologyBasis G ι m).repr.symm (e u) :=
  (exists_wedgeLoop_class (e u)).choose_spec

variable (G m) in
/-- Free `G`-cells attached to the wedge along the translates of maps with the given classes. -/
def relationCells (e : U → (ι →₀ ℤ)) :
    EquivariantCells G (WedgeSpace G ι (m + 2)) (m + 3) where
  ι := Σ _ : U, G
  φ q := GenLoop.diskBoundaryMap (X := TopCat.of (WedgeSpace G ι (m + 2)))
    (relationLoop G m e q.1) ≫ TopCat.ofHom (constSMulMap (WedgeSpace G ι (m + 2)) q.2)
  smul_φ g q _ := smul_smul g q.2 _

variable (G m) in
/-- The space obtained from the wedge `⋁_ι S^{m+2}` by attaching free `G`-cells of dimension `m+3`
along maps with the given classes. -/
abbrev RelationSpace (e : U → (ι →₀ ℤ)) : Type := (relationCells G m e).Total

/-! ### The cell structure -/

section Cells

variable (e : U → (ι →₀ ℤ))

instance relationCWComplex : CWComplex (univ : Set (RelationSpace G m e)) :=
  (relationCells G m e).cwComplex (isEmpty_cell_wedgeSpace_of_le (m + 1))

theorem isCellularAction_relationSpace :
    IsCellularAction G (univ : Set (RelationSpace G m e)) :=
  (relationCells G m e).isCellularAction (isEmpty_cell_wedgeSpace_of_le (m + 1))
    (isCellularAction_wedgeSpace (m + 1))

theorem isEmpty_cell_relationSpace {k : ℕ} (h : k + 1 ≠ m + 2) (h' : k + 1 ≠ m + 3) :
    IsEmpty (cell (univ : Set (RelationSpace G m e)) (k + 1)) :=
  (relationCells G m e).isEmpty_cell_cwComplex (isEmpty_cell_wedgeSpace_of_le (m + 1)) h'
    (isEmpty_cell_wedgeSpace h)

/-- The stabilizers of the points outside the wedge are trivial. -/
theorem smul_ne_of_notMem_range_incl {x : RelationSpace G m e}
    (hx : x ∉ range (relationCells G m e).incl) {g : G} (hg : g • x = x) : g = 1 := by
  obtain ⟨q, hq⟩ := (relationCells G m e).exists_mem_openCellSet hx
  have h := (relationCells G m e).smul_eq_of_mem_openCellSet hq hg
  have h2 : g * q.2 = q.2 := congrArg Sigma.snd h
  simpa using h2

/-- If `G` is not trivial, all fixed points lie in the wedge. -/
theorem fixedPoints_relationSpace [Nontrivial G] {i : ι}
    (hi : MulAction.fixedPoints G ι = {i}) :
    MulAction.fixedPoints G (RelationSpace G m e) =
      range ((relationCells G m e).incl.comp (wedgeSphere (G := G) (m + 2) i)) := by
  rw [ContinuousMap.coe_comp, range_comp, ← fixedPoints_wedgeSpace hi]
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ range (relationCells G m e).incl
    · obtain ⟨y, rfl⟩ := h
      refine ⟨y, fun g ↦ (relationCells G m e).isClosedEmbedding_incl.injective ?_, rfl⟩
      rw [← EquivariantCells.smul_incl]
      exact hx g
    · obtain ⟨g, hg⟩ := exists_ne (1 : G)
      exact absurd (smul_ne_of_notMem_range_incl e h (hx g)) hg
  · rintro ⟨y, hy, rfl⟩ g
    rw [EquivariantCells.smul_incl, hy g]

/-- If the action on `ι` is free outside of its fixed points, so is the action on the space. -/
theorem stabilizer_relationSpace {i : ι} (hi : MulAction.fixedPoints G ι = {i})
    (hfree : ∀ j ≠ i, ∀ g : G, g • j = j → g = 1) {x : RelationSpace G m e}
    (hx : x ∉ range ((relationCells G m e).incl.comp (wedgeSphere (G := G) (m + 2) i))) {g : G}
    (hg : g • x = x) : g = 1 := by
  by_cases h : x ∈ range (relationCells G m e).incl
  · obtain ⟨y, rfl⟩ := h
    have hy : g • y = y := (relationCells G m e).isClosedEmbedding_incl.injective
      ((EquivariantCells.smul_incl _ g y).symm.trans hg)
    have hy' : y ∉ insert (wedgeBase G ι (m + 2)) ((wedgeCells G ι (m + 2)).openCellSet i) := by
      rw [← range_wedgeSphere]
      rintro ⟨s, rfl⟩
      exact hx ⟨s, rfl⟩
    have hyb : y ∉ range (wedgeCells G ι (m + 2)).incl := by
      rintro ⟨z, rfl⟩
      exact hy' (.inl wedgeBase_eq.symm)
    obtain ⟨j, hj⟩ := (wedgeCells G ι (m + 2)).exists_mem_openCellSet hyb
    refine hfree j ?_ g ((wedgeCells G ι (m + 2)).smul_eq_of_mem_openCellSet hj hy)
    rintro rfl
    exact hy' (.inr hj)
  · exact smul_ne_of_notMem_range_incl e h hg

end Cells

/-! ### Connectivity and homology -/

section Homology

variable (e : U → (ι →₀ ℤ))

variable (G m) in
/-- The base point of the space. -/
def relationBase : RelationSpace G m e := (relationCells G m e).incl (wedgeBase G ι (m + 2))

theorem subsingleton_homotopyGroup_relationSpace {k : ℕ} (hk : k < m + 2) :
    Subsingleton (HomotopyGroup (Fin k) (RelationSpace G m e) (relationBase G m e)) :=
  haveI := subsingleton_homotopyGroup_wedgeSpace (G := G) (ι := ι) hk
  haveI : T2Space (TopCat.of (WedgeSpace G ι (m + 2))) :=
    inferInstanceAs (T2Space (WedgeSpace G ι (m + 2)))
  (surjective_homotopyGroupMap_cellAttachmentIncl (relationCells G m e).φ (N := Fin k)
    (by simpa using hk.le) (wedgeBase G ι (m + 2))).subsingleton

instance simplyConnectedSpace_relationSpace : SimplyConnectedSpace (RelationSpace G m e) := by
  have : PathConnectedSpace (RelationSpace G m e) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (relationBase G m e)).2
      (subsingleton_homotopyGroup_relationSpace e (by omega))
  have h1 : Subsingleton (HomotopyGroup (Fin 1) (RelationSpace G m e) (relationBase G m e)) :=
    subsingleton_homotopyGroup_relationSpace e (by omega)
  have : Subsingleton (FundamentalGroup (RelationSpace G m e) (relationBase G m e)) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mp h1
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (relationBase G m e)

/-- The homology of the space vanishes in the degrees `k ≥ 1` in which there are no cells. -/
theorem isZero_intHomology_relationSpace {k : ℕ} (h : k + 1 ≠ m + 2) (h' : k + 1 ≠ m + 3) :
    IsZero ((intHomology (k + 1)).obj (TopCat.of (RelationSpace G m e))) :=
  haveI := isEmpty_cell_relationSpace (G := G) (m := m) e h h'
  ((Homeomorph.Set.univ (RelationSpace G m e)).symm.toHomotopyEquiv
    ).isZero_singularHomology_of_isEmpty_cell (ModuleCat.of ℤ ℤ) (k + 1)

variable (G m) in
/-- The class of an attaching map in the homology of the wedge. -/
def attachingClass (q : Σ _ : U, G) :
    (intHomology (m + 2)).obj (TopCat.of (WedgeSpace G ι (m + 2))) :=
  ((intHomology (m + 2)).map ((relationCells G m e).φ q)).hom
    ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (m + 2)).app (TopCat.diskBoundary.{0} (m + 3))
      ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (m + 2)).inv 1))

/-- The classes of the attaching maps are the translates of the given elements, up to a common
sign. -/
theorem exists_units_attachingClass :
    ∃ ε : ℤˣ, ∀ q : Σ _ : U, G, attachingClass G m e q =
      (wedgeHomologyBasis G ι m).repr.symm (ε • Finsupp.mapDomain (q.2 • ·) (e q.1)) := by
  obtain ⟨ε, hε⟩ := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz (m + 1)
  refine ⟨ε, fun q ↦ ?_⟩
  have h := hε (TopCat.of (WedgeSpace G ι (m + 2))) _ (relationLoop G m e q.1)
  rw [hurewicz_relationLoop] at h
  refine (ConcreteCategory.congr_hom ((intHomology (m + 2)).map_comp _ _) _).trans ?_
  refine (congrArg ((intHomology (m + 2)).map
    (TopCat.ofHom (constSMulMap (WedgeSpace G ι (m + 2)) q.2))).hom h).trans ?_
  have h3 := map_smul_wedgeHomologyBasis_repr_symm m q.2 (e q.1)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul, ← h3]
    exact congrArg _ (one_zsmul _)
  · rw [Units.neg_smul, one_smul, map_neg, ← h3, ← map_neg]
    exact congrArg _ (neg_one_zsmul _)

variable {e} {π : (ι →₀ ℤ) →ₗ[ℤ] ℤ}

/-- If the translates of the elements `e u` generate the kernel of a surjection `π : ℤ[ι] → ℤ`,
then the homology of the space in degree `m + 2` is identified with `ℤ` by `π`. -/
theorem exists_relationHomologyEquiv (hπ : Function.Surjective π)
    (hspan : Submodule.span ℤ (range fun p : G × U ↦ Finsupp.mapDomain (p.1 • ·) (e p.2)) =
      LinearMap.ker π) :
    ∃ q : (intHomology (m + 2)).obj (TopCat.of (RelationSpace G m e)) ≃ₗ[ℤ] ℤ, ∀ w,
      q (((intHomology (m + 2)).map (TopCat.ofHom (relationCells G m e).incl)).hom
        ((wedgeHomologyBasis G ι m).repr.symm w)) = π w := by
  obtain ⟨ε, hε⟩ := exists_units_attachingClass (G := G) (m := m) e
  let T := (wedgeHomologyBasis G ι m).repr.symm
  let f := ((intHomology (m + 2)).map (TopCat.ofHom (relationCells G m e).incl)).hom
  have hT2 : T2Space (TopCat.of (WedgeSpace G ι (m + 2))) :=
    inferInstanceAs (T2Space (WedgeSpace G ι (m + 2)))
  have hf : Function.Surjective f :=
    surjective_singularHomologyMap_cellAttachmentIncl (relationCells G m e).φ ℤ
  have hu (S : Submodule ℤ ((intHomology (m + 2)).obj (TopCat.of (WedgeSpace G ι (m + 2)))))
      (w : ι →₀ ℤ) : T (ε • w) ∈ S ↔ T w ∈ S := by
    rcases Int.units_eq_one_or ε with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, map_neg, neg_mem_iff]
  have hker : LinearMap.ker f = (LinearMap.ker π).map T.toLinearMap := by
    have hs : Submodule.span ℤ (range (attachingClass G m e)) =
        (LinearMap.ker π).map T.toLinearMap := by
      rw [← hspan, Submodule.map_span, ← range_comp]
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨q, rfl⟩
        rw [hε q]
        refine (hu _ _).2 (Submodule.subset_span ?_)
        exact mem_range_self (f := T ∘ fun p : G × U ↦ Finsupp.mapDomain (p.1 • ·) (e p.2))
          (q.2, q.1)
      · rintro _ ⟨p, rfl⟩
        have h := Submodule.subset_span (R := ℤ)
          (mem_range_self (f := attachingClass G m e) (⟨p.2, p.1⟩ : Σ _ : U, G))
        rw [hε] at h
        exact (hu _ _).1 h
    exact (ker_singularHomologyMap_cellAttachmentIncl (relationCells G m e).φ ℤ).trans hs
  let F : (ι →₀ ℤ) →ₗ[ℤ] (intHomology (m + 2)).obj (TopCat.of (RelationSpace G m e)) :=
    f ∘ₗ T.toLinearMap
  have hF : Function.Surjective F := hf.comp T.surjective
  have hFk : LinearMap.ker F = LinearMap.ker π := by
    rw [LinearMap.ker_comp, hker]
    exact Submodule.comap_map_eq_of_injective T.injective _
  refine ⟨(F.quotKerEquivOfSurjective hF).symm.trans
    ((Submodule.quotEquivOfEq _ _ hFk).trans (π.quotKerEquivOfSurjective hπ)), fun w ↦ ?_⟩
  have : (F.quotKerEquivOfSurjective hF).symm (F w) = Submodule.Quotient.mk w := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change (π.quotKerEquivOfSurjective hπ) ((Submodule.quotEquivOfEq _ _ hFk)
    ((F.quotKerEquivOfSurjective hF).symm (F w))) = π w
  rw [this]
  rfl

/-- If the translates of the elements `e u` are linearly independent, then the homology of the
space vanishes in the degree `m + 3` of the free cells. -/
theorem isZero_intHomology_relationSpace_top
    (hli : LinearIndependent ℤ fun p : G × U ↦ Finsupp.mapDomain (p.1 • ·) (e p.2)) :
    IsZero ((intHomology (m + 3)).obj (TopCat.of (RelationSpace G m e))) := by
  obtain ⟨ε, hε⟩ := exists_units_attachingClass (G := G) (m := m) e
  have hT2 : T2Space (TopCat.of (WedgeSpace G ι (m + 2))) :=
    inferInstanceAs (T2Space (WedgeSpace G ι (m + 2)))
  refine isZero_singularHomology_cellAttachment_of_linearIndependent (relationCells G m e).φ ℤ
    (isZero_intHomology_wedgeSpace (by omega)) ?_
  have h1 := ((hli.comp (fun q : Σ _ : U, G ↦ (q.2, q.1)) (by
      rintro ⟨u, g⟩ ⟨u', g'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl)).units_smul fun _ ↦ ε).map' (wedgeHomologyBasis G ι m).repr.symm.toLinearMap
    (LinearEquiv.ker _)
  have h2 : LinearIndependent ℤ (attachingClass G m e) := by
    rw [funext hε]
    exact h1
  exact h2

end Homology

end TopComb
