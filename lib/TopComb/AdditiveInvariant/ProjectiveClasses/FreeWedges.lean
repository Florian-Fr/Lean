module

public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.AdditiveInvariant.ProjectiveClasses.HomologyModules
public import TopComb.GCW.PrescribedFixedDegree.WedgeCells
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Wedges of free `G`-spheres

For a set `J` let `W = ⋁_J G⁺ ∧ S^{m+2}` (`PointedGSpace.freeWedge`). It is a pointed `G`-complex
(`PointedGSpace.freeWedgeComplex`), free away from the base point, and its reduced homology is
concentrated in degree `m + 2`, where it is the free `ℤ[G]`-module with basis `J`
(`PointedGSpace.freeWedgeBasis`). If `X` is a pointed `G`-space with trivial homotopy groups in
degrees less than `m + 2`, then every family of elements of `H̃_{m+2}(X; ℤ)` with index set `J` is
the image of this basis under a pointed `G`-map `W → X`
(`PointedGSpace.exists_freeWedge_hom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Topology.RelCWComplex Set
  TopComb.PointedGSpace TopComb.GTopPair
open scoped Topology.Homotopy unitInterval

namespace TopComb.PointedGSpace

variable {G : Type} [Group G]

/-! ### Reduced and absolute homology -/

section Absolute

variable [TopologicalSpace G]

/-- The reduced homology of a pointed `G`-space in positive degrees is the integral homology. -/
def absoluteEquiv (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ) :
    reducedHomology X (q + 1) ≃+ (intHomology (q + 1)).obj (TopCat.of X) :=
  haveI : ContractibleSpace (spacePair (⟨X, ptSub X⟩ : GTopPair G)).snd :=
    inferInstanceAs (ContractibleSpace ({X.pt} : Set X))
  (homologyModuleEquiv (⟨X, ptSub X⟩ : GTopPair G) (q + 1)).trans
    (asIso ((spacePair (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ (ModuleCat.of ℤ ℤ)
      (q + 1))).symm.toLinearEquiv.toAddEquiv

theorem π_absoluteEquiv (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ)
    (x : reducedHomology X (q + 1)) :
    (spacePair (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ (ModuleCat.of ℤ ℤ) (q + 1)
        (absoluteEquiv X q x) = homologyModuleEquiv (⟨X, ptSub X⟩ : GTopPair G) (q + 1) x := by
  have : ContractibleSpace (spacePair (⟨X, ptSub X⟩ : GTopPair G)).snd :=
    inferInstanceAs (ContractibleSpace ({X.pt} : Set X))
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id
    ((spacePair (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ (ModuleCat.of ℤ ℤ) (q + 1))) _

theorem injective_π_pointPair (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ) :
    Injective ((spacePair (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ
      (ModuleCat.of ℤ ℤ) (q + 1)) := by
  have : ContractibleSpace (spacePair (⟨X, ptSub X⟩ : GTopPair G)).snd :=
    inferInstanceAs (ContractibleSpace ({X.pt} : Set X))
  exact ((ConcreteCategory.isIso_iff_bijective _).1 (inferInstance : IsIso
    ((spacePair (⟨X, ptSub X⟩ : GTopPair G)).singularHomologyπ (ModuleCat.of ℤ ℤ) (q + 1)))).1

variable {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y]

theorem absoluteEquiv_map (f : X ⟶ Y) (q : ℕ) (x : reducedHomology X (q + 1)) :
    absoluteEquiv Y q (reducedHomologyMap f (q + 1) x) =
      ((intHomology (q + 1)).map (TopCat.ofHom ⟨(map f).1, (map f).1.continuous⟩)).hom
        (absoluteEquiv X q x) := by
  refine injective_π_pointPair Y q ((π_absoluteEquiv Y q _).trans ?_)
  refine (homologyModuleEquiv_map (pointPairMap f) (q + 1) x).trans ?_
  rw [← π_absoluteEquiv]
  exact ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality (spacePairMap (pointPairMap f)) (ModuleCat.of ℤ ℤ)
      (q + 1)).symm (absoluteEquiv X q x)

theorem absoluteEquiv_smul (q : ℕ) (g : G) (x : reducedHomology X (q + 1)) :
    absoluteEquiv X q (MonoidAlgebra.of ℤ G g • x) =
      ((intHomology (q + 1)).map (TopCat.ofHom (constSMulMap X g))).hom (absoluteEquiv X q x) := by
  refine injective_π_pointPair X q ((π_absoluteEquiv X q _).trans ?_)
  refine (homologyModuleEquiv_smul (⟨X, ptSub X⟩ : GTopPair G) (q + 1) g x).trans ?_
  rw [← π_absoluteEquiv]
  exact ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
    ((spaceAction (⟨X, ptSub X⟩ : GTopPair G)).toHom g) (ModuleCat.of ℤ ℤ) (q + 1)).symm
      (absoluteEquiv X q x)

end Absolute

/-! ### The wedge -/

variable (G) in
/-- **The wedge `⋁_J G⁺ ∧ S^{m+2}`** as a pointed `G`-space. -/
def freeWedge (J : Type) (m : ℕ) : PointedGSpace.{0} G :=
  ⟨WedgeSpace G (Σ _ : J, G) (m + 2), wedgeBase G _ (m + 2), smul_wedgeBase⟩

variable {J : Type} {m : ℕ}

instance [TopologicalSpace G] [DiscreteTopology G] : ContinuousSMul G (freeWedge G J m) :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦
    continuous_const_smul (T := WedgeSpace G (Σ _ : J, G) (m + 2)) g⟩

/-- The action on the wedge is free away from the base point. -/
theorem stabilizer_freeWedge (x : freeWedge G J m) (hx : x ≠ (freeWedge G J m).pt) :
    MulAction.stabilizer G x = ⊥ := by
  let E := wedgeCells G (Σ _ : J, G) (m + 2)
  have h : x ∉ range E.incl := by
    rintro ⟨y, rfl⟩
    exact hx wedgeBase_eq.symm
  obtain ⟨i, hi⟩ := E.exists_mem_openCellSet h
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have h2 : g * i.2 = i.2 := congrArg Sigma.snd (E.smul_eq_of_mem_openCellSet hi hg)
  simpa using h2

variable [TopologicalSpace G] [DiscreteTopology G]

variable (G J m) in
/-- The wedge as a pointed `G`-complex. -/
theorem exists_freeWedgeComplex : ∃ K : RelGCWComplex G (univ : Set (freeWedge G J m))
    {(freeWedge G J m).pt}, K.skeletonLT (m + 3) = univ := by
  let E := wedgeCells G (Σ _ : J, G) (m + 2)
  let W := WedgeSpace G (Σ _ : J, G) (m + 2)
  have hc := isCellularAction_wedgeSpace (G := G) (ι := Σ _ : J, G) (m + 1)
  have : ContinuousSMul G W := inferInstanceAs (ContinuousSMul G (freeWedge G J m))
  have hb : range E.incl = {wedgeBase G _ (m + 2)} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact wedgeBase_eq.symm
    · rintro rfl
      exact ⟨PUnit.unit, wedgeBase_eq.symm⟩
  have hs := hc.isSubcomplex (E := {wedgeBase G _ (m + 2)}) (subset_univ _) isClosed_singleton
    (by rintro g _ rfl; exact smul_wedgeBase g) fun n c ⟨x, hx, hx'⟩ ↦ by
      obtain rfl : x = _ := hx'
      obtain ⟨c, rfl⟩ :=
        (E.cwComplexCellEquiv (isEmpty_cell_punit_of_le (m + 1)) n).symm.surjective c
      rcases c with c | c
      · rw [← hb]
        exact (E.openCell_cwComplex_inl (isEmpty_cell_punit_of_le (m + 1)) n c).subset.trans
          (image_subset_range _ _)
      · obtain rfl : n = m + 2 := by
          by_contra hn
          exact (E.isEmpty_cell hn).false c
        exact absurd ((E.openCell_cwComplex_inr (isEmpty_cell_punit_of_le (m + 1)) c).subset hx)
          (wedgeBase_notMem_openCellSet _)
  refine ⟨hs.rel, eq_univ_of_univ_subset ?_⟩
  refine Subset.trans ?_ subset_union_right
  exact (skeletonLT_eq_complex_of_isEmpty_cell (C := (univ : Set W)) (m + 3) fun n hn ↦
    isEmpty_cell_wedgeSpace_of_le (m + 1) n hn).superset

/-! ### Maps of the wedge -/

variable {X : PointedGSpace.{0} G} [ContinuousSMul G X]

/-- The pointed `G`-map of the wedge given by a family of maps of the sphere. -/
def freeWedgeDesc (p : J → Ω^ (Fin (m + 2)) X X.pt) : freeWedge G J m ⟶ X :=
  let γ (i : Σ _ : J, G) : Ω^ (Fin (m + 2)) (TopCat.of X) X.pt :=
    GenLoop.map (constSMulMap X i.2) (X.smul_pt i.2) (p i.1)
  ⟨⟨(sphereWedgeLift γ).hom, fun g x ↦ by
    have h : TopCat.ofHom (constSMulMap (WedgeSpace G (Σ _ : J, G) (m + 2)) g) ≫
        sphereWedgeLift γ = sphereWedgeLift γ ≫ TopCat.ofHom (constSMulMap X g) := by
      refine sphereWedge_hom_ext ?_ fun i t ↦ ?_
      · refine (congrArg (sphereWedgeLift γ) (smul_wedgeBase g)).trans ?_
        refine (sphereWedgeLift_sphereWedgeBase γ).trans ?_
        exact ((congrArg (g • ·) (sphereWedgeLift_sphereWedgeBase γ)).trans (X.smul_pt g)).symm
      · have hl (j : Σ _ : J, G) (t) : sphereWedgeLift γ (wedgeLoop G (m + 2) j t) =
            j.2 • p j.1 t :=
          (GenLoop.map_apply _ _ _ t).symm.trans
            ((congrArg (fun q : Ω^ (Fin (m + 2)) (TopCat.of X) X.pt ↦ q t)
              (genLoopMap_sphereWedgeLift_sphereWedgeLoop γ j)).trans
                (GenLoop.map_apply _ _ _ t))
        have hg : g • wedgeLoop G (m + 2) i t = wedgeLoop G (m + 2) (g • i) t :=
          (GenLoop.map_apply _ _ _ t).symm.trans
            (congrArg (fun q : Ω^ (Fin (m + 2)) (WedgeSpace G (Σ _ : J, G) (m + 2)) _ ↦ q t)
              (map_smul_wedgeLoop g i))
        refine (congrArg (sphereWedgeLift γ) hg).trans ((hl _ t).trans ?_)
        exact (mul_smul g i.2 _).trans (congrArg (g • ·) (hl i t)).symm
    exact ConcreteCategory.congr_hom h x⟩, sphereWedgeLift_sphereWedgeBase γ⟩

omit [DiscreteTopology G] in
theorem map_freeWedgeDesc_wedgeLoop (p : J → Ω^ (Fin (m + 2)) X X.pt) (j : J) :
    GenLoop.map (⟨(map (freeWedgeDesc (G := G) p)).1, (map (freeWedgeDesc p)).1.continuous⟩ :
      C(WedgeSpace G (Σ _ : J, G) (m + 2), X)) (map (freeWedgeDesc p)).2
        (wedgeLoop G (m + 2) (⟨j, 1⟩ : Σ _ : J, G)) = p j := by
  let γ (i : Σ _ : J, G) : Ω^ (Fin (m + 2)) (TopCat.of X) X.pt :=
    GenLoop.map (constSMulMap X i.2) (X.smul_pt i.2) (p i.1)
  refine (genLoopMap_sphereWedgeLift_sphereWedgeLoop γ (⟨j, 1⟩ : Σ _ : J, G)).trans ?_
  ext t
  exact (GenLoop.map_apply _ _ _ t).trans (one_smul G (p j t))

/-! ### The homology of the wedge -/

variable (G J m) in
/-- The homology of the wedge in degree `m + 2` as an absolute group. -/
def freeWedgeEquiv : reducedHomology (freeWedge G J m) (m + 2) ≃+
    (intHomology (m + 2)).obj (TopCat.of (WedgeSpace G (Σ _ : J, G) (m + 2))) :=
  absoluteEquiv (freeWedge G J m) (m + 1)

/-- The class of the sphere with index `j`. -/
def freeWedgeClass (j : J) : reducedHomology (freeWedge G J m) (m + 2) :=
  (freeWedgeEquiv G J m).symm (wedgeHomologyBasis G (Σ _ : J, G) m ⟨j, 1⟩)

variable (G J m) in
/-- The coordinates of the homology of the wedge with respect to the spheres. -/
def freeWedgeCoord : reducedHomology (freeWedge G J m) (m + 2) ≃+ ((Σ _ : J, G) →₀ ℤ) :=
  (freeWedgeEquiv G J m).trans (wedgeHomologyBasis G (Σ _ : J, G) m).repr.toAddEquiv

theorem freeWedgeCoord_smul (j : J) (g : G) :
    freeWedgeCoord G J m (MonoidAlgebra.of ℤ G g • freeWedgeClass j) = .single ⟨j, g⟩ 1 := by
  have h : freeWedgeEquiv G J m (MonoidAlgebra.of ℤ G g • freeWedgeClass j) =
      wedgeHomologyBasis G (Σ _ : J, G) m ⟨j, g⟩ := by
    refine (absoluteEquiv_smul (m + 1) g _).trans ?_
    refine (congrArg _ ((freeWedgeEquiv G J m).apply_symm_apply _)).trans ?_
    refine (map_smul_wedgeHomologyBasis m g (⟨j, 1⟩ : Σ _ : J, G)).trans ?_
    exact congrArg _ (Sigma.ext rfl (heq_of_eq (mul_one g)))
  exact (congrArg _ h).trans (Module.Basis.repr_self _ _)

theorem freeWedgeCoord_linearCombination (c : J →₀ ℤ[G]) (j : J) (g : G) :
    freeWedgeCoord G J m (Finsupp.linearCombination ℤ[G] freeWedgeClass c) ⟨j, g⟩ =
      (c j).coeff g := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, Finsupp.add_apply, hc, hd]; simp
  | single i a =>
    rw [Finsupp.linearCombination_single]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_smul, map_add, Finsupp.add_apply, ha, hb]; simp
    | single h z =>
      have hz : (MonoidAlgebra.single h z : ℤ[G]) = z • MonoidAlgebra.of ℤ G h := by simp
      rw [hz, smul_assoc, map_zsmul, freeWedgeCoord_smul]
      by_cases hi : i = j
      · subst hi
        by_cases hg : h = g
        · subst hg
          simp
        · simp [hg]
      · simp [hi]

variable (G J m) in
/-- **The homology of the wedge**: the free module over the group ring with basis the classes of the
spheres. -/
def freeWedgeBasis : Module.Basis J ℤ[G] (reducedHomology (freeWedge G J m) (m + 2)) :=
  .mk (v := freeWedgeClass) (by
    rw [linearIndependent_iff]
    intro c hc
    ext j g
    have h := freeWedgeCoord_linearCombination (m := m) c j g
    rw [hc, map_zero] at h
    exact h.symm) (by
    intro x _
    obtain ⟨w, rfl⟩ := (freeWedgeCoord G J m).symm.surjective x
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add v w hv hw => rw [map_add]; exact add_mem (hv trivial) (hw trivial)
    | single i z =>
      have h : (freeWedgeCoord G J m).symm (.single i z) =
          z • MonoidAlgebra.of ℤ G i.2 • freeWedgeClass i.1 := by
        rw [AddEquiv.symm_apply_eq, map_zsmul, freeWedgeCoord_smul]
        simp
      rw [h]
      exact zsmul_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i.1))) z)

@[simp]
theorem freeWedgeBasis_apply (j : J) :
    freeWedgeBasis G J m j = freeWedgeClass j := Module.Basis.mk_apply _ _ _

omit [DiscreteTopology G] in
/-- If the homotopy groups of `X` vanish in degrees less than `n`, then so does the reduced
homology. -/
theorem subsingleton_reducedHomology_of_homotopyGroup {n : ℕ}
    (hX : ∀ k < n, Subsingleton (HomotopyGroup (Fin k) X X.pt)) {q : ℕ} (hq : q < n) :
    Subsingleton (reducedHomology X q) := by
  rcases q with _ | q
  · have : PathConnectedSpace X :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero X.pt).2 (hX 0 hq)
    have : PathConnectedSpace (spacePair (⟨X, ptSub X⟩ : GTopPair G)).fst := this
    have : Nonempty (spacePair (⟨X, ptSub X⟩ : GTopPair G)).snd := ⟨⟨X.pt, rfl⟩⟩
    have := ModuleCat.subsingleton_of_isZero (TopPair.isZero_singularHomology_zero
      (spacePair (⟨X, ptSub X⟩ : GTopPair G)) (ModuleCat.of ℤ ℤ))
    exact (homologyModuleEquiv (⟨X, ptSub X⟩ : GTopPair G) 0).injective.subsingleton
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of X) hX ℤ
        (Nat.succ_ne_zero q) hq)
    exact (absoluteEquiv X q).injective.subsingleton

/-- The reduced homology of the wedge vanishes in the degrees different from `m + 2`. -/
theorem subsingleton_reducedHomology_freeWedge {q : ℕ} (hq : q ≠ m + 2) :
    Subsingleton (reducedHomology (freeWedge G J m) q) := by
  rcases hq.lt_or_gt with h | h
  · exact subsingleton_reducedHomology_of_homotopyGroup (X := freeWedge G J m)
      (fun k hk ↦ subsingleton_homotopyGroup_wedgeSpace hk) h
  · obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by lia⟩
    have : Subsingleton ((intHomology (q + 1)).obj (TopCat.of (freeWedge G J m))) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_intHomology_wedgeSpace (G := G) (ι := Σ _ : J, G) (n := m + 1) h)
    exact (absoluteEquiv (freeWedge G J m) q).injective.subsingleton

/-- **Realization**: if the homotopy groups of `X` vanish in degrees less than `m + 2`, then every
family of elements of `H̃_{m+2}(X)` is the image of the basis under a map of the wedge. -/
theorem exists_freeWedge_hom
    (hX : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) X X.pt))
    (x : J → reducedHomology X (m + 2)) :
    ∃ f : freeWedge G J m ⟶ X, ∀ j, reducedHomologyMap f (m + 2) (freeWedgeClass j) = x j := by
  have h (j : J) : ∃ p : Ω^ (Fin (m + 2)) X X.pt,
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 = absoluteEquiv X (m + 1) (x j) := by
    obtain ⟨a, ha⟩ := (HomotopyGroup.hurewiczAddEquiv hX).surjective (absoluteEquiv X (m + 1) (x j))
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
    refine ⟨p, ?_⟩
    rw [← ha, ← HomotopyGroup.hurewiczAddEquiv_ofMul_mk hX]
    exact congrArg _ (congrArg Additive.ofMul hp)
  choose p hp using h
  refine ⟨freeWedgeDesc p, fun j ↦ (absoluteEquiv X (m + 1)).injective ?_⟩
  refine (absoluteEquiv_map (freeWedgeDesc p) (m + 1) _).trans ?_
  refine (congrArg _ (((freeWedgeEquiv G J m).apply_symm_apply _).trans
    (wedgeHomologyBasis_apply m _))).trans (Eq.trans ?_ (hp j))
  have h := GenLoop.hurewicz_map (ModuleCat.of ℤ ℤ) (⟨(map (freeWedgeDesc (G := G) p)).1,
    (map (freeWedgeDesc p)).1.continuous⟩ : C(WedgeSpace G (Σ _ : J, G) (m + 2), X))
      (map (freeWedgeDesc p)).2 (wedgeLoop G (m + 2) (⟨j, 1⟩ : Σ _ : J, G))
  rw [map_freeWedgeDesc_wedgeLoop] at h
  exact (ConcreteCategory.congr_hom h (1 : ℤ)).symm

end TopComb.PointedGSpace
