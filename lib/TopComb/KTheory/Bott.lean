module

public import TopComb.KTheory.BottDifference
public import TopComb.KTheory.BottClutching
public import TopComb.KTheory.Clutching.Generation
public import TopComb.KTheory.Thom

@[expose] public section

/-!
# The product form of complex Bott periodicity

For a compact Hausdorff space `X`, the classes `1` and `[H] - 1` form a basis of
`K(X × S²)` over `K(X)`. Here `H` is the bundle clutched by the coordinate of the circle.
The proof detects its coefficient in the relative K-group of the trivial complex line bundle,
using the Thom isomorphism. See Atiyah, *K-Theory*, §2.2, and Atiyah–Bott,
*On the periodicity theorem for complex vector bundles* (1964).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker

namespace Bott

variable (X : Type) [TopologicalSpace X]

/-- The trivial complex line, represented by the one-dimensional identity projection. -/
abbrev line : Proj X 1 := Proj.one X 1

theorem line_isLine : (line X).IsLine := by
  intro x
  refine ⟨fun _ => 1, by simp [dotProduct], ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  simp [line, Proj.one_apply, rankOne, vecMulVec]

theorem norm_sphVec (s : (line X).sphereBundle) : ‖Proj.sphVec s 0‖ = 1 := by
  have h : ‖s.1.2‖ ^ 2 = ‖Proj.sphVec s 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rw [s.2.2, one_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

/-- The unit complex number in the sphere bundle of the trivial line. -/
def circleCoord : C((line X).sphereBundle, Circle) where
  toFun s := ⟨Proj.sphVec s 0, mem_sphere_zero_iff_norm.2 (norm_sphVec X s)⟩
  continuous_toFun :=
    ((continuous_apply 0).comp Proj.continuous_sphVec).subtype_mk _

@[simp]
theorem circleCoord_coe (s : (line X).sphereBundle) :
    (circleCoord X s : ℂ) = Proj.sphVec s 0 := rfl

/-- The suspension parametrization on the radial cylinder of the trivial line. -/
def cylinderMap : C(unitInterval × (line X).sphereBundle, X × Sphere2) :=
  ⟨fun q => (q.2.1.1, suspPt (q.1, circleCoord X q.2)), by
    exact ((line X).sphereProj.continuous.comp continuous_snd).prodMk
      (suspPt.continuous.comp (continuous_fst.prodMk
        ((circleCoord X).continuous.comp continuous_snd)))⟩

variable [CompactSpace X] [T2Space X]

theorem exists_discMap :
    ∃ F : C((line X).discBundle, X × Sphere2),
      ∀ q, F ((line X).radial q) = cylinderMap X q := by
  apply Proj.exists_radial_lift (line_isLine X)
  intro s s' h
  change (s.1.1, suspPt (0, circleCoord X s)) = (s'.1.1, suspPt (0, circleCoord X s'))
  simpa only [suspPt_zero] using congrArg (fun x : X => (x, suspPt (0, 1))) h

/-- The disc quotient whose boundary is the north section of `X × S²`. -/
def discMap : C((line X).discBundle, X × Sphere2) := (exists_discMap X).choose

theorem discMap_radial (q : unitInterval × (line X).sphereBundle) :
    discMap X ((line X).radial q) = cylinderMap X q := (exists_discMap X).choose_spec q

theorem discMap_fst (d : (line X).discBundle) : (discMap X d).1 = d.1.1 := by
  obtain ⟨q, rfl⟩ := Proj.radial_surjective (line_isLine X) d
  rw [discMap_radial]
  rfl

/-- The north section composed with the disc-bundle projection. -/
def northMap : C((line X).discBundle, X × Sphere2) :=
  ⟨fun d => (d.1.1, suspPt (1, 1)),
    (line X).discProj.continuous.prodMk continuous_const⟩

theorem discMap_eq_northMap :
    Set.EqOn (discMap X) (northMap X) (line X).discRel := by
  intro d hd
  let s : (line X).sphereBundle := ⟨d.1, hd⟩
  have h : (line X).radial (1, s) = d := Subtype.ext (by simp [Proj.radial, s])
  rw [← h, discMap_radial]
  exact Prod.ext rfl (suspPt_one _)

/-- The relative class obtained by collapsing the boundary of the complex disc. -/
def detector : K (X × Sphere2) →+ KRel (line X).discBundle (line X).discRel :=
  differenceHom (discMap X) (northMap X) (discMap_eq_northMap X)

theorem sphereFst_comp_discMap : (sphereFst X).comp (discMap X) = (line X).discProj := by
  ext d
  exact discMap_fst X d

theorem detector_pull (a : K X) : detector X (pull (sphereFst X) a) = 0 := by
  apply differenceHom_eq_zero_of_pull
  ext d
  exact discMap_fst X d

theorem detector_mul_pull (a : K X) (b : K (X × Sphere2)) :
    detector X (pull (sphereFst X) a * b) =
      pull (line X).discProj a • detector X b := by
  have h : (sphereFst X).comp (discMap X) = (sphereFst X).comp (northMap X) := by
    ext d
    exact discMap_fst X d
  simpa only [detector, sphereFst_comp_discMap] using
    differenceHom_mul_pull (discMap X) (northMap X) (discMap_eq_northMap X)
      (sphereFst X) h a b

/-- The standard clutching path on the radial cylinder. -/
def pathCylinder : C(unitInterval × (line X).sphereBundle, Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) :=
  (bottClutch X).path.comp
    ⟨fun q => (q.2.1.1, q.1, circleCoord X q.2),
      ((line X).sphereProj.continuous.comp continuous_snd).prodMk
        (continuous_fst.prodMk ((circleCoord X).continuous.comp continuous_snd))⟩

theorem exists_pathLift :
    ∃ F : C((line X).discBundle, Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ),
      ∀ q, F ((line X).radial q) = pathCylinder X q := by
  apply Proj.exists_radial_lift (line_isLine X)
  intro s s' _
  exact ((bottClutch X).path_zero _ _).trans ((bottClutch X).path_zero _ _).symm

/-- The unitary trivialization of the Bott projection over the complex disc. -/
def pathLift : C((line X).discBundle, Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) :=
  (exists_pathLift X).choose

theorem pathLift_radial (q : unitInterval × (line X).sphereBundle) :
    pathLift X ((line X).radial q) = pathCylinder X q := (exists_pathLift X).choose_spec q

theorem pathLift_unitary (d : (line X).discBundle) :
    (pathLift X d)ᴴ * pathLift X d = 1 := by
  obtain ⟨q, rfl⟩ := Proj.radial_surjective (line_isLine X) d
  rw [pathLift_radial]
  exact bottClutch_path_unitary X _

theorem bottClutch_discMap (d : (line X).discBundle) :
    (bottClutch X).idem (discMap X d) =
      pathLift X d * trivBase X Unit d.1.1 * (pathLift X d)ᴴ := by
  obtain ⟨⟨t, s⟩, rfl⟩ := Proj.radial_surjective (line_isLine X) d
  rw [discMap_radial, pathLift_radial]
  change (bottClutch X).idem (suspMap X (s.1.1, t, circleCoord X s)) = _
  rw [ClutchPath.idem_suspMap, ClutchPath.cyl_apply,
    Matrix.inv_eq_left_inv (bottClutch_path_unitary X _)]
  rfl

theorem bottClutch_northMap (d : (line X).discBundle) :
    (bottClutch X).idem (northMap X d) = trivBase X Unit d.1.1 := by
  change (bottClutch X).idem (suspMap X (d.1.1, 1, 1)) = _
  rw [ClutchPath.idem_suspMap, ClutchPath.cyl_one]
  rfl

variable {X}

/-- The first coordinate of the two-dimensional ambient space of the Bott projection. -/
def inclCol : Matrix (Unit ⊕ Unit) (Fin 1) ℂ := fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i

theorem inclCol_left : inclColᴴ * inclCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [inclCol, Matrix.mul_apply, Fintype.sum_sum_type]

omit [CompactSpace X] [T2Space X] in
theorem inclCol_right (x : X) : inclCol * inclColᴴ = trivBase X Unit x := by
  ext i j
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp [inclCol, Matrix.mul_apply, trivBase, IdemFamily.blockDiag_apply, Matrix.fromBlocks]

omit [CompactSpace X] [T2Space X] in
theorem trivBase_mul_inclCol (x : X) : trivBase X Unit x * inclCol = inclCol := by
  rw [← inclCol_right x, Matrix.mul_assoc, inclCol_left, Matrix.mul_one]

variable (X)

theorem pathLift_boundary_inclCol (a : (line X).discRel) :
    pathLift X a * inclCol = inclCol * (thomSIso (line_isLine X)).U
      ((line X).discRelToSphere a) := by
  let s := (line X).discRelToSphere a
  have h : (line X).radial (1, s) = a.1 := by
    apply Subtype.ext
    change (s.1.1, (1 : ℝ) • s.1.2) = a.1.1
    rw [one_smul]
    rfl
  rw [← h, pathLift_radial]
  change (clutch (bottFun X) bottFun_det_ne_zero).path (s.1.1, 1, circleCoord X s) *
    inclCol = _
  rw [clutch_path_one]
  ext i j
  fin_cases j
  rcases i with ⟨⟩ | ⟨⟩ <;>
    simp [inclCol, Matrix.mul_apply, Fintype.sum_sum_type, bottFun, Matrix.fromBlocks,
      thomSIso, unitCol, circleCoord_coe, s]

theorem thom_iso_difference :
    (thomSIso (line_isLine X)).toTriple.Iso
      (Triple.difference (discMap X) (northMap X) (discMap_eq_northMap X)
        (bottClutch X).idem.toFun (bottClutch X).idem.mul_self
        bottClutch_idem_conjTranspose) := by
  refine ⟨fun d => pathLift X d * inclCol, fun _ => inclCol,
    (pathLift X).continuous.matrix_mul continuous_const, continuous_const,
    fun d => ?_, fun d => ?_, fun _ => inclCol_left, fun d => ?_, fun a => ?_⟩
  · change (pathLift X d * inclCol)ᴴ * (pathLift X d * inclCol) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pathLift X d)ᴴ,
      pathLift_unitary, Matrix.one_mul, inclCol_left]
  · change pathLift X d * inclCol * (pathLift X d * inclCol)ᴴ =
      (bottClutch X).idem (discMap X d)
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc inclCol,
      inclCol_right d.1.1, ← Matrix.mul_assoc, bottClutch_discMap]
  · change inclCol * inclColᴴ = (bottClutch X).idem (northMap X d)
    rw [inclCol_right d.1.1, bottClutch_northMap]
  · change (bottClutch X).idem (discMap X a) * (pathLift X a * inclCol) = _
    rw [discMap_eq_northMap X a.2, bottClutch_northMap, pathLift_boundary_inclCol,
      ← Matrix.mul_assoc, trivBase_mul_inclCol]
    rfl

theorem detector_bottK : detector X (bottK X) = thomClass (line_isLine X) := by
  let e := (bottClutch X).idem
  have hp : e.toProj = Proj.ofReindex (Fintype.equivFin (Unit ⊕ Unit)) e.toFun
      e.continuous e.mul_self bottClutch_idem_conjTranspose := by
    apply Proj.ext
    intro q
    change Matrix.reindex _ _ (e.kaplansky q) = Matrix.reindex _ _ (e q)
    rw [IdemFamily.kaplansky_eq_self e bottClutch_idem_conjTranspose]
  change differenceHom (discMap X) (northMap X) (discMap_eq_northMap X) e.toProj.toK = _
  rw [hp, differenceHom_ofReindex]
  exact Triple.cls_eq_of_iso (thom_iso_difference X).symm

theorem detector_one : detector X 1 = 0 := by simpa using detector_pull X 1

theorem detector_bottK_sub_one :
    detector X (bottK X - 1) = thomClass (line_isLine X) := by
  rw [map_sub, detector_bottK, detector_one, sub_zero]

end Bott

variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The two coefficients of the basis `1, [H] - 1` in product Bott periodicity. -/
def bottSplitHom : K X × K X →+ K (X × Sphere2) where
  toFun ab := pull (sphereFst X) ab.1 + pull (sphereFst X) ab.2 * (bottK X - 1)
  map_zero' := by simp
  map_add' ab cd := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel

theorem bottSplitHom_apply (a b : K X) :
    bottSplitHom X (a, b) = pull (sphereFst X) a + pull (sphereFst X) b * (bottK X - 1) :=
  rfl

theorem bottSplitHom_surjective : Function.Surjective (bottSplitHom X) := by
  intro y
  obtain ⟨a, b, rfl⟩ := K_prod_sphere_generated y
  refine ⟨(a + b, b), ?_⟩
  rw [bottSplitHom_apply, map_add]
  ring

theorem detector_bottSplitHom (a b : K X) :
    Bott.detector X (bottSplitHom X (a, b)) = thomHom (Bott.line_isLine X) b := by
  rw [bottSplitHom_apply, map_add, Bott.detector_pull, zero_add, Bott.detector_mul_pull,
    Bott.detector_bottK_sub_one, thomHom_apply]

omit [CompactSpace X] [T2Space X] in
theorem pull_sphereFst_injective : Function.Injective (pull (sphereFst X)) := by
  let s : C(X, X × Sphere2) := ⟨fun x => (x, suspPt (1, 1)),
    continuous_id.prodMk continuous_const⟩
  have hs : (sphereFst X).comp s = ContinuousMap.id X := rfl
  have h : (pull s).comp (pull (sphereFst X)) = RingHom.id (K X) := by
    rw [← pull_comp, hs, pull_id]
  exact Function.LeftInverse.injective fun a => DFunLike.congr_fun h a

theorem bottSplitHom_injective : Function.Injective (bottSplitHom X) := by
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨a, b⟩ hab
  have hb : b = 0 := by
    apply thomHom_injective (Bott.line_isLine X)
    rw [map_zero, ← detector_bottSplitHom, hab, map_zero]
  have ha : a = 0 := by
    apply pull_sphereFst_injective X
    simpa [bottSplitHom_apply, hb] using hab
  exact Prod.ext ha hb

/-- **Product Bott periodicity** (Atiyah, *K-Theory*, Theorem 2.2.1): every class on
`X × S²` has unique coefficients in the basis `1, [H] - 1` over `K(X)`. -/
theorem bottSplitHom_bijective : Function.Bijective (bottSplitHom X) :=
  ⟨bottSplitHom_injective X, bottSplitHom_surjective X⟩

/-- The additive equivalence `K(X) × K(X) ≃ K(X × S²)` of product Bott periodicity
(Atiyah, *K-Theory*, Theorem 2.2.1). -/
def bottSplitEquiv : K X × K X ≃+ K (X × Sphere2) :=
  AddEquiv.ofBijective (bottSplitHom X) (bottSplitHom_bijective X)

theorem bottSplitEquiv_apply (a b : K X) :
    bottSplitEquiv X (a, b) =
      pull (sphereFst X) a + pull (sphereFst X) b * (bottK X - 1) := rfl

/-- The unique expression in the product Bott basis (Atiyah, *K-Theory*, Theorem 2.2.1). -/
theorem bottSplit_unique (y : K (X × Sphere2)) :
    ∃! ab : K X × K X,
      y = pull (sphereFst X) ab.1 + pull (sphereFst X) ab.2 * (bottK X - 1) := by
  refine ⟨(bottSplitEquiv X).symm y, ?_, fun ab hab => ?_⟩
  · exact ((bottSplitEquiv X).apply_symm_apply y).symm
  · apply bottSplitHom_injective X
    exact hab.symm.trans ((bottSplitEquiv X).apply_symm_apply y).symm

variable {X} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

theorem pull_bottK (f : C(X, Y)) :
    pull (f.prodMap (ContinuousMap.id Sphere2)) (bottK Y) = bottK X := by
  rw [bottK_eq_pull (X := Y), ← RingHom.comp_apply, ← pull_comp]
  exact (bottK_eq_pull (X := X)).symm

/-- Naturality of the product Bott coefficients under a map of the base space
(Atiyah, *K-Theory*, §2.2). -/
theorem bottSplitHom_natural (f : C(X, Y)) (a b : K Y) :
    pull (f.prodMap (ContinuousMap.id Sphere2)) (bottSplitHom Y (a, b)) =
      bottSplitHom X (pull f a, pull f b) := by
  rw [bottSplitHom_apply, map_add, map_mul, map_sub, map_one, pull_bottK,
    bottSplitHom_apply]
  have h (c : K Y) :
      pull (f.prodMap (ContinuousMap.id Sphere2)) (pull (sphereFst Y) c) =
        pull (sphereFst X) (pull f c) := by
    rw [← RingHom.comp_apply, ← pull_comp, ← RingHom.comp_apply, ← pull_comp]
    rfl
  rw [h a, h b]

end TopComb.KTheory
