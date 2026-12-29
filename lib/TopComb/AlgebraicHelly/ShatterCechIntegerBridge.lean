module

public import TopComb.AlgebraicHelly.ShatterCechCube

/-! # Natural and integer coefficient diagram comparison

The integer-degree zero extension evaluates to the original
natural-degree diagram, including both restriction and coboundary.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopComb.Leray.ShatterKoszul

namespace TopComb.AlgebraicHelly.ShatterNatRestrictionCochains
universe u v w

variable {ι : Type u} {F : Type v} [Field F]
variable (C : ShatterNatRestrictionCochains.{u,v,w} ι F)

/-- Evaluation on the single supported natural degree in the integer
extension, a natural map of restriction diagrams. -/
def integerEvalHom (k : ℕ) : RestrictionDiagram.Hom (C.integerDiagram k) (C.Dnat k) where
  app S := (C.integerDegreeEquiv k S).toLinearMap
  naturality _ _ := rfl

/-- The inverse inclusion into the integer extension. -/
def integerLiftHom (k : ℕ) : RestrictionDiagram.Hom (C.Dnat k) (C.integerDiagram k) where
  app S := (C.integerDegreeEquiv k S).symm.toLinearMap
  naturality := by
    intro S T h x
    apply (C.integerDegreeEquiv k T).injective
    change (C.integerDegreeEquiv k T) ((C.integerDegreeEquiv k T).symm
      ((C.Dnat k).res h x)) =
      (C.integerEvalHom k).app T ((C.integerDiagram k).res h ((C.integerDegreeEquiv k S).symm x))
    rw [LinearEquiv.apply_symm_apply]
    have hh := (C.integerEvalHom k).naturality h ((C.integerDegreeEquiv k S).symm x)
    change _ = (C.Dnat k).res h ((C.integerDegreeEquiv k S) ((C.integerDegreeEquiv k S).symm x)) at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm

@[simp] theorem integerEvalHom_lift (k : ℕ) (S : Finset ι) (x : (C.Dnat k).V S) :
    (C.integerEvalHom k).app S ((C.integerLiftHom k).app S x) = x :=
  (C.integerDegreeEquiv k S).apply_symm_apply x

@[simp] theorem integerLiftHom_eval (k : ℕ) (S : Finset ι) (x : C.integerDegree k S) :
    (C.integerLiftHom k).app S ((C.integerEvalHom k).app S x) = x :=
  (C.integerDegreeEquiv k S).symm_apply_apply x

/-- The cochain extension in any integer degree mapped back to the
unique natural degree in which it is supported. -/
def integerEvalAt {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q) :
    RestrictionDiagram.Hom (C.integerDiagram q) (C.Dnat k) :=
  hk ▸ C.integerEvalHom k

/-- Inverse of arbitrary-index evaluation, used to avoid transports when
the degree has been arithmetically reindexed. -/
def integerLiftAt {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q) :
    RestrictionDiagram.Hom (C.Dnat k) (C.integerDiagram q) :=
  hk ▸ C.integerLiftHom k

@[simp] theorem integerEvalAt_lift {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q)
    (S : Finset ι) (x : (C.Dnat k).V S) :
    (C.integerEvalAt k hk).app S ((C.integerLiftAt k hk).app S x) = x := by
  subst q
  exact C.integerEvalHom_lift k S x

@[simp] theorem integerLiftAt_eval {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q)
    (S : Finset ι) (x : C.integerDegree q S) :
    (C.integerLiftAt k hk).app S ((C.integerEvalAt k hk).app S x) = x := by
  subst q
  exact C.integerLiftHom_eval k S x

theorem integerEvalAt_apply {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q)
    (S : Finset ι) (x : C.integerDegree q S) :
    (C.integerEvalAt k hk).app S x = x.val k := by
  subst q
  rfl

/-- Evaluation commutes with the degree-increasing differential. -/
theorem integerEvalAt_d {q : ℤ} (k : ℕ) (hk : (k+1 : ℕ) = q)
    (hk' : (k : ℤ)=q-1) (S : Finset ι) (x : C.integerDegree (q-1) S) :
    (C.integerEvalAt (k+1) (by exact hk)).app S ((C.integerDifferential q).app S x) =
      (C.dNat k).app S ((C.integerEvalAt k hk').app S x) := by
  calc
    _ = (((C.integerDifferential q).app S x : C.integerDegree q S).val (k+1)) :=
      C.integerEvalAt_apply (k+1) hk S _
    _ = (C.dNat k).app S (x.val k) := rfl
    _ = _ := congrArg ((C.dNat k).app S) (C.integerEvalAt_apply k hk' S x).symm

section Cubes

variable [DecidableEq ι]

/-- Evaluation in integer degree and its inverse give bijections
of the complementary-cube grade, preserving the support and cardinality. -/
def integerCubeGradeEquiv {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q)
    (T R : Finset ι) (p : ℕ) :
    (C.integerDiagram q).cubeGrade T R p ≃ₗ[F] (C.Dnat k).cubeGrade T R p where
  toFun x := ⟨(C.integerEvalAt k hk).mapCube R x.val,
    (C.integerEvalAt k hk).mapCube_mem_grade x.property⟩
  invFun x := ⟨(C.integerLiftAt k hk).mapCube R x.val,
    (C.integerLiftAt k hk).mapCube_mem_grade x.property⟩
  left_inv x := by
    apply Subtype.ext
    funext s
    exact C.integerLiftAt_eval k hk _ _
  right_inv x := by
    apply Subtype.ext
    funext s
    exact C.integerEvalAt_lift k hk _ _
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)

/-- Evaluation commutes with the horizontal complementary-cube map. -/
theorem integerCubeGradeEquiv_horizontal {q : ℤ} (k : ℕ) (hk : (k : ℤ)=q)
    (T R : Finset ι) (p : ℕ) (x : (C.integerDiagram q).cubeGrade T R p) :
    C.integerCubeGradeEquiv k hk T R (p+1)
      ⟨(C.integerDiagram q).strandD T R x.val,
        (C.integerDiagram q).strandD_mem_cubeGrade x.property⟩ =
    ⟨(C.Dnat k).strandD T R (C.integerCubeGradeEquiv k hk T R p x).val,
      (C.Dnat k).strandD_mem_cubeGrade
        (C.integerCubeGradeEquiv k hk T R p x).property⟩ := by
  apply Subtype.ext
  exact (C.integerEvalAt k hk).mapCube_strandD T R x.val

/-- Evaluation commutes with the vertical complementary-cube map. -/
theorem integerCubeGradeEquiv_vertical {q : ℤ} (k : ℕ) (hk : (k+1 : ℕ) = q)
    (hk' : (k : ℤ)=q-1) (T R : Finset ι) (p : ℕ)
    (x : (C.integerDiagram (q-1)).cubeGrade T R p) :
    C.integerCubeGradeEquiv (k+1) (by exact hk) T R p
      ⟨(C.integerDifferential q).mapCube R x.val,
        (C.integerDifferential q).mapCube_mem_grade x.property⟩ =
    ⟨(C.dNat k).mapCube R (C.integerCubeGradeEquiv k hk' T R p x).val,
      (C.dNat k).mapCube_mem_grade
        (C.integerCubeGradeEquiv k hk' T R p x).property⟩ := by
  apply Subtype.ext
  funext s
  exact C.integerEvalAt_d k hk hk' _ _

/-- All complementary-cube vector spaces in negative vertical
degree are zero. -/
theorem integerCubeGrade_negative (q : ℤ) (hq : q < 0) (T R : Finset ι) (p : ℕ) :
    Subsingleton ((C.integerDiagram q).cubeGrade T R p) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  funext s
  exact (C.integerDegree_negative q hq (s ∪ R)).elim _ _

end Cubes

end TopComb.AlgebraicHelly.ShatterNatRestrictionCochains
