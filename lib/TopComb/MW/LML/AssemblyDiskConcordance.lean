module

public import TopComb.MW.LML.AssemblyProduct
public import TopComb.MW.LML.AssemblyEndpoint
public import TopComb.Unknot.CubeForms

@[expose] public section

/-! # PL concordance of maps of the two end disks of a cube column. -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ}

/-- The symmetric product column, a sup-norm unit ball. -/
def symmetricColumn (n : ℕ) : Set (V n × ℝ) := closedBall 0 1

/-- Product description of the symmetric column. -/
theorem symmetricColumn_eq_prod : symmetricColumn n = Cube n ×ˢ Icc (-1) 1 := by
  ext p
  simp only [symmetricColumn, Cube, mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_le, mem_prod, mem_Icc]
/-- Each end disk belongs to the closed symmetric column. -/
theorem diskEndMem (x : Cube n) (t : ℝ) (ht : |t| = 1) :
    ((x : V n),t) ∈ symmetricColumn n := by
  apply mem_closedBall_zero_iff.2
  rw [Prod.norm_def, Real.norm_eq_abs, ht]
  exact max_le (mem_closedBall_zero_iff.1 x.2) le_rfl

/-- A PL column homeomorphism with precisely the given parametrizations at the two ends. -/
def DiskConcordant (f g : PLEquiv (Cube n) (Cube n)) : Prop :=
  ∃ H : PLEquiv (symmetricColumn n) (symmetricColumn n),
    (∀ x : Cube n, (H.toHomeomorph ⟨((x : V n), -1), diskEndMem x _ (by norm_num)⟩ : V n × ℝ) =
      ((f.toHomeomorph x : V n), -1)) ∧
    ∀ x : Cube n, (H.toHomeomorph ⟨((x : V n), 1), diskEndMem x _ (by norm_num)⟩ : V n × ℝ) =
      ((g.toHomeomorph x : V n), 1)

/-- Constant concordance in the time variable. -/
theorem DiskConcordant.refl (f : PLEquiv (Cube n) (Cube n)) : DiskConcordant f f := by
  obtain ⟨p,hp⟩ := exists_product_map f (PLEquiv.refl (Icc (-1 : ℝ) 1))
  refine ⟨p.cast symmetricColumn_eq_prod.symm symmetricColumn_eq_prod.symm, ?_, ?_⟩ <;>
    intro x <;> rw [PLEquiv.cast_apply] <;> exact hp _

/-- Composition of two column maps composes their end maps in the same order. -/
theorem DiskConcordant.comp {f g f' g' : PLEquiv (Cube n) (Cube n)}
    (h : DiskConcordant f g) (h' : DiskConcordant f' g') :
    DiskConcordant (f.trans f') (g.trans g') := by
  obtain ⟨H,H₀,H₁⟩ := h
  obtain ⟨K,K₀,K₁⟩ := h'
  refine ⟨H.trans K,fun x => ?_,fun x => ?_⟩
  · exact (congrArg (fun y => (K.toHomeomorph y : V n × ℝ)) (Subtype.ext (H₀ x))).trans (K₀ (f.toHomeomorph x))
  · exact (congrArg (fun y => (K.toHomeomorph y : V n × ℝ)) (Subtype.ext (H₁ x))).trans (K₁ (g.toHomeomorph x))

/-- Inverting a column concordance gives the inverse end maps. -/
theorem DiskConcordant.inv {f g : PLEquiv (Cube n) (Cube n)} (h : DiskConcordant f g) :
    DiskConcordant f.symm g.symm := by
  obtain ⟨H,H₀,H₁⟩ := h
  refine ⟨H.symm,fun x => ?_,fun x => ?_⟩
  · have eq := H₀ (f.toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at eq
    let a : symmetricColumn n := ⟨((x : V n),-1), diskEndMem x _ (by norm_num)⟩
    let b : symmetricColumn n := ⟨(((f.toHomeomorph.symm x) : V n),-1), diskEndMem _ _ (by norm_num)⟩
    have hh : H.toHomeomorph b = a := Subtype.ext eq
    exact congrArg Subtype.val (H.toHomeomorph.symm_apply_eq.2 hh.symm)
  · have eq := H₁ (g.toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at eq
    let a : symmetricColumn n := ⟨((x : V n),1), diskEndMem x _ (by norm_num)⟩
    let b : symmetricColumn n := ⟨(((g.toHomeomorph.symm x) : V n),1), diskEndMem _ _ (by norm_num)⟩
    have hh : H.toHomeomorph b = a := Subtype.ext eq
    exact congrArg Subtype.val (H.toHomeomorph.symm_apply_eq.2 hh.symm)

/-- End-map congruence in a concordance. -/
theorem DiskConcordant.congr {f g f' g' : PLEquiv (Cube n) (Cube n)}
    (h : DiskConcordant f g) (h₀ : ∀ x : Cube n, (f'.toHomeomorph x : V n) = f.toHomeomorph x)
    (h₁ : ∀ x : Cube n, (g'.toHomeomorph x : V n) = g.toHomeomorph x) : DiskConcordant f' g' := by
  obtain ⟨H,H₀,H₁⟩ := h
  exact ⟨H,fun x => (H₀ x).trans (Prod.ext (h₀ x).symm rfl),
    fun x => (H₁ x).trans (Prod.ext (h₁ x).symm rfl)⟩

theorem DiskConcordant.symm {f g : PLEquiv (Cube n) (Cube n)} (h : DiskConcordant f g) :
    DiskConcordant g f := by
  have hc := ((DiskConcordant.refl f).comp h.inv).comp (DiskConcordant.refl g)
  apply hc.congr <;> intro x <;> simp [PLEquiv.trans, PLEquiv.symm]

theorem DiskConcordant.trans {f g l : PLEquiv (Cube n) (Cube n)}
    (h : DiskConcordant f g) (h' : DiskConcordant g l) : DiskConcordant f l := by
  have hc := (h.comp (DiskConcordant.refl g.symm)).comp h'
  apply hc.congr <;> intro x <;> simp [PLEquiv.trans, PLEquiv.symm]

/-- The standard reflection in a single coordinate of the disk. -/
def diskCoordinateReflection (i : Fin n) : PLEquiv (Cube n) (Cube n) :=
  let R := (negCoord i).toLinearMap.toContinuousLinearMap
  let hm : MapsTo R (Cube n) (Cube n) := fun x hx => mem_closedBall_iff_abs.2 fun j =>
    (abs_negCoord_apply i x j).le.trans (mem_closedBall_iff_abs.1 hx j)
  let hi : ∀ x : V n, R (R x) = x := fun x => funext fun j => by
    by_cases h : j = i <;> simp [R,negCoord_apply,h]
  PLEquiv.ofInverse R R (isPLOn_continuousAffineMap R.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap R.toContinuousAffineMap _) hm hm (fun x _ => hi x) (fun x _ => hi x)

theorem diskCoordinateReflection_apply (i : Fin n) (x : Cube n) :
    ((diskCoordinateReflection i).toHomeomorph x : V n) = negCoord i x := rfl

end TopComb.MW.LinearFrame.LML
