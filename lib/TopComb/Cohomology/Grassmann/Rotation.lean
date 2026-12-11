module

public import TopComb.Cohomology.Grassmann.RealProjectors
public import TopComb.Cohomology.LieGroups.BottPowerSum
public import TopComb.Cohomology.Flags.OrthogonalFlags
import all TopComb.Cohomology.Flags.OrthogonalFlags
import all TopComb.Cohomology.LieGroups.LineRotation
import all TopComb.Cohomology.Grassmann.RealProjectors
import all TopComb.Cohomology.LieGroups.CircleSlant
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.LieGroups.CircleSlant
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# Rotations of complexified real planes

Rotation of the complexification of a real plane and its restriction to
families expressed as orthogonal sums of complex lines.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannRotation.lean`.
-/

noncomputable section
namespace TopComb.Geometry.PlaneMatrix
open CategoryTheory Matrix ContinuousMap Projectivization TauCeti Postnikov IntegralCup
open LineRotation CircleSlant LineConfigurations
variable {X : Type} [TopologicalSpace X] {n r k : ℕ}

private abbrev toMat (n : ℕ) := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm

def phase (z : Circle) (P : Mat ℂ n) : Mat ℂ n := 1 + ((z:ℂ)-1) • P

theorem phase_add {P Q : Mat ℂ n} (h : P*Q=0) (z : Circle) :
    phase z (P+Q) = phase z P * phase z Q := by
  simp only [phase,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h,smul_zero,add_zero,smul_add]
  abel

private theorem phase_unitary (z : Circle) (P : Mat ℂ n) (hs : star P=P) (hi : P*P=P) :
    phase z P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hz : star (z:ℂ)*(z:ℂ)=1 := by
    rw [Complex.star_def,←Circle.coe_inv_eq_conj,←Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have scalar : ((z:ℂ)-1)+(star (z:ℂ)-1)+(star (z:ℂ)-1)*((z:ℂ)-1)=0 := by linear_combination hz
  simp only [phase,star_add,star_one,star_smul,star_sub,hs,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,hi,smul_add,smul_smul]
  rw [mul_comm ((z:ℂ)-1) (star (z:ℂ)-1)]
  rw [show (1 + (star (z:ℂ)-1) • P) + (((z:ℂ)-1) • P + ((star (z:ℂ)-1)*((z:ℂ)-1)) • P) =
    1 + (((z:ℂ)-1)+(star (z:ℂ)-1)+(star (z:ℂ)-1)*((z:ℂ)-1)) • P by simp only [add_smul]; abel,
    scalar,zero_smul,add_zero]

/-- Rotate the complexified tautological real plane. -/
def realRotation (k n : ℕ) : C(Circle × RGr k n,Unitary n) := by
  let P (V : RGr k n) := complexify n (proj V)
  have hp : Continuous P := continuous_matrix fun i j => Complex.continuous_ofReal.comp
    ((continuous_apply_apply i j).comp continuous_proj)
  refine ⟨fun v => ⟨phase v.1 (P v.2),phase_unitary _ _ ?_ ?_⟩,?_⟩
  · change star (complexify n _) = _; rw [←complexify_star,proj_star]
  · change complexify n _ * complexify n _ = _; rw [←map_mul,proj_idem]
  · apply Continuous.subtype_mk
    exact continuous_const.add (((continuous_subtype_val.comp continuous_fst).sub continuous_const).smul (hp.comp continuous_snd))

def lineMat (L : ComplexLines n) : Mat ℂ n := toMat n L.submodule.starProjection

theorem rotation_phase (z : Circle) (L : ComplexLines n) :
    (rotation z L).val = phase z (lineMat L) := by
  change toMat n (operator z L) = _
  have eq : operator z L = 1+((z:ℂ)-1) • L.submodule.starProjection := by
    simp only [operator,sub_smul,one_smul]; abel
  rw [eq,map_add,map_one,map_smul]
  rfl

private def prefixMat (p : OrthogonalLines n r) (j : ℕ) : Mat ℂ n :=
  toMat n (partialSpan p j).starProjection

private theorem prefix_zero_mat (p : OrthogonalLines n r) : prefixMat p 0 = 0 := by
  simp [prefixMat,prefix_zero]

private theorem prefix_step (p : OrthogonalLines n r) (i : Fin r) :
    prefixMat p (i.val+1) = prefixMat p i.val + lineMat (p.val i) := by
  unfold prefixMat
  rw [show (partialSpan p (i.val+1)).starProjection =
    (partialSpan p i.val ⊔ (p.val i).submodule).starProjection from
      congrArg (fun S : Submodule ℂ (ComplexEuclidean n) => S.starProjection) (prefix_succ p i),
    starProjection_sup (prefix_ortho p i),map_add]
  rfl

private theorem prefix_mul (p : OrthogonalLines n r) (i : Fin r) :
    prefixMat p i.val * lineMat (p.val i) = 0 := by
  rw [prefixMat,lineMat,←map_mul,←map_zero (toMat n)]
  apply congrArg (toMat n)
  exact (Submodule.starProjection_comp_starProjection_eq_zero_iff).mpr (prefix_ortho p i)

private theorem prefix_full (p : OrthogonalLines n r) : prefixMat p r=proj (spanPlane n r p) := by
  change _ = toMat n ((prefixPlane p r le_rfl).toEuclidean.starProjection)
  exact congrArg (fun S : Submodule ℂ (ComplexEuclidean n) => toMat n S.starProjection) (euclidean_prefixPlane p r le_rfl).symm

/-- The projector of an ordered orthogonal sum is the sum of the individual projectors. -/
theorem proj_span (p : OrthogonalLines n r) : proj (spanPlane n r p) = ∑ i, lineMat (p.val i) := by
  have h (j : ℕ) (hj : j≤r) : prefixMat p j = ∑ i : Fin j, lineMat (p.val (Fin.castLE hj i)) := by
    induction j with
    | zero => simp [prefix_zero_mat]
    | succ j ih =>
      let i : Fin r := ⟨j,by omega⟩
      rw [Fin.sum_univ_castSucc,prefix_step p i,ih (by omega)]
      rfl
  exact (prefix_full p).symm.trans (h r le_rfl)

private def lineFamily (L : C(X,ComplexLines n)) : C(Circle × X,Unitary n) :=
  (bott n).comp ((ContinuousMap.id Circle).prodMap L)

private def familyPrefix (f : C(X,OrthogonalLines n r)) : (j : ℕ) → j≤r → C(Circle × X,Unitary n)
  | 0,_ => 1
  | j+1,h => familyPrefix f j (by omega) * lineFamily ((line ⟨j,by omega⟩).comp f)

private theorem prefix_val (f : C(X,OrthogonalLines n r)) (j : ℕ) (hj : j≤r) (w : Circle × X) :
    (familyPrefix f j hj w).val = phase w.1 (prefixMat (f w.2) j) := by
  induction j with
  | zero => simp [familyPrefix,prefix_zero_mat,phase]
  | succ j ih =>
    let i : Fin r := ⟨j,by omega⟩
    change (familyPrefix f j _ w).val * (rotation w.1 ((f w.2).val i)).val = _
    rw [ih,rotation_phase,←phase_add (prefix_mul (f w.2) i),←prefix_step]

private theorem prefix_start (f : C(X,OrthogonalLines n r)) (j : ℕ) (hj : j≤r) (x : X) :
    familyPrefix f j hj (1,x) = 1 := Subtype.ext (by rw [prefix_val]; simp [phase])

private theorem integrate_one {q : ℕ} (c : IH (Unitary n) (q+1)) :
    integrate (1 : C(Circle × X,Unitary n)) c = 0 := by
  have eq : (1 : C(Circle × X,Unitary n)) = (ContinuousMap.const PUnit.{1} 1).comp (ContinuousMap.const _ PUnit.unit) := rfl
  have sub := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace integers ℤ integers (_root_.TopCat.of PUnit.{1}) (by omega : q+1≠0))
  unfold integrate
  rw [eq,pull_comp,sub.elim (pull _ integers _ c) 0]
  erw [map_zero]
  exact map_zero _

/-- On an orthogonal splitting of a complexified real plane, the circle
integral is the sum of the integrals for its individual lines. -/
theorem split_real_rotation {q : ℕ} (c : IH (Unitary n) (q+1))
    (f : C(X,OrthogonalLines n k)) (g : C(X,RGr k n))
    (h : ∀ x, complexify n (proj (g x)) = proj (spanPlane n k (f x))) :
    pull g integers q (integrate (realRotation k n) c) =
      ∑ i : Fin k, pull ((line i).comp f) integers q (integrate (bott n) c) := by
  have hp (j : ℕ) (hj : j≤k) : integrate (familyPrefix f j hj) c =
      ∑ i : Fin j, pull ((line (Fin.castLE hj i)).comp f) integers q (integrate (bott n) c) := by
    induction j with
    | zero => simpa [familyPrefix] using integrate_one (X := X) c
    | succ j ih =>
      rw [Fin.sum_univ_castSucc,familyPrefix,CircleSlant.mul _ _ (prefix_start f j _) (fun x => rotation_one _) c,ih]
      exact congrArg₂ (·+·) rfl (natural _ _ _)
  have eq : (realRotation k n).comp ((ContinuousMap.id Circle).prodMap g) = familyPrefix f k le_rfl := by
    ext w : 1
    apply Subtype.ext
    change phase w.1 (complexify n (proj (g w.2))) = _
    rw [h,←prefix_full,prefix_val]
  rw [←natural,eq]
  exact hp k le_rfl

end TopComb.Geometry.PlaneMatrix
