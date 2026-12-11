module

public import TopComb.Cohomology.Grassmann.Rotation
import all TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopComb.Cohomology.Grassmann.RealProjectors
import all TopComb.Cohomology.Grassmann.Rotation
import all TopComb.Cohomology.Projective.LinearTest
import all TauCeti.Topology.Algebra.Projectivization
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Projective.LinearTest

public section

/-!
# Isotropic line coordinates

In a doubled coordinate space, `v ↦ (v, i v)` has image orthogonal
to its complex conjugate. These two copies of a complex line together
are the complexification of a real two-plane.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/IsotropicLineCoordinates.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Isotropic
open Matrix Projectivization ContinuousMap PlaneMatrix LineRotation
open scoped InnerProductSpace ComplexConjugate LinearAlgebra.Projectivization
variable {n m t : ℕ}

def conjugate (n : ℕ) : ComplexEuclidean n ≃L⋆[ℂ] ComplexEuclidean n where
  toFun v := WithLp.toLp 2 (fun i => conj (v i))
  invFun v := WithLp.toLp 2 (fun i => conj (v i))
  map_add' v w := by ext i; exact map_add _ _ _
  map_smul' z v := by ext i; exact map_mul _ _ _
  left_inv v := by ext i; exact Complex.conj_conj _
  right_inv v := by ext i; exact Complex.conj_conj _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def bar (n : ℕ) := (conjugate n).mapProjectivization

private theorem inner_bar (v w : ComplexEuclidean n) :
    ⟪conjugate n v,conjugate n w⟫_ℂ = conj ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,map_sum,map_mul,Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro i _
  change conj (w i) * conj (conj (v i)) = _
  rw [Complex.conj_conj]

private theorem norm_bar (v : ComplexEuclidean n) : ‖conjugate n v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := conjugate n v),inner_bar]
  change √(conj ⟪v,v⟫_ℂ).re=‖v‖
  rw [Complex.conj_re]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := v)).symm

private theorem lineMat_entry (v : ComplexEuclidean n) (hv : v≠0) (i j : Fin n) :
    lineMat (mk ℂ v hv) i j = conj (v j) / ((‖v‖^2:ℝ):ℂ) * v i := by
  unfold lineMat
  rw [ContinuousLinearMap.toEuclideanCLM_symm_eq_toMatrix,LinearMap.toMatrix_apply]
  rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  simp [Submodule.starProjection_singleton]

theorem bar_matrix (L : ComplexLines n) (i j : Fin n) : lineMat (bar n L) i j = conj (lineMat L i j) := by
  induction L using ind with | h v hv =>
    change lineMat (mk ℂ (conjugate n v) _) i j = _
    rw [lineMat_entry,lineMat_entry,norm_bar]
    change conj (conj (v j)) / _ * conj (v i) = conj (conj (v j) / ((‖v‖^2:ℝ):ℂ) * v i)
    simp

private def pairLinear (m : ℕ) : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean (m+m) where
  toFun v := WithLp.toLp 2 (Fin.append (WithLp.ofLp v) (fun i => Complex.I * v i))
  map_add' v w := by
    ext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp only [PiLp.add_apply,Fin.append_left,Fin.append_right,mul_add]
  map_smul' c v := by
    ext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp only [PiLp.smul_apply,Fin.append_left,Fin.append_right,smul_eq_mul,RingHom.id_apply,mul_left_comm]

def embedding (t m : ℕ) := (tailLinear t (m+m)).comp (pairLinear m)

private theorem pair_fst (v : ComplexEuclidean m) (i : Fin m) : pairLinear m v (i.castAdd m)=v i := Fin.append_left (WithLp.ofLp v) (fun j => Complex.I * v j) i
private theorem pair_snd (v : ComplexEuclidean m) (i : Fin m) : pairLinear m v (i.natAdd m)=Complex.I*v i := Fin.append_right (WithLp.ofLp v) (fun j => Complex.I * v j) i

theorem injective_embedding (t m : ℕ) : Function.Injective (embedding t m) :=
  (tail_injective t (m+m)).comp (fun v w h => by
    ext i; exact (pair_fst v i).symm.trans ((congrArg (fun z : ComplexEuclidean (m+m) => z (i.castAdd m)) h).trans (pair_fst w i)))

def plus (t m : ℕ) := projectiveLinear (embedding t m) (injective_embedding t m)
def minus (t m : ℕ) := (bar (t+(m+m))).toHomotopyEquiv.toFun.comp (plus t m)

private theorem embed_head (v : ComplexEuclidean m) (i : Fin t) :
    embedding t m v (i.castAdd (m+m)) = 0 := tail_left ..
private theorem embed_tail (v : ComplexEuclidean m) (i : Fin (m+m)) :
    embedding t m v (i.natAdd t) = pairLinear m v i := tail_right ..

private theorem inner_plus (v w : ComplexEuclidean m) :
    ⟪embedding t m v, embedding t m w⟫_ℂ = ⟪v,w⟫_ℂ + ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_add,embed_head,embed_tail,pair_fst,pair_snd,
    map_mul,Complex.conj_I,map_zero,mul_zero,Finset.sum_const_zero,zero_add]
  congr 1; apply Finset.sum_congr rfl; intro i _
  linear_combination -(w i * conj (v i)) * Complex.I_mul_I

private theorem inner_mixed (v w : ComplexEuclidean m) :
    ⟪embedding t m v,conjugate (t+(m+m)) (embedding t m w)⟫_ℂ=0 := by
  change (∑ i : Fin (t+(m+m)), conj (embedding t m w i) * conj (embedding t m v i))=0
  simp only [Fin.sum_univ_add,embed_head,embed_tail,pair_fst,pair_snd,map_zero,mul_zero,
    Finset.sum_const_zero,zero_add,map_mul,Complex.conj_I,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  linear_combination (conj (w i) * conj (v i)) * Complex.I_mul_I

private theorem mk_ortho {v w : ComplexEuclidean n} (hv : v≠0) (hw : w≠0) (h : ⟪v,w⟫_ℂ=0) :
    (mk ℂ w hw).submodule ≤ (mk ℂ v hv).submoduleᗮ := by
  rw [submodule_mk,submodule_mk,Submodule.span_le,Set.singleton_subset_iff]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h

theorem plus_ortho {A B : ComplexLines m} (h : B.submodule ≤ A.submoduleᗮ) :
    ((plus t m) B).submodule ≤ ((plus t m) A).submoduleᗮ := by
  induction A using ind with | h v hv =>
    induction B using ind with | h w hw =>
      have hh : ⟪v,w⟫_ℂ=0 := by
        apply (mk ℂ v hv).submodule.inner_right_of_mem_orthogonal _ (h _)
        all_goals rw [submodule_mk]; exact Submodule.mem_span_singleton_self _
      apply mk_ortho
      rw [inner_plus,hh,add_zero]

theorem bar_ortho {A B : ComplexLines n} (h : B.submodule ≤ A.submoduleᗮ) :
    (bar n B).submodule ≤ (bar n A).submoduleᗮ := by
  induction A using ind with | h v hv =>
    induction B using ind with | h w hw =>
      have hh : ⟪v,w⟫_ℂ=0 := by
        apply (mk ℂ v hv).submodule.inner_right_of_mem_orthogonal _ (h _)
        all_goals rw [submodule_mk]; exact Submodule.mem_span_singleton_self _
      apply mk_ortho
      change ⟪conjugate n v,conjugate n w⟫_ℂ=0
      rw [inner_bar,hh,map_zero]

theorem pair_ortho (A B : ComplexLines m) :
    (minus t m B).submodule ≤ (plus t m A).submoduleᗮ := by
  induction A using ind with | h v hv =>
    induction B using ind with | h w hw =>
      exact mk_ortho _ _ (inner_mixed v w)

end TopComb.Geometry.Isotropic
