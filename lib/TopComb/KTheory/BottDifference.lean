module

public import TopComb.KTheory.Relative

@[expose] public section

/-!
# Difference classes of maps agreeing on a subspace

Two maps `f, g : Y → X` which agree on `A ⊆ Y` induce a homomorphism
`K(X) → K(Y, A)`: a projection `P` gives the difference element `(f*P, g*P, id)`.
This is the difference-element construction of Atiyah, *K-Theory*, §2.6.
It supplies the injectivity half of the product Bott isomorphism (`KTheory/Bott.lean`).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Algebra
open scoped Kronecker

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Set Y} (f g : C(Y, X)) (hfg : Set.EqOn f g A)

namespace Triple

/-- The difference element of a projection family and two maps agreeing on the subspace. -/
def difference {ι : Type*} [Fintype ι] (P : C(X, Matrix ι ι ℂ))
    (hP : ∀ x, P x * P x = P x) (hPsa : ∀ x, (P x)ᴴ = P x) : Triple Y A ι ι where
  p y := P (f y)
  q y := P (g y)
  v a := P (f a)
  continuous_p := P.continuous.comp f.continuous
  continuous_q := P.continuous.comp g.continuous
  continuous_v := (P.continuous.comp f.continuous).comp continuous_subtype_val
  p_mul_self y := hP (f y)
  p_conjTranspose y := hPsa (f y)
  q_mul_self y := hP (g y)
  q_conjTranspose y := hPsa (g y)
  v_left a := by rw [hPsa, hP]
  v_right a := by rw [hPsa, hP, hfg a.2]

end Triple

namespace Proj

/-- The relative difference of two pullbacks which agree on the specified subspace. -/
def difference {n : ℕ} (P : Proj X n) : Triple Y A (Fin n) (Fin n) :=
  Triple.difference f g hfg P.toFun P.mul_self P.conjTranspose_eq

theorem difference_iso {n m : ℕ} {P : Proj X n} {Q : Proj X m}
    (h : MvNEquiv P Q) : (P.difference f g hfg).Iso (Q.difference f g hfg) := by
  obtain ⟨_, _, v, hv, hvP, hvQ⟩ := h
  refine ⟨fun y => v (f y), fun y => v (g y), hv.comp f.continuous,
    hv.comp g.continuous, fun y => hvP _, fun y => hvQ _, fun y => hvP _,
    fun y => hvQ _, fun a => ?_⟩
  change Q (f a) * v (f a) = v (g a) * P (f a)
  rw [hfg a.2]
  rw [← hvQ, ← hvP, Matrix.mul_assoc]

theorem difference_blockSum {n m : ℕ} (P : Proj X n) (Q : Proj X m) :
    (P.blockSum Q).difference f g hfg =
      ((P.difference f g hfg).sum (Q.difference f g hfg)).reindex
        finSumFinEquiv finSumFinEquiv := by
  apply Triple.ext <;> intros <;> rfl

theorem difference_isTrivial {n : ℕ} (P : Proj X n) (h : ∀ y, P (f y) = P (g y)) :
    (P.difference f g hfg).IsTrivial := by
  refine ⟨fun y => P (f y), P.continuous.comp f.continuous, fun y => ?_,
    fun y => ?_, fun a => rfl⟩
  · exact (P.conjTranspose_eq _ ▸ P.mul_self _)
  · change P (f y) * (P (f y))ᴴ = P (g y)
    rw [P.conjTranspose_eq, P.mul_self, h]

end Proj

/-- The difference of pullbacks on the monoid of projection classes. -/
def Vect.difference : Vect X →+ KRel Y A where
  toFun := Quotient.lift (fun P => (P.2.difference f g hfg).cls)
    (fun _ _ h => Triple.cls_eq_of_iso (Proj.difference_iso f g hfg h))
  map_zero' := Triple.cls_eq_zero_of_isTrivial
    ((Proj.zero X 0).difference_isTrivial f g hfg fun _ => rfl)
  map_add' a b := by
    induction a using Vect.ind with
    | h n P =>
      induction b using Vect.ind with
      | h m Q =>
        change ((P.blockSum Q).difference f g hfg).cls =
          (P.difference f g hfg).cls + (Q.difference f g hfg).cls
        rw [Proj.difference_blockSum, ← Triple.cls_sum]
        exact Triple.cls_eq_of_iso (Triple.iso_reindex _ _ _).symm

/-- The relative difference homomorphism for maps agreeing on a subspace
(Atiyah, *K-Theory*, §2.6). -/
def differenceHom : K X →+ KRel Y A := GrothendieckAddGroup.lift (Vect.difference f g hfg)

theorem differenceHom_toK {n : ℕ} (P : Proj X n) :
    differenceHom f g hfg P.toK = (P.difference f g hfg).cls := by
  rw [Proj.toK, Vect.toK_apply]
  exact (GrothendieckAddGroup.lift_apply_of (Vect.difference f g hfg) P.toVect).trans rfl

theorem differenceHom_ofReindex {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (P : C(X, Matrix ι ι ℂ)) (hP : ∀ x, P x * P x = P x)
    (hPsa : ∀ x, (P x)ᴴ = P x) :
    differenceHom f g hfg (Proj.ofReindex e P P.continuous hP hPsa).toK =
      (Triple.difference f g hfg P hP hPsa).cls := by
  rw [differenceHom_toK]
  apply Triple.cls_eq_of_iso
  have h : (Proj.ofReindex e P P.continuous hP hPsa).difference f g hfg =
      (Triple.difference f g hfg P hP hPsa).reindex e e := by
    apply Triple.ext <;> intros <;> rfl
  rw [h]
  exact (Triple.iso_reindex _ _ _).symm

theorem differenceHom_eq_zero_of_pull (p : C(X, Z)) (h : p.comp f = p.comp g) (a : K Z) :
    differenceHom f g hfg (pull p a) = 0 := by
  let F : K Z →+ KRel Y A := (differenceHom f g hfg).comp (pull p).toAddMonoidHom
  have hF : F = 0 := K.addMonoidHom_ext fun P => by
    change differenceHom f g hfg (pull p P.toK) = 0
    rw [pull_toK, differenceHom_toK]
    apply Triple.cls_eq_zero_of_isTrivial
    apply Proj.difference_isTrivial f g hfg (P.comp p)
    intro y
    exact congrArg P (DFunLike.congr_fun h y)
  exact DFunLike.congr_fun hF a

theorem differenceHom_mul_pull (p : C(X, Z)) (h : p.comp f = p.comp g)
    (a : K Z) (b : K X) :
    differenceHom f g hfg (pull p a * b) = pull (p.comp f) a • differenceHom f g hfg b := by
  have key {n m : ℕ} (P : Proj Z n) (Q : Proj X m) :
      differenceHom f g hfg (pull p P.toK * Q.toK) =
        pull (p.comp f) P.toK • differenceHom f g hfg Q.toK := by
    rw [pull_toK, ← Proj.toK_kron, differenceHom_toK, pull_toK,
      differenceHom_toK, KRel.toK_smul_cls]
    apply Triple.cls_eq_of_iso
    let L := (Triple.ofProj (A := A) (P.comp (p.comp f))).prod (Q.difference f g hfg)
    have heq : ((P.comp p).kron Q).difference f g hfg =
        L.reindex finProdFinEquiv finProdFinEquiv := by
      apply Triple.ext
      · intro y
        rfl
      · intro y
        change Matrix.reindex finProdFinEquiv finProdFinEquiv
          (P (p (g y)) ⊗ₖ Q (g y)) =
          Matrix.reindex finProdFinEquiv finProdFinEquiv (P (p (f y)) ⊗ₖ Q (g y))
        have hy : p (f y) = p (g y) := DFunLike.congr_fun h y
        rw [hy]
      · intro a
        rfl
    exact (Triple.Iso.of_eq heq).trans (Triple.iso_reindex L _ _).symm
  have key' {n : ℕ} (P : Proj Z n) (b : K X) :
      differenceHom f g hfg (pull p P.toK * b) =
        pull (p.comp f) P.toK • differenceHom f g hfg b := by
    let F : K X →+ KRel Y A :=
      (differenceHom f g hfg).comp (AddMonoidHom.mulLeft (pull p P.toK))
    let G : K X →+ KRel Y A :=
      (smulAddHom (K Y) (KRel Y A) (pull (p.comp f) P.toK)).comp
        (differenceHom f g hfg)
    exact DFunLike.congr_fun (K.addMonoidHom_ext (f := F) (g := G) (key P)) b
  let F : K Z →+ KRel Y A := (differenceHom f g hfg).comp
    ((AddMonoidHom.mulRight b).comp (pull p).toAddMonoidHom)
  let G : K Z →+ KRel Y A :=
    ((smulAddHom (K Y) (KRel Y A)).flip (differenceHom f g hfg b)).comp
      (pull (p.comp f)).toAddMonoidHom
  exact DFunLike.congr_fun (K.addMonoidHom_ext (f := F) (g := G) fun P => key' P b) a

end TopComb.KTheory
