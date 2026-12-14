module

public import TopComb.KTheory.MvN

@[expose] public section

/-!
# The semiring of isomorphism classes of projection families

Murray–von Neumann equivalence classes of continuous families of projections of all sizes form a
commutative semiring `TopComb.KTheory.Vect X` under block sum and Kronecker product: the
semiring of isomorphism classes of complex vector bundles over `X` that are direct summands of
trivial bundles (Atiyah, *K-Theory*, §1.4, §2.1; for compact Hausdorff `X` these are all bundles).

* `TopComb.KTheory.Vect X`, `TopComb.KTheory.Proj.toVect`: the classes;
* `TopComb.KTheory.Proj.toVect_eq_toVect_iff`: equal classes are Murray–von Neumann equivalence;
* `TopComb.KTheory.Vect.instCommSemiring`: the commutative semiring structure, with
  `[P] + [Q] = [P ⊕ Q]`, `[P] * [Q] = [P ⊗ Q]`, `n = [1_n]`;
* `TopComb.KTheory.Proj.toVect_add_compl`: `[P] + [1 - P] = N`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix
open scoped Kronecker

variable {X : Type*} [TopologicalSpace X]

namespace Proj

variable {N M : ℕ}

/-- Families of projections that vanish identically are equivalent to the zero family. -/
theorem mvnEquiv_zero_of_eq_zero {P : Proj X N} (hP : ∀ x, P x = 0) (M : ℕ) :
    MvNEquiv P (Proj.zero X M) :=
  ⟨P.mul_self, (Proj.zero X M).mul_self, fun _ => 0, continuous_const,
    fun x => by simp [hP x], fun x => by simp⟩

theorem mvnEquiv_zero_zero (N M : ℕ) : MvNEquiv (Proj.zero X N) (Proj.zero X M) :=
  mvnEquiv_zero_of_eq_zero (fun _ => rfl) M

theorem blockSum_one_one (N M : ℕ) (x : X) :
    (Proj.one X N).blockSum (Proj.one X M) x = Proj.one X (N + M) x := by
  rw [blockSum_apply, one_apply, one_apply, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  rfl

end Proj

/-- Murray–von Neumann equivalence on families of projections of all sizes. -/
instance mvnSetoid (X : Type*) [TopologicalSpace X] : Setoid (Σ N : ℕ, Proj X N) where
  r a b := MvNEquiv a.2 b.2
  iseqv := ⟨fun a => a.2.mvnEquiv_refl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Isomorphism classes of families of projections (of vector bundles that are summands of
trivial bundles). -/
def Vect (X : Type*) [TopologicalSpace X] : Type _ := Quotient (mvnSetoid X)

/-- The class of a family of projections. -/
def Proj.toVect {N : ℕ} (P : Proj X N) : Vect X := Quotient.mk (mvnSetoid X) ⟨N, P⟩

theorem Proj.toVect_eq_toVect_iff {N M : ℕ} {P : Proj X N} {Q : Proj X M} :
    P.toVect = Q.toVect ↔ MvNEquiv P Q :=
  Quotient.eq (r := mvnSetoid X)

theorem Proj.toVect_eq_toVect {N M : ℕ} {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) :
    P.toVect = Q.toVect :=
  Proj.toVect_eq_toVect_iff.mpr h

namespace Vect

@[elab_as_elim]
theorem ind {C : Vect X → Prop} (h : ∀ N (P : Proj X N), C P.toVect) (a : Vect X) : C a :=
  Quotient.ind (fun p => h p.1 p.2) a

instance : Add (Vect X) where
  add := Quotient.map₂ (fun a b => ⟨a.1 + b.1, a.2.blockSum b.2⟩)
    fun _ _ ha _ _ hb => Proj.mvnEquiv_blockSum ha hb

instance : Mul (Vect X) where
  mul := Quotient.map₂ (fun a b => ⟨a.1 * b.1, a.2.kron b.2⟩)
    fun _ _ ha _ _ hb => Proj.mvnEquiv_kron ha hb

instance : Zero (Vect X) := ⟨(Proj.zero X 0).toVect⟩

instance : One (Vect X) := ⟨(Proj.one X 1).toVect⟩

instance : NatCast (Vect X) := ⟨fun n => (Proj.one X n).toVect⟩

end Vect

namespace Proj

variable {N M : ℕ}

theorem toVect_blockSum (P : Proj X N) (Q : Proj X M) :
    (P.blockSum Q).toVect = P.toVect + Q.toVect := rfl

theorem toVect_kron (P : Proj X N) (Q : Proj X M) :
    (P.kron Q).toVect = P.toVect * Q.toVect := rfl

theorem toVect_zero (N : ℕ) : (Proj.zero X N).toVect = 0 :=
  toVect_eq_toVect (mvnEquiv_zero_zero N 0)

theorem toVect_one : (Proj.one X 1).toVect = 1 := rfl

theorem toVect_one_eq_natCast (n : ℕ) : (Proj.one X n).toVect = (n : Vect X) := rfl

end Proj

namespace Vect

/-- The commutative semiring of classes of families of projections. -/
instance instCommSemiring : CommSemiring (Vect X) where
  add_assoc a b c := by
    induction a using Vect.ind; induction b using Vect.ind; induction c using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_blockSum_assoc _ _ _)
  zero_add a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_zero_blockSum _ _)
  add_zero a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_blockSum_zero _ _)
  add_comm a b := by
    induction a using Vect.ind; induction b using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_blockSum_comm _ _)
  nsmul := nsmulRec
  mul_assoc a b c := by
    induction a using Vect.ind; induction b using Vect.ind; induction c using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_kron_assoc _ _ _)
  one_mul a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_one_kron _)
  mul_one a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect ((Proj.mvnEquiv_kron_comm _ _).trans (Proj.mvnEquiv_one_kron _))
  mul_comm a b := by
    induction a using Vect.ind; induction b using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_kron_comm _ _)
  left_distrib a b c := by
    induction a using Vect.ind; induction b using Vect.ind; induction c using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_kron_blockSum _ _ _)
  right_distrib a b c := by
    induction a using Vect.ind; induction b using Vect.ind; induction c using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_blockSum_kron _ _ _)
  zero_mul a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_zero_of_eq_zero (fun x => by
      simp [Proj.kron_apply]) 0)
  mul_zero a := by
    induction a using Vect.ind
    exact Proj.toVect_eq_toVect (Proj.mvnEquiv_zero_of_eq_zero (fun x => by
      ext i; exact absurd i.2 (by simp)) 0)
  natCast_zero := Proj.toVect_eq_toVect (Proj.mvnEquiv_zero_of_eq_zero (fun x => by
    ext i; exact i.elim0) 0)
  natCast_succ n := by
    show (Proj.one X (n + 1)).toVect = ((Proj.one X n).blockSum (Proj.one X 1)).toVect
    exact Proj.toVect_eq_toVect (MvNEquiv.congr_right (Proj.one X (n + 1)).mvnEquiv_refl
      fun x => (Proj.blockSum_one_one n 1 x).symm)

end Vect

/-- `[P] + [1 - P] = N`. -/
theorem Proj.toVect_add_compl {N : ℕ} (P : Proj X N) :
    P.toVect + P.compl.toVect = (N : Vect X) :=
  (toVect_eq_toVect (mvnEquiv_blockSum_compl P)).symm

end TopComb.KTheory
