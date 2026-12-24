module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The group `K₁` of a ring

For a ring `S` let `GL(S)` be the direct limit of the groups `GL(n, S)` with the inclusions
`A ↦ A ⊕ 1`, and let `K₁(S) = GL(S)/[GL(S), GL(S)]`. Every invertible matrix `A` over a finite
index set has a class `[A]` in `K₁(S)`, and this class has the properties of a determinant:

* `KOneOfRing.cls_mul`: `[A B] = [A] + [B]`;
* `KOneOfRing.cls_extend`: `[A]` does not change if `A` is extended by the identity, in particular
  under a permutation of the index set, and also under a change of basis;
* `KOneOfRing.cls_fromBlocks`: a block triangular matrix with the diagonal blocks `A` and `B` has
  the class `[A] + [B]`;
* `KOneOfRing.lift`: homomorphisms from `K₁(S)` are given by compatible homomorphisms on the groups
  `GL(n, S)`.

These are standard facts, see for instance J. Milnor, *Introduction to Algebraic K-Theory*, §3.
-/

@[expose] public section

noncomputable section

open Matrix

universe u v

namespace TopComb

variable {S : Type u} [Ring S]

/-! ### Extension by the identity -/

section Extend

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- Matrices `E` and `F` with `F E = 1` identify `S^ι` with a direct summand of `S^κ`. The matrix
`1 + E (A - 1) F` is given by `A` on this summand and by the identity on the complement `ker F`. -/
def extendMatrix (E : Matrix κ ι S) (F : Matrix ι κ S) (h : F * E = 1) :
    GL ι S →* GL κ S := by
  refine Units.map
    { toFun := fun A => 1 + E * (A - 1) * F
      map_one' := by rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      map_mul' := fun A B => ?_ }
  have h1 : E * (A - 1) * F * (E * (B - 1) * F) = E * ((A - 1) * (B - 1)) * F := by
    rw [Matrix.mul_assoc E (B - 1) F, ← Matrix.mul_assoc (E * (A - 1) * F) E,
      Matrix.mul_assoc (E * (A - 1)) F E, h, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc E (A - 1) (B - 1)]
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, h1, add_assoc, ← Matrix.add_mul,
    ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
  congr 3
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one]
  abel

theorem extendMatrix_val (E : Matrix κ ι S) (F : Matrix ι κ S) (h : F * E = 1) (A : GL ι S) :
    (extendMatrix E F h A).val = 1 + E * (A.val - 1) * F := rfl

theorem extendMatrix_extendMatrix (E : Matrix κ ι S) (F : Matrix ι κ S) (h : F * E = 1)
    (E' : Matrix μ κ S) (F' : Matrix κ μ S) (h' : F' * E' = 1) (A : GL ι S) :
    extendMatrix E' F' h' (extendMatrix E F h A) =
      extendMatrix (E' * E) (F * F') (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc F', h', Matrix.one_mul, h]) A := by
  refine Units.ext ?_
  rw [extendMatrix_val, extendMatrix_val, extendMatrix_val, add_sub_cancel_left]
  simp only [Matrix.mul_assoc]

theorem extendMatrix_congr {E E' : Matrix κ ι S} {F F' : Matrix ι κ S} (h : F * E = 1) (hE : E = E')
    (hF : F = F') (A : GL ι S) :
    extendMatrix E F h A = extendMatrix E' F' (hE ▸ hF ▸ h) A := by
  subst hE hF
  rfl

theorem extendMatrix_one (A : GL ι S) :
    extendMatrix (1 : Matrix ι ι S) 1 (Matrix.mul_one 1) A = A :=
  Units.ext (by rw [extendMatrix_val, Matrix.one_mul, Matrix.mul_one, add_sub_cancel])

/-- If `E F = 1`, then `extendMatrix` is the conjugation `A ↦ E A F`. -/
theorem extendMatrix_of_mul_eq_one (E : Matrix κ ι S) (F : Matrix ι κ S) (h : F * E = 1)
    (h' : E * F = 1) (A : GL ι S) : (extendMatrix E F h A).val = E * A.val * F := by
  rw [extendMatrix_val, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h', add_sub_cancel]

/-- For two summands `(E, F)` and `(E', F')` which are orthogonal the two extensions of a matrix are
conjugate, by the matrix which exchanges the summands. -/
theorem extendMatrix_isConj {E E' : Matrix κ ι S} {F F' : Matrix ι κ S} (h : F * E = 1)
    (h' : F' * E' = 1) (h₁ : F * E' = 0) (h₂ : F' * E = 0) (A : GL ι S) :
    IsConj (extendMatrix E F h A) (extendMatrix E' F' h' A) := by
  let W : Matrix κ κ S := 1 - E * F - E' * F' + E' * F + E * F'
  have a1 : W * E = E' := by
    simp only [W, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h, h₂, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero]
    abel
  have a2 : W * E' = E := by
    simp only [W, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h', h₁, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero]
    abel
  have a3 : F' * W = F := by
    simp only [W, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h', h₂, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul]
    abel
  have hW : W * W = 1 := by
    have : W * W = W - W * E * F - W * E' * F' + W * E' * F + W * E * F' := by
      conv_lhs => rw [show W * W = W * (1 - E * F - E' * F' + E' * F + E * F') from rfl]
      simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_one]
    rw [this, a1, a2]
    simp only [W]
    abel
  refine isConj_iff.2 ⟨⟨W, W, hW, hW⟩, Units.ext ?_⟩
  change W * (1 + E * (A.val - 1) * F) * W = 1 + E' * (A.val - 1) * F'
  have a4 : F * W = F' := by
    simp only [W, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h, h₁, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul]
    abel
  clear_value W
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    a1, Matrix.mul_assoc, a4]

/-- The matrix of the inclusion `S^ι → S^κ` which is given by a map of the index sets. -/
def inclusionMatrix (e : ι → κ) : Matrix κ ι S := (1 : Matrix κ κ S).submatrix id e

/-- The matrix of the projection `S^κ → S^ι` which is given by an injective map `ι → κ`. -/
def projectionMatrix (e : ι → κ) : Matrix ι κ S := (1 : Matrix κ κ S).submatrix e id

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
theorem projectionMatrix_mul (e : ι → κ) (e' : μ → κ) :
    projectionMatrix e * inclusionMatrix e' = (1 : Matrix κ κ S).submatrix e e' := by
  unfold projectionMatrix inclusionMatrix
  rw [← Matrix.submatrix_mul _ _ e id e' Function.bijective_id, Matrix.one_mul]

omit [Fintype ι] in
theorem projectionMatrix_mul_self {e : ι → κ} (he : Function.Injective e) :
    projectionMatrix e * inclusionMatrix e = (1 : Matrix ι ι S) := by
  rw [projectionMatrix_mul, Matrix.submatrix_one e he]

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
theorem projectionMatrix_mul_eq_zero {e : ι → κ} {e' : μ → κ} (h : ∀ i j, e i ≠ e' j) :
    projectionMatrix e * inclusionMatrix e' = (0 : Matrix ι μ S) := by
  rw [projectionMatrix_mul]
  ext i j
  exact Matrix.one_apply_ne (h i j)

omit [DecidableEq ι] [Fintype κ] in
/-- The summands for the indices in the range of `e` and for the other indices give the whole sum.
-/
theorem inclusionMatrix_mul_add {e : ι → κ} (he : Function.Injective e)
    [Fintype {b // b ∉ Set.range e}] :
    inclusionMatrix e * projectionMatrix e +
      inclusionMatrix (Subtype.val : {b // b ∉ Set.range e} → κ) * projectionMatrix Subtype.val =
        (1 : Matrix κ κ S) := by
  classical
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, inclusionMatrix, projectionMatrix,
    Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ha
    have h : ∑ x : {b // b ∉ Set.range e}, (if e i = x.val then if x.val = b then (1 : S) else 0
        else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right fun h => x.2 ⟨i, h⟩
    simp only [h, add_zero, he.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · have h : ∑ x : ι, (if a = e x then if e x = b then (1 : S) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ha ⟨x, h.symm⟩
    rw [h, zero_add, Finset.sum_eq_single (⟨a, ha⟩ : {b // b ∉ Set.range e})]
    · exact ite_eq_left rfl
    · exact fun x _ hx => ite_eq_right fun h => hx (Subtype.ext h.symm)
    · exact fun h => (h (Finset.mem_univ _)).elim

omit [Fintype ι] [DecidableEq ι] [Fintype μ] in
theorem inclusionMatrix_mul (e : ι → κ) (d : κ → μ) :
    inclusionMatrix d * inclusionMatrix e = (inclusionMatrix (d ∘ e) : Matrix μ ι S) := by
  ext a i
  simp only [inclusionMatrix, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp]

omit [Fintype ι] [DecidableEq ι] [Fintype μ] in
theorem projectionMatrix_mul_projectionMatrix (e : ι → κ) (d : κ → μ) :
    projectionMatrix e * projectionMatrix d = (projectionMatrix (d ∘ e) : Matrix ι μ S) := by
  ext i a
  simp only [projectionMatrix, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.comp]

variable (S) in
/-- The inclusion `GL(ι, S) → GL(κ, S)` for an injective map `ι → κ`: the matrix `A` is extended by
the identity. -/
def extendGL (e : ι → κ) (he : Function.Injective e) : GL ι S →* GL κ S :=
  extendMatrix (inclusionMatrix e) (projectionMatrix e) (projectionMatrix_mul_self he)

theorem extendGL_mul_inclusionMatrix {e : ι → κ} (he : Function.Injective e) (A : GL ι S) :
    (extendGL S e he A).val * inclusionMatrix e = inclusionMatrix e * A.val := by
  change ((1 : Matrix κ κ S) + inclusionMatrix e * (A.val - 1) * projectionMatrix e) *
    inclusionMatrix e = _
  rw [Matrix.add_mul, Matrix.mul_assoc _ (projectionMatrix e), projectionMatrix_mul_self he,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

omit [Fintype μ] [DecidableEq μ] in
theorem projectionMatrix_mul_extendGL {e : ι → κ} (he : Function.Injective e) (d : μ → κ)
    (h : ∀ i j, d i ≠ e j) (A : GL ι S) :
    projectionMatrix d * (extendGL S e he A).val = projectionMatrix d := by
  change projectionMatrix d * ((1 : Matrix κ κ S) + inclusionMatrix e * (A.val - 1) *
    projectionMatrix e) = _
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    projectionMatrix_mul_eq_zero h, Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem extendGL_extendGL {e : ι → κ} (he : Function.Injective e) {d : κ → μ}
    (hd : Function.Injective d) (A : GL ι S) :
    extendGL S d hd (extendGL S e he A) = extendGL S (d ∘ e) (hd.comp he) A :=
  (extendMatrix_extendMatrix _ _ (projectionMatrix_mul_self he) _ _
    (projectionMatrix_mul_self hd) A).trans
      (extendMatrix_congr _ (inclusionMatrix_mul e d) (projectionMatrix_mul_projectionMatrix e d) A)

theorem extendGL_eq_self {e : ι → ι} (he : e = id) (h : Function.Injective e) (A : GL ι S) :
    extendGL S e h A = A := by
  subst he
  exact extendMatrix_one A

end Extend

/-! ### The stable general linear group and `K₁` -/

section Stable

variable (S)

/-- The inclusions `GL(m, S) → GL(n, S)`, `A ↦ A ⊕ 1`, for `m ≤ n`. -/
def stabilization (m n : ℕ) (h : m ≤ n) : GL (Fin m) S →* GL (Fin n) S :=
  extendGL S (Fin.castLE h) (Fin.castLE_injective h)

instance directedSystem_stabilization :
    DirectedSystem (fun n => GL (Fin n) S) (stabilization S · · ·) where
  map_self _ A := extendMatrix_one A
  map_map _ _ _ _ _ A := extendGL_extendGL _ _ A

/-- **The stable general linear group** `GL(S)`, the direct limit of the groups `GL(n, S)`. -/
abbrev StableLinearGroup : Type u :=
  DirectLimit (fun n => GL (Fin n) S) (stabilization S)

/-- **The group `K₁(S) = GL(S)/[GL(S), GL(S)]`** of a ring `S`, written additively. -/
abbrev KOneOfRing : Type u := Additive (Group.Abelianization (StableLinearGroup S))

end Stable

namespace KOneOfRing

/-- The homomorphism `GL(n, S) → GL(S)`. -/
def toStable (n : ℕ) : GL (Fin n) S →* StableLinearGroup S where
  toFun A := (⟦⟨n, A⟩⟧ : StableLinearGroup S)
  map_one' := (DirectLimit.one_def n).symm
  map_mul' A B := (DirectLimit.mul_def (f := (stabilization S · · ·)) n A B).symm

theorem toStable_stabilization {m n : ℕ} (h : m ≤ n) (A : GL (Fin m) S) :
    toStable n (stabilization S m n h A) = toStable m A :=
  Quotient.sound ⟨n, le_rfl, h, DirectedSystem.map_self' (f := (stabilization S · · ·)) _⟩

/-- The homomorphism `GL(n, S) → K₁(S)`. -/
def finCls (n : ℕ) : GL (Fin n) S →* Multiplicative (KOneOfRing S) :=
  ((MulEquiv.multiplicativeAdditive (H := Group.Abelianization (StableLinearGroup S))).symm :
    _ →* Multiplicative (KOneOfRing S)).comp (Group.Abelianization.of.comp (toStable n))

theorem finCls_stabilization {m n : ℕ} (h : m ≤ n) (A : GL (Fin m) S) :
    finCls n (stabilization S m n h A) = finCls m A :=
  congrArg (fun z => Multiplicative.ofAdd (Additive.ofMul (Group.Abelianization.of z)))
    (toStable_stabilization h A)

/-- Conjugate matrices have the same class. -/
theorem finCls_isConj {n : ℕ} {A B : GL (Fin n) S} (h : IsConj A B) : finCls n A = finCls n B :=
  isConj_iff_eq.1 ((finCls n).map_isConj h)

/-- The class of a matrix does not change under extension by the identity on a complement. -/
theorem finCls_extendMatrix {m n : ℕ} (E : Matrix (Fin n) (Fin m) S) (F : Matrix (Fin m) (Fin n) S)
    (h : F * E = 1) (A : GL (Fin m) S) : finCls n (extendMatrix E F h A) = finCls m A := by
  let N := max n m
  -- after stabilization every extension of `A` is conjugate to the extension to the last indices
  have key {n : ℕ} (hn : n ≤ N) (E : Matrix (Fin n) (Fin m) S) (F : Matrix (Fin m) (Fin n) S)
      (h : F * E = 1) : finCls n (extendMatrix E F h A) =
        finCls (N + m) (extendGL S (Fin.natAdd N) (Fin.natAdd_injective m N) A) := by
    have hle : n ≤ N + m := hn.trans (Nat.le_add_right N m)
    have hne (i : Fin n) (j : Fin m) : Fin.castLE hle i ≠ Fin.natAdd N j := fun h =>
      absurd (congrArg Fin.val h) (ne_of_lt (lt_of_lt_of_le i.2 (hn.trans (Nat.le_add_right N _))))
    rw [← finCls_stabilization hle]
    refine (congrArg _ (extendMatrix_extendMatrix E F h _ _
      (projectionMatrix_mul_self (Fin.castLE_injective hle)) A)).trans (finCls_isConj ?_)
    refine extendMatrix_isConj _ _ ?_ ?_ A
    · rw [Matrix.mul_assoc, projectionMatrix_mul_eq_zero hne, Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, projectionMatrix_mul_eq_zero fun i j => (hne j i).symm,
        Matrix.zero_mul]
  rw [key (le_max_left n m), ← key (le_max_right n m) 1 1 (Matrix.mul_one 1), extendMatrix_one]

section Classes

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix `A` with respect to an enumeration of the index set. -/
def enumerate (e : ι ≃ Fin (Fintype.card ι)) : GL ι S →* GL (Fin (Fintype.card ι)) S :=
  extendGL S e e.injective

/-- **The class `[A]` in `K₁(S)`** of an invertible matrix over a finite index set, as a
homomorphism to the group `K₁(S)` in multiplicative notation. -/
def clsHom (S : Type u) [Ring S] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι S →* Multiplicative (KOneOfRing S) :=
  (finCls _).comp (enumerate (Fintype.equivFin ι))

/-- **The class `[A]` in `K₁(S)`** of an invertible matrix over a finite index set. -/
def cls (A : GL ι S) : KOneOfRing S := (clsHom S ι A).toAdd

theorem cls_mul (A B : GL ι S) : cls (A * B) = cls A + cls B :=
  congrArg Multiplicative.toAdd (map_mul (clsHom S ι) A B)

@[simp]
theorem cls_one : cls (1 : GL ι S) = 0 :=
  congrArg Multiplicative.toAdd (map_one (clsHom S ι))

theorem cls_inv (A : GL ι S) : cls A⁻¹ = -cls A :=
  congrArg Multiplicative.toAdd (map_inv (clsHom S ι) A)

theorem cls_isConj {A B : GL ι S} (h : IsConj A B) : cls A = cls B :=
  congrArg Multiplicative.toAdd (isConj_iff_eq.1 ((clsHom S ι).map_isConj h))

theorem cls_fin {n : ℕ} (A : GL (Fin n) S) : cls A = (finCls n A).toAdd :=
  congrArg Multiplicative.toAdd (finCls_extendMatrix _ _
    (projectionMatrix_mul_self (Fintype.equivFin (Fin n)).injective) A)

/-- The class of a matrix does not change under extension by the identity on a complement. -/
theorem cls_extendMatrix (E : Matrix κ ι S) (F : Matrix ι κ S) (h : F * E = 1) (A : GL ι S) :
    cls (extendMatrix E F h A) = cls A := by
  let a := Fintype.equivFin ι
  let b := Fintype.equivFin κ
  -- `A` is the extension of the matrix with respect to the enumeration
  have hA : extendGL S a.symm a.symm.injective (enumerate a A) = A := by
    exact (extendGL_extendGL _ _ A).trans (extendGL_eq_self a.symm_comp_self _ A)
  have h1 := projectionMatrix_mul_self (S := S) a.symm.injective
  have h2 := projectionMatrix_mul_self (S := S) b.injective
  let E' : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) S :=
    inclusionMatrix b * (E * inclusionMatrix a.symm)
  let F' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) S :=
    projectionMatrix a.symm * F * projectionMatrix b
  have h3 : F' * E' = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (projectionMatrix b), h2, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc F, h, Matrix.one_mul, h1]
  have h4 : enumerate b (extendMatrix E F h A) = extendMatrix E' F' h3 (enumerate a A) := by
    conv_lhs => rw [← hA]
    refine (congrArg (extendGL S b b.injective) (extendMatrix_extendMatrix _ _ h1 E F h _)).trans ?_
    exact extendMatrix_extendMatrix _ _ _ _ _ h2 _
  exact congrArg Multiplicative.toAdd ((congrArg (finCls _) h4).trans
    (finCls_extendMatrix E' F' h3 (enumerate a A)))

theorem cls_extendGL (e : ι → κ) (he : Function.Injective e) (A : GL ι S) :
    cls (extendGL S e he A) = cls A :=
  cls_extendMatrix _ _ _ A

/-! ### Block triangular matrices -/

/-- If `P Y = 0`, then `1 + Y P` is a commutator after stabilization, and its class is zero. -/
theorem cls_eq_zero (Y : Matrix ι κ S) (P : Matrix κ ι S) (h : P * Y = 0) (U : GL ι S)
    (hU : U.val = 1 + Y * P) : cls U = 0 := by
  let V : GL (ι ⊕ κ) S := ⟨fromBlocks 1 Y 0 1, fromBlocks 1 (-Y) 0 1, by
    simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let W : GL (ι ⊕ κ) S := ⟨fromBlocks 1 0 P 1, fromBlocks 1 0 (-P) 1, by
    simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  have key : extendGL S Sum.inl Sum.inl_injective U = V * W * V⁻¹ * W⁻¹ := by
    refine Units.ext ?_
    change 1 + inclusionMatrix Sum.inl * (U.val - 1) * projectionMatrix Sum.inl =
      fromBlocks 1 Y 0 1 * fromBlocks 1 0 P 1 * fromBlocks 1 (-Y) 0 1 * fromBlocks 1 0 (-P) 1
    have hl : inclusionMatrix Sum.inl * (Y * P) * projectionMatrix Sum.inl =
        (fromBlocks (Y * P) 0 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) S) := by
      ext (i | i) (j | j) <;>
        simp [inclusionMatrix, projectionMatrix, Matrix.mul_apply, Matrix.one_apply]
    rw [hU, add_sub_cancel_left, hl, ← fromBlocks_one, fromBlocks_add]
    simp only [fromBlocks_multiply, h, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul,
      Matrix.mul_assoc, neg_zero]
    congr 1 <;> abel
  rw [← cls_extendGL (Sum.inl : ι → ι ⊕ κ) Sum.inl_injective, key, cls_mul, cls_mul, cls_mul,
    cls_inv, cls_inv]
  abel

theorem extendGL_inl (A : GL ι S) :
    (extendGL S (Sum.inl : ι → ι ⊕ κ) Sum.inl_injective A).val = fromBlocks A.val 0 0 1 := by
  change (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) S) + inclusionMatrix (Sum.inl : ι → ι ⊕ κ) * (A.val - 1) *
    projectionMatrix Sum.inl = _
  ext (i | i) (j | j) <;>
    simp [inclusionMatrix, projectionMatrix, Matrix.mul_apply, Matrix.one_apply]

theorem extendGL_inr (B : GL κ S) :
    (extendGL S (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective B).val = fromBlocks 1 0 0 B.val := by
  change (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) S) + inclusionMatrix (Sum.inr : κ → ι ⊕ κ) * (B.val - 1) *
    projectionMatrix Sum.inr = _
  ext (i | i) (j | j) <;>
    simp [inclusionMatrix, projectionMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- **The class of a block triangular matrix** with the diagonal blocks `A` and `B` is
`[A] + [B]`. -/
theorem cls_fromBlocks (A : GL ι S) (C : Matrix ι κ S) (B : GL κ S) (T : GL (ι ⊕ κ) S)
    (hT : T.val = fromBlocks A.val C 0 B.val) : cls T = cls A + cls B := by
  let Y : Matrix (ι ⊕ κ) κ S := fromRows (A⁻¹.val * C) 0
  let P : Matrix κ (ι ⊕ κ) S := fromCols 0 1
  have hPY : P * Y = 0 := by simp [P, Y, fromCols_mul_fromRows]
  have hYP : Y * P = fromBlocks 0 (A⁻¹.val * C) 0 0 := by
    ext (i | i) (j | j) <;> simp [P, Y, Matrix.mul_apply, Matrix.one_apply]
  have hYY : Y * P * (Y * P) = 0 := by
    rw [Matrix.mul_assoc Y P, ← Matrix.mul_assoc P, hPY, Matrix.zero_mul, Matrix.mul_zero]
  let U : GL (ι ⊕ κ) S := ⟨1 + Y * P, 1 - Y * P, by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hYY]
    abel, by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hYY]
    abel⟩
  have hTU : T = extendGL S Sum.inl Sum.inl_injective A *
      extendGL S Sum.inr Sum.inr_injective B * U := by
    refine Units.ext ?_
    change T.val = (extendGL S Sum.inl Sum.inl_injective A).val *
      (extendGL S Sum.inr Sum.inr_injective B).val * (1 + Y * P)
    rw [extendGL_inl, extendGL_inr, hT, hYP, ← fromBlocks_one, fromBlocks_add]
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [hTU, cls_mul, cls_mul, cls_extendGL, cls_extendGL, cls_eq_zero Y P hPY U rfl, add_zero]

end Classes

/-! ### The universal property and functoriality -/

/-- **The universal property of `K₁(S)`.** Compatible homomorphisms `GL(n, S) → G` to an abelian
group induce a homomorphism `K₁(S) → G`. -/
def lift {G : Type v} [AddCommGroup G] (φ : ∀ n, GL (Fin n) S →* Multiplicative G)
    (h : ∀ m n (hmn : m ≤ n) A, φ n (stabilization S m n hmn A) = φ m A) : KOneOfRing S →+ G :=
  MonoidHom.toAdditive (β := Multiplicative G) (Group.Abelianization.lift
    { toFun := DirectLimit.lift _ (fun n => φ n) fun m n hmn A => (h m n hmn A).symm
      map_one' := DirectLimit.lift_one (fun n => φ n) _
      map_mul' := DirectLimit.lift_mul (fun n => φ n) _ })

theorem lift_cls {G : Type v} [AddCommGroup G] (φ : ∀ n, GL (Fin n) S →* Multiplicative G)
    (h : ∀ m n (hmn : m ≤ n) A, φ n (stabilization S m n hmn A) = φ m A) {n : ℕ}
    (A : GL (Fin n) S) : lift φ h (cls A) = (φ n A).toAdd := by
  rw [cls_fin]
  rfl

/-- Every element of `K₁(S)` is the class of a matrix. -/
theorem exists_cls (a : KOneOfRing S) : ∃ (n : ℕ) (A : GL (Fin n) S), cls A = a := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain ⟨n, A, rfl⟩ := DirectLimit.exists_eq_mk _ g
  exact ⟨n, A, (cls_fin A).trans hg⟩

/-- Two homomorphisms on `K₁(S)` are equal if they agree on the classes of matrices. -/
theorem hom_ext {G : Type v} [AddCommGroup G] {f g : KOneOfRing S →+ G}
    (h : ∀ (n : ℕ) (A : GL (Fin n) S), f (cls A) = g (cls A)) : f = g :=
  AddMonoidHom.ext fun a => by
    obtain ⟨n, A, rfl⟩ := exists_cls a
    exact h n A

variable {T : Type v} [Ring T]

theorem map_extendMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : S →+* T) (e : ι → κ) (he : Function.Injective e) (A : GL ι S) :
    Units.map f.mapMatrix.toMonoidHom (extendGL S e he A) =
      extendGL T e he (Units.map f.mapMatrix.toMonoidHom A) := by
  refine Units.ext ?_
  change ((1 : Matrix κ κ S) + inclusionMatrix e * (A.val - 1) * projectionMatrix e).map f =
    (1 : Matrix κ κ T) + inclusionMatrix e * (A.val.map f - 1) * projectionMatrix e
  simp only [inclusionMatrix, projectionMatrix, Matrix.map_add _ (map_add f),
    Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f),
    ← Matrix.submatrix_map]

/-- The homomorphism `K₁(S) → K₁(T)` which is induced by a ring homomorphism. -/
def map (f : S →+* T) : KOneOfRing S →+ KOneOfRing T :=
  lift (fun n => (clsHom T (Fin n)).comp (Units.map f.mapMatrix.toMonoidHom)) fun _ _ _ A =>
    congrArg Multiplicative.ofAdd ((congrArg cls (map_extendMatrix f _ _ A)).trans
      (cls_extendGL _ _ _))

theorem map_cls {ι : Type*} [Fintype ι] [DecidableEq ι] (f : S →+* T) (A : GL ι S) :
    map f (cls A) = cls (Units.map f.mapMatrix.toMonoidHom A) := by
  let e := Fintype.equivFin ι
  rw [← cls_extendGL e e.injective A, ← cls_extendGL e e.injective, ← map_extendMatrix]
  exact lift_cls _ _ _

/-- A ring isomorphism `S ≅ T` induces an isomorphism `K₁(S) ≅ K₁(T)`. -/
def mapEquiv (f : S ≃+* T) : KOneOfRing S ≃+ KOneOfRing T :=
  AddMonoidHom.toAddEquiv (map f.toRingHom) (map f.symm.toRingHom)
    (hom_ext fun n A => by
      refine (congrArg (map _) (map_cls _ A)).trans ((map_cls _ _).trans (congrArg cls ?_))
      exact Units.ext (Matrix.ext fun i j => f.symm_apply_apply _))
    (hom_ext fun n A => by
      refine (congrArg (map _) (map_cls _ A)).trans ((map_cls _ _).trans (congrArg cls ?_))
      exact Units.ext (Matrix.ext fun i j => f.apply_symm_apply _))

theorem mapEquiv_cls {ι : Type*} [Fintype ι] [DecidableEq ι] (f : S ≃+* T) (A : GL ι S) :
    mapEquiv f (cls A) = cls (Units.map f.toRingHom.mapMatrix.toMonoidHom A) :=
  map_cls _ A

end KOneOfRing

end TopComb
