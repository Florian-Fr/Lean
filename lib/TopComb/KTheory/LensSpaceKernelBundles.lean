module

public import TopComb.KTheory.BundleClass
public import TopComb.TransformationGroups.BundleGrothendieckGroup.FreeAction
public import TopComb.TransformationGroups.SuspensionKTheoryHomotopy

@[expose] public section

/-!
# Vector bundles and families of projections

Let `X` be a compact Hausdorff space. The images of the projections of a continuous family
`P : X → M_N(ℂ)` form a complex vector bundle over `X`. Two families define isomorphic bundles if
and only if they are Murray–von Neumann equivalent, and every bundle over `X` is isomorphic to the
bundle of a family, as it is a retract of a trivial bundle. Therefore the group `K X` of families of
projections is the Grothendieck group of the isomorphism classes of complex vector bundles over `X`
(M. F. Atiyah, *K-theory*, Sections 1.4 and 2.1).

* `TopComb.TopVectorBundle.matrixHom`, `TopComb.TopVectorBundle.homMatrix`: the endomorphisms of
  trivial bundles are families of matrices;
* `TopComb.TopVectorBundle.Splits D p`: the bundle `D` is a retract of the trivial bundle
  `X × ℂⁿ`, and the composition `X × ℂⁿ → D → X × ℂⁿ` is the family `p`;
* `TopComb.TopVectorBundle.Splits.nonempty_iso`, `TopComb.TopVectorBundle.Splits.equivalent`: such
  bundles are isomorphic if and only if the families are algebraically equivalent;
* `TopComb.KTheory.vectBundleEquiv`, `TopComb.KTheory.kBundleEquiv`: the isomorphisms with the
  monoid of isomorphism classes of vector bundles, and with its Grothendieck group.
-/

noncomputable section

open CategoryTheory Function Topology Matrix
open Bundle (TotalSpace)
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle Algebra KTheory

namespace TopVectorBundle

variable {X : Type} [TopologicalSpace X]

/-- The trivial bundle `X × ℂⁿ`. -/
abbrev coordinateBundle (X : Type) [TopologicalSpace X] (n : ℕ) : TopVectorBundle.{0, 0, 0} ℂ X :=
  product ℂ X (Fin n → ℂ)

/-- The morphism `X × ℂⁿ → X × ℂᵐ` of a continuous family of matrices. -/
def matrixHom {n m : ℕ} (a : C(X, Matrix (Fin m) (Fin n) ℂ)) :
    coordinateBundle X n ⟶ coordinateBundle X m :=
  Hom.ofLinearAt (fun e => (productHomeomorph ℂ X (Fin m → ℂ)).symm
      (e.proj, a e.proj *ᵥ (productHomeomorph ℂ X (Fin n → ℂ) e).2))
    ((productHomeomorph ℂ X (Fin m → ℂ)).symm.continuous.comp
      ((coordinateBundle X n).continuous_proj.prodMk
        ((a.continuous.comp (coordinateBundle X n).continuous_proj).matrix_mulVec
          (continuous_snd.comp (productHomeomorph ℂ X (Fin n → ℂ)).continuous))))
    fun x => ⟨(a x).mulVecLin, fun _ => rfl⟩

/-- The linear map of the fibres of a morphism between trivial bundles. -/
def coordinateMap {n m : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m) (x : X) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  Hom.app f x

theorem coordinateMap_matrixHom {n m : ℕ} (a : C(X, Matrix (Fin m) (Fin n) ℂ)) (x : X)
    (v : Fin n → ℂ) : coordinateMap (matrixHom a) x v = a x *ᵥ v :=
  TotalSpace.mk_injective (F := Unit) (E := (coordinateBundle X m).Fiber) x
    (Hom.total_ofLinearAt (E := coordinateBundle X n) (F := coordinateBundle X m) _ _ _ ⟨x, v⟩)

theorem continuous_coordinateMap {n m : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m) :
    Continuous fun p : X × (Fin n → ℂ) => coordinateMap f p.1 p.2 :=
  continuous_snd.comp ((productHomeomorph ℂ X (Fin m → ℂ)).continuous.comp
    ((Hom.continuous f).comp (productHomeomorph ℂ X (Fin n → ℂ)).symm.continuous))

/-- The continuous family of matrices of a morphism `X × ℂⁿ → X × ℂᵐ`. -/
def homMatrix {n m : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m) :
    C(X, Matrix (Fin m) (Fin n) ℂ) where
  toFun x := LinearMap.toMatrix' (coordinateMap f x)
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => by
    simp only [LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp ((continuous_coordinateMap f).comp
      (continuous_id.prodMk continuous_const))

theorem homMatrix_mulVec {n m : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m) (x : X)
    (v : Fin n → ℂ) : homMatrix f x *ᵥ v = coordinateMap f x v :=
  LinearMap.toMatrix'_mulVec _ _

theorem coordinateHom_ext {n m : ℕ} {f g : coordinateBundle X n ⟶ coordinateBundle X m}
    (h : ∀ x v, coordinateMap f x v = coordinateMap g x v) : f = g :=
  hom_ext fun e => congrArg (TotalSpace.mk e.proj) (h e.proj e.2)

theorem matrixHom_homMatrix {n m : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m) :
    matrixHom (homMatrix f) = f :=
  coordinateHom_ext fun x v => by rw [coordinateMap_matrixHom, homMatrix_mulVec]

theorem matrixHom_comp {n m l : ℕ} (a : C(X, Matrix (Fin m) (Fin n) ℂ))
    (b : C(X, Matrix (Fin l) (Fin m) ℂ)) (c : C(X, Matrix (Fin l) (Fin n) ℂ))
    (h : ∀ x, b x * a x = c x) : matrixHom a ≫ matrixHom b = matrixHom c :=
  coordinateHom_ext fun x v => by
    change coordinateMap (matrixHom b) x (coordinateMap (matrixHom a) x v) = _
    rw [coordinateMap_matrixHom, coordinateMap_matrixHom, coordinateMap_matrixHom,
      Matrix.mulVec_mulVec, h]

theorem homMatrix_eq_of {n m : ℕ} {f : coordinateBundle X n ⟶ coordinateBundle X m}
    {a : C(X, Matrix (Fin m) (Fin n) ℂ)} (h : f = matrixHom a) (x : X) : homMatrix f x = a x :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [homMatrix_mulVec, h, coordinateMap_matrixHom]

theorem homMatrix_comp {n m l : ℕ} (f : coordinateBundle X n ⟶ coordinateBundle X m)
    (g : coordinateBundle X m ⟶ coordinateBundle X l) (x : X) :
    homMatrix g x * homMatrix f x = homMatrix (f ≫ g) x :=
  (homMatrix_eq_of (a := ⟨fun x => homMatrix g x * homMatrix f x,
    (homMatrix g).continuous.matrix_mul (homMatrix f).continuous⟩)
    (by
      rw [← matrixHom_comp (homMatrix f) (homMatrix g) _ fun _ => rfl, matrixHom_homMatrix,
        matrixHom_homMatrix]) x).symm

/-! ### Retracts of trivial bundles -/

/-- The bundle `D` is a retract of the trivial bundle `X × ℂⁿ`, and the composition
`X × ℂⁿ → D → X × ℂⁿ` is given by the family `p` of matrices. -/
def Splits (D : TopVectorBundle.{0, 0, 0} ℂ X) {n : ℕ} (p : C(X, Matrix (Fin n) (Fin n) ℂ)) :
    Prop :=
  ∃ (i : D ⟶ coordinateBundle X n) (r : coordinateBundle X n ⟶ D),
    i ≫ r = 𝟙 D ∧ r ≫ i = matrixHom p

namespace Splits

variable {D D' : TopVectorBundle.{0, 0, 0} ℂ X} {n m : ℕ} {p : C(X, Matrix (Fin n) (Fin n) ℂ)}
  {q : C(X, Matrix (Fin m) (Fin m) ℂ)}

/-- The family of a retract consists of idempotent matrices. -/
theorem mul_self (h : D.Splits p) (x : X) : p x * p x = p x := by
  obtain ⟨i, r, h1, h2⟩ := h
  have h3 : matrixHom p ≫ matrixHom p = matrixHom p := by
    rw [← h2, Category.assoc, reassoc_of% h1]
  rw [matrixHom_comp p p ⟨fun x => p x * p x, p.continuous.matrix_mul p.continuous⟩
    fun _ => rfl] at h3
  exact (homMatrix_eq_of rfl x).symm.trans (homMatrix_eq_of h3 x)

/-- **Algebraically equivalent families define isomorphic bundles.** -/
theorem nonempty_iso (h : D.Splits p) (h' : D'.Splits q) (a : C(X, Matrix (Fin m) (Fin n) ℂ))
    (b : C(X, Matrix (Fin n) (Fin m) ℂ)) (hba : ∀ x, b x * a x = p x)
    (hab : ∀ x, a x * b x = q x) : Nonempty (D ≅ D') := by
  have hp := h.mul_self
  have hq := h'.mul_self
  obtain ⟨i, r, h1, h2⟩ := h
  obtain ⟨i', r', h1', h2'⟩ := h'
  have h3 : matrixHom a ≫ matrixHom q ≫ matrixHom b = matrixHom p := by
    rw [matrixHom_comp q b ⟨fun x => b x * q x, b.continuous.matrix_mul q.continuous⟩
      fun _ => rfl]
    refine matrixHom_comp _ _ _ fun x => ?_
    change b x * q x * a x = p x
    rw [← hab, ← Matrix.mul_assoc, hba, Matrix.mul_assoc, hba, hp]
  have h4 : matrixHom b ≫ matrixHom p ≫ matrixHom a = matrixHom q := by
    rw [matrixHom_comp p a ⟨fun x => a x * p x, a.continuous.matrix_mul p.continuous⟩
      fun _ => rfl]
    refine matrixHom_comp _ _ _ fun x => ?_
    change a x * p x * b x = q x
    rw [← hba, ← Matrix.mul_assoc, hab, Matrix.mul_assoc, hab, hq]
  refine ⟨⟨i ≫ matrixHom a ≫ r', i' ≫ matrixHom b ≫ r, ?_, ?_⟩⟩
  · have : (i ≫ matrixHom a ≫ r') ≫ i' ≫ matrixHom b ≫ r =
        i ≫ (matrixHom a ≫ (r' ≫ i') ≫ matrixHom b) ≫ r := by simp only [Category.assoc]
    rw [this, h2', h3, ← h2, Category.assoc, h1, Category.comp_id, h1]
  · have : (i' ≫ matrixHom b ≫ r) ≫ i ≫ matrixHom a ≫ r' =
        i' ≫ (matrixHom b ≫ (r ≫ i) ≫ matrixHom a) ≫ r' := by simp only [Category.assoc]
    rw [this, h2, h4, ← h2', Category.assoc, h1', Category.comp_id, h1']

/-- A bundle which is isomorphic to a retract is a retract by the same family. -/
theorem of_iso (h : D.Splits p) (φ : D ≅ D') : D'.Splits p := by
  obtain ⟨i, r, h1, h2⟩ := h
  exact ⟨φ.inv ≫ i, r ≫ φ.hom, by rw [Category.assoc, reassoc_of% h1, φ.inv_hom_id],
    by rw [Category.assoc, φ.hom_inv_id_assoc, h2]⟩

/-- **Isomorphic bundles have algebraically equivalent families.** -/
theorem equivalent (h : D.Splits p) (h' : D'.Splits q) (φ : D ≅ D') :
    ∃ (a : C(X, Matrix (Fin m) (Fin n) ℂ)) (b : C(X, Matrix (Fin n) (Fin m) ℂ)),
      ∀ x, a x * b x = q x ∧ b x * a x = p x := by
  obtain ⟨i, r, h1, h2⟩ := h
  obtain ⟨i', r', h1', h2'⟩ := h'
  refine ⟨homMatrix (r ≫ φ.hom ≫ i'), homMatrix (r' ≫ φ.inv ≫ i), fun x => ⟨?_, ?_⟩⟩
  · rw [homMatrix_comp]
    refine homMatrix_eq_of ?_ x
    rw [Category.assoc, Category.assoc, reassoc_of% h1, φ.inv_hom_id_assoc, h2']
  · rw [homMatrix_comp]
    refine homMatrix_eq_of ?_ x
    rw [Category.assoc, Category.assoc, reassoc_of% h1', φ.hom_inv_id_assoc, h2]

/-- A bundle is also a retract by every algebraically equivalent family. -/
theorem of_equivalent (h : D.Splits p) (a : C(X, Matrix (Fin m) (Fin n) ℂ))
    (b : C(X, Matrix (Fin n) (Fin m) ℂ)) (hab : ∀ x, a x * b x = q x)
    (hba : ∀ x, b x * a x = p x) (hq : ∀ x, q x * q x = q x) : D.Splits q := by
  have hp := h.mul_self
  obtain ⟨i, r, h1, h2⟩ := h
  refine ⟨i ≫ matrixHom a, matrixHom b ≫ r, ?_, ?_⟩
  · have : (i ≫ matrixHom a) ≫ matrixHom b ≫ r = i ≫ (matrixHom a ≫ matrixHom b) ≫ r := by
      simp only [Category.assoc]
    rw [this, matrixHom_comp a b p hba, ← h2, Category.assoc, h1, Category.comp_id, h1]
  · have : (matrixHom b ≫ r) ≫ i ≫ matrixHom a = matrixHom b ≫ (r ≫ i) ≫ matrixHom a := by
      simp only [Category.assoc]
    rw [this, h2, matrixHom_comp p a ⟨fun x => a x * p x, a.continuous.matrix_mul p.continuous⟩
      fun _ => rfl]
    refine matrixHom_comp _ _ _ fun x => ?_
    change a x * p x * b x = q x
    rw [← hba, ← Matrix.mul_assoc, hab, Matrix.mul_assoc, hab, hq]

end Splits

theorem blockSum_mulVec {N M : ℕ} (P : Proj X N) (Q : Proj X M) (x : X) (v : Fin (N + M) → ℂ) :
    P.blockSum Q x *ᵥ v = Sum.elim (P x *ᵥ fun a => v (Fin.castAdd M a))
      (Q x *ᵥ fun a => v (Fin.natAdd N a)) ∘ finSumFinEquiv.symm := by
  rw [Proj.blockSum_apply, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rfl

/-- A Whitney sum of retracts of trivial bundles. -/
theorem Splits.whitneySum {D D' : TopVectorBundle.{0, 0, 0} ℂ X} {N M : ℕ} {P : Proj X N}
    {Q : Proj X M} (h : D.Splits P.toFun) (h' : D'.Splits Q.toFun) :
    (D.whitneySum D').Splits (P.blockSum Q).toFun := by
  obtain ⟨i, r, h1, h2⟩ := h
  obtain ⟨i', r', h1', h2'⟩ := h'
  let ι : ∀ x, D.Fiber x →ₗ[ℂ] (Fin N → ℂ) := fun x => Hom.app i x
  let ι' : ∀ x, D'.Fiber x →ₗ[ℂ] (Fin M → ℂ) := fun x => Hom.app i' x
  let ρ : ∀ x, (Fin N → ℂ) →ₗ[ℂ] D.Fiber x := fun x => Hom.app r x
  let ρ' : ∀ x, (Fin M → ℂ) →ₗ[ℂ] D'.Fiber x := fun x => Hom.app r' x
  have hι : Continuous fun e : D.Total => ι e.proj e.2 :=
    continuous_snd.comp ((productHomeomorph ℂ X (Fin N → ℂ)).continuous.comp (Hom.continuous i))
  have hι' : Continuous fun e : D'.Total => ι' e.proj e.2 :=
    continuous_snd.comp ((productHomeomorph ℂ X (Fin M → ℂ)).continuous.comp (Hom.continuous i'))
  have hρ : Continuous fun q : X × (Fin N → ℂ) => (⟨q.1, ρ q.1 q.2⟩ : D.Total) :=
    (Hom.continuous r).comp (productHomeomorph ℂ X (Fin N → ℂ)).symm.continuous
  have hρ' : Continuous fun q : X × (Fin M → ℂ) => (⟨q.1, ρ' q.1 q.2⟩ : D'.Total) :=
    (Hom.continuous r').comp (productHomeomorph ℂ X (Fin M → ℂ)).symm.continuous
  have e1 : ∀ x v, ρ x (ι x v) = v := fun x v => TotalSpace.mk_injective (F := Unit) x
    (congrArg (fun f : D ⟶ D => Hom.total f ⟨x, v⟩) h1)
  have e1' : ∀ x v, ρ' x (ι' x v) = v := fun x v => TotalSpace.mk_injective (F := Unit) x
    (congrArg (fun f : D' ⟶ D' => Hom.total f ⟨x, v⟩) h1')
  have e2 : ∀ x v, ι x (ρ x v) = P x *ᵥ v := fun x v =>
    (congrArg (fun f => coordinateMap f x v) h2).trans (coordinateMap_matrixHom _ x v)
  have e2' : ∀ x v, ι' x (ρ' x v) = Q x *ᵥ v := fun x v =>
    (congrArg (fun f => coordinateMap f x v) h2').trans (coordinateMap_matrixHom _ x v)
  let j : ∀ x, D.Fiber x × D'.Fiber x →ₗ[ℂ] (Fin (N + M) → ℂ) := fun x =>
    LinearMap.funLeft ℂ ℂ finSumFinEquiv.symm ∘ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin M) ℂ ℂ).symm.toLinearMap ∘ₗ
        (ι x).prodMap (ι' x)
  let s : ∀ x, (Fin (N + M) → ℂ) →ₗ[ℂ] D.Fiber x × D'.Fiber x := fun x =>
    (ρ x ∘ₗ LinearMap.funLeft ℂ ℂ (Fin.castAdd M)).prod
      (ρ' x ∘ₗ LinearMap.funLeft ℂ ℂ (Fin.natAdd N))
  have hj : ∀ x p, j x p = Sum.elim (ι x p.1) (ι' x p.2) ∘ finSumFinEquiv.symm := fun _ _ => rfl
  have hj1 : ∀ x p a, j x p (Fin.castAdd M a) = ι x p.1 a := fun x p a => by
    rw [hj, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  have hj2 : ∀ x p a, j x p (Fin.natAdd N a) = ι' x p.2 a := fun x p a => by
    rw [hj, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  let f : D.whitneySum D' ⟶ coordinateBundle X (N + M) :=
    Hom.ofLinearAt (fun e => (productHomeomorph ℂ X (Fin (N + M) → ℂ)).symm (e.proj, j e.proj e.2))
      ((productHomeomorph ℂ X (Fin (N + M) → ℂ)).symm.continuous.comp
        ((D.whitneySum D').continuous_proj.prodMk (continuous_pi fun a => by
          refine Fin.addCases (fun a => ?_) (fun a => ?_) a
          · exact ((continuous_apply a).comp (hι.comp (D.continuous_whitneyFst D'))).congr
              fun e => (hj1 e.proj e.2 a).symm
          · exact ((continuous_apply a).comp (hι'.comp (D.continuous_whitneySnd D'))).congr
              fun e => (hj2 e.proj e.2 a).symm)))
      fun x => ⟨j x, fun _ => rfl⟩
  let g : coordinateBundle X (N + M) ⟶ D.whitneySum D' :=
    Hom.ofLinearAt (fun e => ⟨e.proj, s e.proj e.2⟩)
      (continuous_whitneySum_iff.2 ⟨(coordinateBundle X (N + M)).continuous_proj,
        hρ.comp ((continuous_fst.prodMk ((continuous_pi fun a =>
          (continuous_apply (Fin.castAdd M a))).comp continuous_snd)).comp
            (productHomeomorph ℂ X (Fin (N + M) → ℂ)).continuous),
        hρ'.comp ((continuous_fst.prodMk ((continuous_pi fun a =>
          (continuous_apply (Fin.natAdd N a))).comp continuous_snd)).comp
            (productHomeomorph ℂ X (Fin (N + M) → ℂ)).continuous)⟩)
      fun x => ⟨s x, fun _ => rfl⟩
  have hf : ∀ e, Hom.total f e = ⟨e.proj, j e.proj e.2⟩ := Hom.total_ofLinearAt _ _ _
  have hg : ∀ e, Hom.total g e = ⟨e.proj, s e.proj e.2⟩ := Hom.total_ofLinearAt _ _ _
  refine ⟨f, g, hom_ext fun e => ?_, hom_ext fun e => ?_⟩
  · rw [total_comp, hf, hg]
    exact congrArg (TotalSpace.mk e.proj) (Prod.ext
      ((congrArg (ρ e.proj) (funext fun a => hj1 e.proj e.2 a)).trans (e1 e.proj _))
      ((congrArg (ρ' e.proj) (funext fun a => hj2 e.proj e.2 a)).trans (e1' e.proj _)))
  · rw [total_comp, hg, hf]
    refine congrArg (TotalSpace.mk e.proj) (Eq.trans ?_ (coordinateMap_matrixHom _ e.proj _).symm)
    refine Eq.trans ?_ (blockSum_mulVec P Q e.proj _).symm
    refine (hj _ _).trans (congrArg (· ∘ _) (congrArg₂ Sum.elim ?_ ?_))
    · exact e2 _ _
    · exact e2' _ _

/-- The bundle of the images of a family of projections. -/
def ofProj {N : ℕ} (P : Proj X N) : TopVectorBundle.{0, 0, 0} ℂ X :=
  Hom.range (matrixHom P.toFun) fun x v => by
    refine (coordinateMap_matrixHom P.toFun x _).trans ?_
    refine (congrArg (P x *ᵥ ·) (coordinateMap_matrixHom P.toFun x v)).trans ?_
    refine Eq.trans ?_ (coordinateMap_matrixHom P.toFun x v).symm
    exact (Matrix.mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (P.mul_self x))

theorem splits_ofProj {N : ℕ} (P : Proj X N) : (ofProj P).Splits P.toFun :=
  ⟨Hom.rangeIncl _ _, Hom.rangeRestrict _ _, hom_ext (Hom.rangeRestrict_rangeIncl _ _),
    hom_ext fun _ => rfl⟩

/-- A retract of a trivial bundle `X × V` is a retract of a trivial bundle `X × ℂⁿ`. -/
theorem exists_splits_of_retraction {D : TopVectorBundle.{0, 0, 0} ℂ X} {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] (i : D ⟶ product ℂ X V)
    (r : product ℂ X V ⟶ D) (h : i ≫ r = 𝟙 D) : ∃ (n : ℕ) (P : Proj X n), D.Splits P.toFun := by
  let L := EquivariantVectorBundle.coordinates ℂ V
  let T : (product ℂ X V).Total → (coordinateBundle X (Module.finrank ℂ V)).Total := fun e =>
    (productHomeomorph ℂ X _).symm (e.proj, L (productHomeomorph ℂ X V e).2)
  let T' : (coordinateBundle X (Module.finrank ℂ V)).Total → (product ℂ X V).Total := fun e =>
    (productHomeomorph ℂ X V).symm (e.proj, L.symm (productHomeomorph ℂ X _ e).2)
  let l : product ℂ X V ⟶ coordinateBundle X (Module.finrank ℂ V) :=
    Hom.ofLinearAt T ((productHomeomorph ℂ X _).symm.continuous.comp
      ((product ℂ X V).continuous_proj.prodMk (L.continuous.comp
        (continuous_snd.comp (productHomeomorph ℂ X V).continuous))))
      fun _ => ⟨L.toLinearEquiv.toLinearMap, fun _ => rfl⟩
  let l' : coordinateBundle X (Module.finrank ℂ V) ⟶ product ℂ X V :=
    Hom.ofLinearAt T' ((productHomeomorph ℂ X V).symm.continuous.comp
      ((coordinateBundle X _).continuous_proj.prodMk (L.symm.continuous.comp
        (continuous_snd.comp (productHomeomorph ℂ X _).continuous))))
      fun _ => ⟨L.symm.toLinearEquiv.toLinearMap, fun _ => rfl⟩
  have hl : l ≫ l' = 𝟙 _ := hom_ext fun e =>
    (Hom.total_ofLinearAt T' _ _ _).trans ((congrArg T' (Hom.total_ofLinearAt T _ _ e)).trans
      (congrArg (TotalSpace.mk e.proj) (L.symm_apply_apply _)))
  have h1 : D.Splits (homMatrix ((l' ≫ r) ≫ i ≫ l)) :=
    ⟨i ≫ l, l' ≫ r, by rw [Category.assoc, reassoc_of% hl, h], (matrixHom_homMatrix _).symm⟩
  let e : IdemFamily X (Fin (Module.finrank ℂ V)) := ⟨_, h1.mul_self⟩
  obtain ⟨a, b, hab⟩ := e.equivalent_kaplansky
  exact ⟨_, ⟨e.kaplansky.toFun, e.kaplansky.mul_self, e.kaplansky_conjTranspose⟩,
    h1.of_equivalent a b (fun x => (hab x).1) (fun x => (hab x).2) e.kaplansky.mul_self⟩

/-- **Every vector bundle over a compact Hausdorff space is the bundle of the images of a family of
projections** (Atiyah, *K-theory*, Section 1.4). -/
theorem exists_splits [CompactSpace X] [T2Space X] (D : TopVectorBundle.{0, 0, 0} ℂ X) :
    ∃ (n : ℕ) (P : Proj X n), D.Splits P.toFun := by
  -- a vector bundle is an equivariant vector bundle for the trivial group
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have _ : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit.{1} := ChartedSpace.ofDiscreteTopology
  have _ : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) ∞ PUnit.{1} :=
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  let E : EquivariantVectorBundle.{0, 0, 0, 0} ℂ PUnit.{1} X :=
    D.invariantPullback (.id X) fun _ _ => rfl
  obtain ⟨F, hF⟩ := E.exists_isInverse_of_compactSpace
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, i, r, h⟩ := hF.exists_retraction
  obtain ⟨n, P, hP⟩ := exists_splits_of_retraction (D := D.pullback (.id X))
    ((EquivariantVectorBundle.forget ℂ PUnit.{1} X).map i)
    ((EquivariantVectorBundle.forget ℂ PUnit.{1} X).map r)
    (congrArg (EquivariantVectorBundle.forget ℂ PUnit.{1} X).map h)
  let φ : D.pullback (.id X) ≅ D :=
    isoMk (D.pullbackMap (.id X)) (D.continuous_pullbackMap _) (D.linearEquivAt_pullbackMap _)
  exact ⟨n, P, hP.of_iso φ⟩

end TopVectorBundle

/-! ### The comparison of the two K-groups -/

namespace KTheory

open TopVectorBundle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

omit [T2Space X] in
/-- **Families of projections are Murray–von Neumann equivalent if and only if their bundles are
isomorphic** (Atiyah, *K-theory*, Section 1.4). -/
theorem toVect_eq_iff_of_splits {D D' : TopVectorBundle.{0, 0, 0} ℂ X} {N M : ℕ} {P : Proj X N}
    {Q : Proj X M} (h : D.Splits P.toFun) (h' : D'.Splits Q.toFun) :
    P.toVect = Q.toVect ↔ Nonempty (D ≅ D') := by
  constructor
  · intro e
    obtain ⟨-, -, v, hc, h1, h2⟩ := Proj.toVect_eq_toVect_iff.1 e
    exact h.nonempty_iso h' ⟨v, hc⟩ ⟨_, hc.matrix_conjTranspose⟩ h1 h2
  · rintro ⟨φ⟩
    obtain ⟨a, b, hab⟩ := h.equivalent h' φ
    have h3 : (IdemFamily.ofProj P).Equivalent (IdemFamily.ofProj Q) := ⟨a, b, hab⟩
    simpa only [IdemFamily.toVect_ofProj] using h3.toVect_eq

variable (X) in
/-- **The monoid of families of projections is the monoid of isomorphism classes of complex vector
bundles** over a compact Hausdorff space. A family corresponds to the bundle of its images
(Atiyah, *K-theory*, Section 1.4). -/
def vectBundleEquiv : Vect X ≃+ TopVectorBundle.IsoClasses.{0, 0, 0} ℂ X :=
  let f : Vect X → TopVectorBundle.IsoClasses.{0, 0, 0} ℂ X :=
    Quotient.lift (fun a : Σ N, Proj X N => (ofProj a.2).cls) fun a b h =>
      cls_eq_cls_iff.2 ((toVect_eq_iff_of_splits (splits_ofProj a.2) (splits_ofProj b.2)).1
        (Proj.toVect_eq_toVect_iff.2 h))
  .mk' (Equiv.ofBijective f (by
    constructor
    · intro a b h
      induction a using Vect.ind with | h N P => ?_
      induction b using Vect.ind with | h M Q => ?_
      exact (toVect_eq_iff_of_splits (splits_ofProj P) (splits_ofProj Q)).2 (cls_eq_cls_iff.1 h)
    · intro c
      obtain ⟨D, rfl⟩ := cls_surjective c
      obtain ⟨n, P, hP⟩ := D.exists_splits
      exact ⟨P.toVect, cls_eq_cls_iff.2 ((toVect_eq_iff_of_splits (splits_ofProj P) hP).1 rfl)⟩))
    fun a b => by
      induction a using Vect.ind with | h N P => ?_
      induction b using Vect.ind with | h M Q => ?_
      exact cls_eq_cls_iff.2 ((toVect_eq_iff_of_splits (splits_ofProj (P.blockSum Q))
        ((splits_ofProj P).whitneySum (splits_ofProj Q))).1 rfl)

/-- The class of a family of projections corresponds to the class of every bundle which is a
retract of a trivial bundle by this family. -/
theorem vectBundleEquiv_toVect {D : TopVectorBundle.{0, 0, 0} ℂ X} {N : ℕ} {P : Proj X N}
    (h : D.Splits P.toFun) : vectBundleEquiv X P.toVect = D.cls :=
  cls_eq_cls_iff.2 ((toVect_eq_iff_of_splits (splits_ofProj P) h).1 rfl)

variable (X) in
/-- **The two descriptions of `K(X)`** for a compact Hausdorff space `X`: the Grothendieck group of
the families of projections is the Grothendieck group of the isomorphism classes of complex vector
bundles (Atiyah, *K-theory*, Sections 1.4 and 2.1). -/
def kBundleEquiv : K X ≃+ TopVectorBundle.KGroup.{0, 0, 0} ℂ X :=
  mapGroupEquiv (vectBundleEquiv X)

theorem kBundleEquiv_toK {D : TopVectorBundle.{0, 0, 0} ℂ X} {N : ℕ} {P : Proj X N}
    (h : D.Splits P.toFun) : kBundleEquiv X P.toK = GrothendieckAddGroup.of D.cls := by
  rw [Proj.toK, Vect.toK_apply, ← vectBundleEquiv_toVect h]
  exact mapGroupEquiv_of _ _

end KTheory

end TopComb
