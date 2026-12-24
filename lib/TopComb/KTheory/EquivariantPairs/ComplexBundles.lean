module

public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import TopComb.KTheory.BottTensor
public import TopComb.KTheory.EquivariantPairs.TrivialActions

/-!
# Comparison with the K-theory of idempotent matrices

The group `ComplexK Y`, the group `K_G(Y)` for the trivial group `G`, is defined by bundles which
are direct summands of product bundles. For a compact space `Y` it is isomorphic to the K-theory
ring `TopComb.KTheory.K Y` of families of projection matrices
(`TopComb.BurnsideRing.complexKEquiv`), naturally in `Y`
(`TopComb.BurnsideRing.complexKEquiv_natural`). The isomorphism maps the class of a bundle to the
class of the corresponding idempotent endomorphism of the product bundle.

With the product theorem `K(Y) ⊗ K(S²) ≅ K(Y × S²)` this gives the periodicity of `K_G` for trivial
actions, `R(G) ⊗ K(Y) ⊗ K(S²) ≅ K_G(Y × S²)` (`TopComb.BurnsideRing.trivialActionBott`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Matrix
open scoped MonoidalCategory TensorProduct Kronecker

namespace TopComb.BurnsideRing

universe u v

open KTheory

/-! ### Families of endomorphisms and matrices -/

section Matrices

variable {U V W : FGModuleCat.{0} ℂ} {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype μ]

/-- The matrix of a morphism of vector spaces. -/
def homMatrix (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V) :
    (U ⟶ V) →ₗ[ℂ] Matrix κ ι ℂ where
  toFun f := LinearMap.toMatrix b b' f.hom.hom
  map_add' f g := map_add (LinearMap.toMatrix b b') f.hom.hom g.hom.hom
  map_smul' c f := map_smul (LinearMap.toMatrix b b') c f.hom.hom

theorem homMatrix_comp [DecidableEq κ] (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V)
    (b'' : Module.Basis μ ℂ W) (f : U ⟶ V) (g : V ⟶ W) :
    homMatrix b b'' (f ≫ g) = homMatrix b' b'' g * homMatrix b b' f :=
  LinearMap.toMatrix_comp b b' b'' g.hom.hom f.hom.hom

theorem homMatrix_id (b : Module.Basis ι ℂ U) : homMatrix b b (𝟙 U) = 1 := LinearMap.toMatrix_id b

theorem continuous_homMatrix {Y : Type v} [TopologicalSpace Y] {f : Y → (U ⟶ V)}
    (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V) (hf : MatrixContinuous f) :
    Continuous fun y ↦ homMatrix b b' (f y) :=
  continuous_matrix fun i j ↦ hf ((Matrix.entryLinearMap ℂ ℂ i j).comp (homMatrix b b'))

/-- The morphism with a given matrix. -/
def ofMatrix (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V) (M : Matrix κ ι ℂ) : U ⟶ V :=
  FGModuleCat.ofHom (Matrix.toLin b b' M)

theorem homMatrix_ofMatrix (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V)
    (M : Matrix κ ι ℂ) : homMatrix b b' (ofMatrix b b' M) = M := LinearMap.toMatrix_toLin b b' M

theorem homMatrix_injective (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V) :
    Function.Injective (homMatrix b b') := fun f g h ↦ by
  have h1 : f.hom.hom = g.hom.hom := (LinearMap.toMatrix b b').injective h
  exact FGModuleCat.hom_ext h1

theorem matrixContinuous_ofMatrix {Y : Type v} [TopologicalSpace Y] {M : Y → Matrix κ ι ℂ}
    (b : Module.Basis ι ℂ U) (b' : Module.Basis κ ℂ V) (hM : Continuous M) :
    MatrixContinuous fun y ↦ ofMatrix b b' (M y) := fun l ↦ by
  let T : Matrix κ ι ℂ →ₗ[ℂ] (U ⟶ V) :=
    { toFun := fun N ↦ ofMatrix b b' N
      map_add' := fun M N ↦ homMatrix_injective b b' (by
        rw [map_add, homMatrix_ofMatrix, homMatrix_ofMatrix, homMatrix_ofMatrix])
      map_smul' := fun c M ↦ homMatrix_injective b b' (by
        rw [map_smul, homMatrix_ofMatrix, homMatrix_ofMatrix, RingHom.id_apply]) }
  exact (LinearMap.continuous_of_finiteDimensional (l.comp T)).comp hM

end Matrices

/-! ### The idempotent of a bundle -/

section Idempotent

variable {Y : Type v} [TopologicalSpace Y]

/-- The category of the bundles which define `ComplexK Y`. -/
abbrev PlainBundle (Y : Type v) [TopologicalSpace Y] :=
  ContinuousBundle Unit (TrivialGSpace Unit Y)

variable {E F D : PlainBundle Y}

theorem ambientFun_comp (u : E ⟶ F) (w : F ⟶ D) (y : TrivialGSpace Unit Y) :
    ambientFun (u ≫ w) y = ambientFun u y ≫ ambientFun w y := by
  have h : ambientHom (u ≫ w) = ambientHom u ≫ ambientHom w := by
    change E.proj ≫ (u.val ≫ w.val) ≫ D.incl =
      (E.proj ≫ u.val ≫ F.incl) ≫ F.proj ≫ w.val ≫ D.incl
    simp only [Category.assoc, ContinuousBundle.retract_assoc]
  exact congrArg (fun m ↦ fibreMap m y) h

theorem ambientFun_add (u w : E ⟶ F) (y : TrivialGSpace Unit Y) :
    ambientFun (u + w) y = ambientFun u y + ambientFun w y := by
  have h : ambientHom (u + w) = ambientHom u + ambientHom w := by
    change E.proj ≫ (u.val + w.val) ≫ F.incl = E.proj ≫ u.val ≫ F.incl + E.proj ≫ w.val ≫ F.incl
    rw [Preadditive.add_comp, Preadditive.comp_add]
  exact congrArg (fun m ↦ fibreMap m y) h

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix family of a morphism of bundles. -/
def homFamily (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V) (u : E ⟶ F) :
    C(Y, Matrix κ ι ℂ) :=
  ⟨fun y ↦ homMatrix b b' (ambientFun u y),
    continuous_homMatrix (Y := TrivialGSpace Unit Y) b b' (matrixContinuous_ambientFun u)⟩

theorem homFamily_mul {μ : Type} [Fintype μ] (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) (b'' : Module.Basis μ ℂ D.ambient.V) (u : E ⟶ F)
    (w : F ⟶ D) (y : Y) :
    homFamily b' b'' w y * homFamily b b' u y = homFamily b b'' (u ≫ w) y :=
  (homMatrix_comp b b' b'' _ _).symm.trans (congrArg _ (ambientFun_comp u w y).symm)

omit [DecidableEq κ] in
theorem homFamily_add (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    (u w : E ⟶ F) (y : Y) :
    homFamily b b' (u + w) y = homFamily b b' u y + homFamily b b' w y :=
  (congrArg (homMatrix b b') (ambientFun_add u w y)).trans (map_add (homMatrix b b') _ _)

omit [DecidableEq κ] in
theorem homFamily_zero (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    (y : Y) : homFamily b b' (0 : E ⟶ F) y = 0 :=
  (congrArg (homMatrix b b') ((ambientFun_eq_zero_iff (0 : E ⟶ F) y).mpr rfl)).trans
    (map_zero (homMatrix b b'))

omit [DecidableEq κ] in
/-- A morphism of bundles is determined by its matrix family. -/
theorem hom_ext_homFamily (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    {u w : E ⟶ F} (h : ∀ y, homFamily b b' u y = homFamily b b' w y) : u = w := by
  have h1 : ambientHom u = ambientHom w :=
    NatTrans.ext (funext fun y ↦ homMatrix_injective b b' (h y.back))
  exact Subtype.ext ((incl_ambientHom_proj u).symm.trans
    ((congrArg (fun m ↦ E.incl ≫ m ≫ F.proj) h1).trans (incl_ambientHom_proj w)))

/-- The family of idempotent matrices of a bundle. -/
def idemFamily (E : PlainBundle Y) (b : Module.Basis ι ℂ E.ambient.V) : IdemFamily Y ι :=
  ⟨homFamily b b (𝟙 E), fun y ↦
    (homFamily_mul b b b (𝟙 E) (𝟙 E) y).trans (by rw [Category.comp_id])⟩

theorem idemFamily_apply (b : Module.Basis ι ℂ E.ambient.V) (y : Y) :
    idemFamily E b y = homFamily b b (𝟙 E) y := rfl

/-- Isomorphic bundles have equivalent idempotents. -/
theorem equivalent_idemFamily (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) (u : E ≅ F) :
    (idemFamily E b).Equivalent (idemFamily F b') :=
  ⟨homFamily b b' u.hom, homFamily b' b u.inv, fun y ↦
    ⟨(homFamily_mul b' b b' u.inv u.hom y).trans
        (congrArg (fun m ↦ homFamily b' b' m y) u.inv_hom_id),
      (homFamily_mul b b' b u.hom u.inv y).trans
        (congrArg (fun m ↦ homFamily b b m y) u.hom_inv_id)⟩⟩

omit [TopologicalSpace Y] in
theorem comp_regroup {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ A₅ : C} (p : A₀ ⟶ A₁) (i : A₁ ⟶ A₂)
    (m : A₂ ⟶ A₃) (q : A₃ ⟶ A₄) (j : A₄ ⟶ A₅) :
    p ≫ (i ≫ m ≫ q) ≫ j = (p ≫ i) ≫ m ≫ q ≫ j := by simp only [Category.assoc]

/-- The morphism of bundles given by a continuous family of matrices. -/
def ofFamily (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    (a : C(Y, Matrix κ ι ℂ)) : E ⟶ F :=
  liftHom E F (homOfFun (fun y ↦ ofMatrix b b' (a y)) fun g y ↦ by
      have hE : actionHom E.ambient g = 𝟙 _ := actionHom_one E.ambient
      have hF : actionHom F.ambient g = 𝟙 _ := actionHom_one F.ambient
      rw [hE, hF, Category.comp_id, Category.id_comp]
      rfl)
    (matrixContinuous_ofMatrix (Y := TrivialGSpace Unit Y) b b' a.continuous)

theorem homFamily_ofFamily (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    (a : C(Y, Matrix κ ι ℂ)) (y : Y) :
    homFamily b b' (ofFamily b b' a) y = idemFamily F b' y * a y * idemFamily E b y := by
  have h : ambientFun (ofFamily b b' a) y =
      ambientFun (𝟙 E) y ≫ ofMatrix b b' (a y) ≫ ambientFun (𝟙 F) y := by
    have hE : ambientHom (𝟙 E) = E.proj ≫ E.incl := congrArg (E.proj ≫ ·) (Category.id_comp _)
    have hF : ambientHom (𝟙 F) = F.proj ≫ F.incl := congrArg (F.proj ≫ ·) (Category.id_comp _)
    change fibreMap _ y = fibreMap (ambientHom (𝟙 E)) y ≫ _ ≫ fibreMap (ambientHom (𝟙 F)) y
    rw [hE, hF]
    let y' := ActionCategory.objEquiv Unit (TrivialGSpace Unit Y) y
    change E.proj.app y' ≫ (E.incl.app y' ≫ ofMatrix b b' (a y) ≫ F.proj.app y') ≫ F.incl.app y' =
      (E.proj.app y' ≫ E.incl.app y') ≫ ofMatrix b b' (a y) ≫ F.proj.app y' ≫ F.incl.app y'
    exact comp_regroup _ _ _ _ _
  refine (congrArg (homMatrix b b') h).trans ((homMatrix_comp b b b' _ _).trans ?_)
  refine congrArg (· * _) ((homMatrix_comp b b' b' _ _).trans ?_)
  exact congrArg (_ * ·) (homMatrix_ofMatrix b b' (a y))

/-- Bundles with equivalent idempotents are isomorphic. -/
theorem nonempty_iso_of_equivalent (b : Module.Basis ι ℂ E.ambient.V)
    (b' : Module.Basis κ ℂ F.ambient.V) (h : (idemFamily E b).Equivalent (idemFamily F b')) :
    Nonempty (E ≅ F) := by
  obtain ⟨a, c, hac⟩ := h.exists_normalized
  have ha (y : Y) : homFamily b b' (ofFamily b b' a) y = a y := by
    obtain ⟨-, -, h1, h2, -, -⟩ := hac y
    rw [homFamily_ofFamily, h1, h2]
  have hc (y : Y) : homFamily b' b (ofFamily b' b c) y = c y := by
    obtain ⟨-, -, -, -, h1, h2⟩ := hac y
    rw [homFamily_ofFamily, h1, h2]
  refine ⟨⟨ofFamily b b' a, ofFamily b' b c, hom_ext_homFamily b b fun y ↦ ?_,
    hom_ext_homFamily b' b' fun y ↦ ?_⟩⟩
  · rw [← homFamily_mul b b' b, ha, hc]
    exact (hac y).2.1
  · rw [← homFamily_mul b' b b', ha, hc]
    exact (hac y).1

/-- The idempotent of a direct sum is the block sum of the idempotents. -/
theorem equivalent_blockDiag {μ : Type} [Fintype μ]
    [DecidableEq μ] (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V)
    (b'' : Module.Basis μ ℂ (E ⊞ F).ambient.V) :
    (idemFamily (E ⊞ F) b'').Equivalent ((idemFamily E b).blockDiag (idemFamily F b')) := by
  refine ⟨⟨fun y ↦ fromRows (homFamily b'' b biprod.fst y) (homFamily b'' b' biprod.snd y),
      continuous_fromRows (homFamily b'' b _).continuous (homFamily b'' b' _).continuous⟩,
    ⟨fun y ↦ fromCols (homFamily b b'' biprod.inl y) (homFamily b' b'' biprod.inr y),
      continuous_fromCols (homFamily b b'' _).continuous (homFamily b' b'' _).continuous⟩,
    fun y ↦ ⟨?_, ?_⟩⟩
  · change fromRows _ _ * fromCols _ _ = fromBlocks (idemFamily E b y) 0 0 (idemFamily F b' y)
    rw [fromRows_mul_fromCols, homFamily_mul, homFamily_mul, homFamily_mul, homFamily_mul,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, homFamily_zero,
      homFamily_zero]
    rfl
  · change fromCols _ _ * fromRows _ _ = _
    rw [fromCols_mul_fromRows, homFamily_mul, homFamily_mul, ← homFamily_add, biprod.total]
    rfl

/-- Each family of idempotent matrices is equivalent to the idempotent of a bundle. -/
theorem exists_equivalent_idemFamily (e : IdemFamily Y ι) :
    ∃ E : PlainBundle Y, ∀ (μ : Type) [Fintype μ] [DecidableEq μ]
      (b : Module.Basis μ ℂ E.ambient.V), (idemFamily E b).Equivalent e := by
  let V : FDRep ℂ Unit := FDRep.of (1 : Representation ℂ Unit (ι → ℂ))
  let F : PlainBundle Y := (ContinuousBundle.trivial Unit _).obj V
  let c : Module.Basis ι ℂ F.ambient.V := Pi.basisFun ℂ ι
  have hF1 : ambientHom (𝟙 F) = 𝟙 ((fromPointBundle ℂ Unit (TrivialGSpace Unit Y)).obj V) := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  have hF (y : Y) : idemFamily F c y = 1 :=
    (congrArg (fun m ↦ homMatrix c c (fibreMap m y)) hF1).trans (homMatrix_id c)
  let t : F ⟶ F := ofFamily c c e.toFun
  have ht (y : Y) : homFamily c c t y = e y := by
    rw [homFamily_ofFamily, hF, Matrix.one_mul, Matrix.mul_one]
  have htt : t ≫ t = t := hom_ext_homFamily c c fun y ↦ by
    rw [← homFamily_mul c c c, ht, e.mul_self']
  obtain ⟨E, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split F t htt
  refine ⟨E, fun μ _ _ b ↦ ⟨homFamily b c i, homFamily c b p, fun y ↦ ⟨?_, ?_⟩⟩⟩
  · rw [homFamily_mul, h2, ht]
  · rw [homFamily_mul, h1]
    rfl

end Idempotent

/-! ### The isomorphism -/

section Comparison

variable {Y : Type} [TopologicalSpace Y] {E F : PlainBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The basis of the ambient space of a tensor product of bundles. -/
def tensorBasis (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V) :
    Module.Basis (ι × κ) ℂ (E ⊗ F : PlainBundle Y).ambient.V := b.tensorProduct b'

/-- The idempotent of a tensor product is the Kronecker product of the idempotents. -/
theorem idemFamily_tensor (b : Module.Basis ι ℂ E.ambient.V) (b' : Module.Basis κ ℂ F.ambient.V) :
    idemFamily (E ⊗ F) (tensorBasis b b') = (idemFamily E b).kron (idemFamily F b') := by
  refine IdemFamily.ext fun y ↦ ?_
  have h : ambientHom (𝟙 (E ⊗ F)) = (ambientHom (𝟙 E) ⊗ₘ ambientHom (𝟙 F) :) := by
    change (E.proj ⊗ₘ F.proj) ≫ 𝟙 _ ≫ (E.incl ⊗ₘ F.incl) =
      ((E.proj ≫ 𝟙 _ ≫ E.incl) ⊗ₘ (F.proj ≫ 𝟙 _ ≫ F.incl))
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
    exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  refine (congrArg (fun m ↦ homMatrix (tensorBasis b b') (tensorBasis b b') (fibreMap m y))
    h).trans ?_
  exact TensorProduct.toMatrix_map b b' b b' (ambientFun (𝟙 E) y).hom.hom
    (ambientFun (𝟙 F) y).hom.hom

/-- The standard basis of the ambient space of a bundle. -/
abbrev stdBasis (E : PlainBundle Y) :
    Module.Basis (Fin (Module.finrank ℂ E.ambient.V)) ℂ E.ambient.V := Module.finBasis ℂ E.ambient.V

/-- The class of a bundle in the ring `K Y` of families of projections. -/
def classK (E : PlainBundle Y) : K Y := (idemFamily E (stdBasis E)).toK

variable [CompactSpace Y]

theorem classK_eq (b : Module.Basis ι ℂ E.ambient.V) : classK E = (idemFamily E b).toK :=
  (equivalent_idemFamily _ b (Iso.refl E)).toK_eq

variable (Y) in
/-- The class in `K Y` as an additive invariant of bundles. -/
def classInvariant : SplitK0.AdditiveInvariant (PlainBundle Y) (K Y) where
  obj := classK
  map_iso _ _ u := (equivalent_idemFamily _ _ u).toK_eq
  map_biprod E F := (equivalent_blockDiag (stdBasis E) (stdBasis F) _).toK_eq.trans
    (IdemFamily.toK_blockDiag _ _)

variable (Y) in
/-- The comparison homomorphism from `ComplexK Y` to the ring `K Y` of families of projections. -/
def complexKHom : ComplexK Y →+* K Y :=
  SplitK0.liftRingHom.{1} (classInvariant Y)
    (by
      let c : Module.Basis Unit ℂ (𝟙_ (PlainBundle Y)).ambient.V := Module.Basis.singleton Unit ℂ
      have h : idemFamily (𝟙_ (PlainBundle Y)) c = IdemFamily.one Y Unit :=
        IdemFamily.ext fun y ↦ by
          refine Eq.trans (congrArg (homMatrix c c) ?_) (homMatrix_id c)
          exact (Category.id_comp _).trans (Category.id_comp _)
      refine (classK_eq c).trans ?_
      rw [h, IdemFamily.toK_one, Fintype.card_unit, Nat.cast_one])
    (fun E F ↦ by
      refine (classK_eq (tensorBasis (stdBasis E) (stdBasis F))).trans ?_
      rw [idemFamily_tensor, IdemFamily.toK_kron]
      rfl)

theorem complexKHom_of (E : PlainBundle Y) :
    complexKHom Y (SplitK0.of.{1} E : ComplexK Y) = classK E :=
  SplitK0.liftRingHom_of.{1} (classInvariant Y) _ _ E

omit [CompactSpace Y] in
theorem equivalent_of_mvnEquiv {e : IdemFamily Y ι} {f : IdemFamily Y κ}
    (h : MvNEquiv (fun y ↦ e y) (fun y ↦ f y)) : e.Equivalent f := by
  obtain ⟨-, -, v, hv, h1, h2⟩ := h
  exact ⟨⟨v, hv⟩, ⟨fun y ↦ (v y)ᴴ, hv.matrix_conjTranspose⟩, fun y ↦ ⟨h2 y, h1 y⟩⟩

omit [CompactSpace Y] in
theorem equivalent_blockDiag_congr {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    [DecidableEq ν] {e : IdemFamily Y ι} {e' : IdemFamily Y κ} {f : IdemFamily Y μ}
    {f' : IdemFamily Y ν} (h : e.Equivalent e') (h' : f.Equivalent f') :
    (e.blockDiag f).Equivalent (e'.blockDiag f') := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨a', b', hab'⟩ := h'
  refine ⟨⟨fun y ↦ fromBlocks (a y) 0 0 (a' y), Continuous.matrix_fromBlocks a.continuous
      continuous_const continuous_const a'.continuous⟩,
    ⟨fun y ↦ fromBlocks (b y) 0 0 (b' y), Continuous.matrix_fromBlocks b.continuous
      continuous_const continuous_const b'.continuous⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, (hab y).1, (hab' y).1]
    simp
  · change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, (hab y).2, (hab' y).2]
    simp

omit [CompactSpace Y] in
/-- A family of idempotents is equivalent to the associated family of projections. -/
theorem equivalent_toProj (e : IdemFamily Y ι) : e.Equivalent (.ofProj e.toProj) :=
  e.equivalent_kaplansky.trans (equivalent_of_mvnEquiv e.mvnEquiv_toProj)

omit [CompactSpace Y] in
theorem equivalent_blockSum_one (e : IdemFamily Y ι) (n : ℕ) :
    (e.blockDiag (.one Y (Fin n))).Equivalent
      (.ofProj (e.toProj.blockSum (Proj.one Y n))) := by
  refine (equivalent_blockDiag_congr (equivalent_toProj e) (.refl _)).trans ?_
  have h := Proj.mvnEquiv_fromBlocks e.toProj (Proj.one Y n)
  exact equivalent_of_mvnEquiv (e := (IdemFamily.ofProj e.toProj).blockDiag (.one Y (Fin n)))
    (f := .ofProj (e.toProj.blockSum (Proj.one Y n))) h

omit [CompactSpace Y] in
/-- Two families of idempotents with the same class are equivalent after adding a unit matrix. -/
theorem exists_equivalent_of_toK_eq {e : IdemFamily Y ι} {f : IdemFamily Y κ}
    (h : e.toK = f.toK) :
    ∃ n : ℕ, (e.blockDiag (.one Y (Fin n))).Equivalent (f.blockDiag (.one Y (Fin n))) := by
  have h' : e.toProj.toK = f.toProj.toK := h
  obtain ⟨n, hn⟩ := Proj.toK_eq_toK_iff.mp h'
  have h1 := equivalent_of_mvnEquiv (e := .ofProj (e.toProj.blockSum (Proj.one Y n)))
    (f := .ofProj (f.toProj.blockSum (Proj.one Y n))) hn
  exact ⟨n, (equivalent_blockSum_one e n).trans (h1.trans (equivalent_blockSum_one f n).symm)⟩

theorem complexKHom_injective : Function.Injective (complexKHom Y) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub.{1} x
  rw [map_sub, complexKHom_of, complexKHom_of, sub_eq_zero] at hx
  obtain ⟨n, hn⟩ := exists_equivalent_of_toK_eq hx
  obtain ⟨D, hD⟩ := exists_equivalent_idemFamily (IdemFamily.one Y (Fin n))
  have h1 (E : PlainBundle Y) : (idemFamily (E ⊞ D) (stdBasis _)).Equivalent
      ((idemFamily E (stdBasis E)).blockDiag (.one Y (Fin n))) :=
    (equivalent_blockDiag (stdBasis E) (stdBasis D) _).trans
      (equivalent_blockDiag_congr (.refl _) (hD _ (stdBasis D)))
  obtain ⟨u⟩ := nonempty_iso_of_equivalent _ _ (((h1 E).trans hn).trans (h1 F).symm)
  have h2 : (SplitK0.of.{1} (E ⊞ D) : ComplexK Y) = SplitK0.of.{1} (F ⊞ D) := SplitK0.of_congr u
  rw [SplitK0.of_biprod, SplitK0.of_biprod] at h2
  exact sub_eq_zero.mpr (add_right_cancel h2)

theorem complexKHom_surjective : Function.Surjective (complexKHom Y) := fun x ↦ by
  obtain ⟨N, P, n, rfl⟩ := K.exists_eq_toK_sub_natCast x
  obtain ⟨E, hE⟩ := exists_equivalent_idemFamily (IdemFamily.ofProj P)
  refine ⟨(SplitK0.of.{1} E : ComplexK Y) - n, ?_⟩
  rw [map_sub, map_natCast, complexKHom_of, classK, (hE _ (stdBasis E)).toK_eq,
    IdemFamily.toK_ofProj]

variable (Y) in
/-- **The comparison isomorphism**: for a compact space `Y` the ring `ComplexK Y` of the bundles
over `Y` is the K-theory ring of families of projection matrices. -/
def complexKEquiv : ComplexK Y ≃+* K Y :=
  RingEquiv.ofBijective (complexKHom Y) ⟨complexKHom_injective, complexKHom_surjective⟩

theorem complexKEquiv_of (b : Module.Basis ι ℂ E.ambient.V) :
    complexKEquiv Y (SplitK0.of.{1} E : ComplexK Y) = (idemFamily E b).toK :=
  (complexKHom_of E).trans (classK_eq b)

/-- The comparison isomorphism is natural. -/
theorem complexKEquiv_natural {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (f : C(Z, Y))
    (x : ComplexK Y) :
    complexKEquiv Z (complexKMap f f.continuous x) = pull f (complexKEquiv Y x) := by
  suffices h : (complexKHom Z).toAddMonoidHom.comp (complexKMap f f.continuous).toAddMonoidHom =
      (pull f).toAddMonoidHom.comp (complexKHom Y).toAddMonoidHom from DFunLike.congr_fun h x
  refine SplitK0.hom_ext.{1} fun E ↦ ?_
  let E' : PlainBundle Z := (resPull (trivialMap (MonoidHom.id Unit) f)
    (continuous_trivialMap _ f.continuous)).obj E
  have h1 : complexKMap f f.continuous (SplitK0.of.{1} E) = SplitK0.of.{1} E' := resK_of _ _ E
  have h2 : complexKHom Z (SplitK0.of.{1} E') = (idemFamily E' (stdBasis E)).toK :=
    complexKEquiv_of (E := E') (stdBasis E)
  refine (congrArg (complexKHom Z) h1).trans (h2.trans ?_)
  refine Eq.trans ?_ (congrArg (pull f) (complexKHom_of E)).symm
  exact IdemFamily.toK_comp (idemFamily E (stdBasis E)) f

end Comparison

end TopComb.BurnsideRing
