module

public import TopComb.Algebra.CategoryModuleK.StableLinearGroup
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Matrices of morphisms between finite sums of copies of an object

Let `X` be an object of a preadditive category. A frame of `F` with the finite index set `ι`
consists of morphisms `X → F` and `F → X` for `a ∈ ι` which exhibit `F` as the direct sum of copies
of `X`. With respect to frames, the morphisms `F → G` correspond to matrices over the ring `End X`,
and the composition corresponds to the product of matrices. In particular, an automorphism of `F`
has a class in `K₁(End X)`, which does not depend on the frame.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix

universe v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A frame of `F`: morphisms which exhibit `F` as the direct sum of copies of `X`, indexed by the
finite set `ι`. -/
structure ObjectFrame (X F : C) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The inclusions of the summands. -/
  incl : ι → (X ⟶ F)
  /-- The projections onto the summands. -/
  proj : ι → (F ⟶ X)
  incl_proj : ∀ a b, incl a ≫ proj b = if a = b then 𝟙 X else 0
  sum_proj_incl : ∑ a, proj a ≫ incl a = 𝟙 F

-- Only the ring structure of `End X` is used, so that all matrix groups have the same type.
attribute [-instance] Preadditive.instSemiringEnd

namespace ObjectFrame

variable {X F G H : C} {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] (φ : ObjectFrame X F ι) (ψ : ObjectFrame X G κ)
  (χ : ObjectFrame X H μ)

/-- The matrix of a morphism with respect to two frames. -/
def matrixOf (f : F ⟶ G) : Matrix κ ι (End X) := fun b a => .of (φ.incl a ≫ f ≫ ψ.proj b)

/-- The morphism with a given matrix. -/
def homOf (M : Matrix κ ι (End X)) : F ⟶ G :=
  ∑ a, ∑ b, φ.proj a ≫ (M b a).asHom ≫ ψ.incl b

theorem homOf_matrixOf (f : F ⟶ G) : homOf φ ψ (matrixOf φ ψ f) = f := by
  have h (a : ι) : ∑ b, φ.proj a ≫ (φ.incl a ≫ f ≫ ψ.proj b) ≫ ψ.incl b =
      (φ.proj a ≫ φ.incl a) ≫ f := by
    calc _ = ((φ.proj a ≫ φ.incl a) ≫ f) ≫ ∑ b, ψ.proj b ≫ ψ.incl b := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = _ := by rw [ψ.sum_proj_incl, Category.comp_id]
  exact (Finset.sum_congr rfl fun a _ => h a).trans (by
    rw [← Preadditive.sum_comp, φ.sum_proj_incl, Category.id_comp])

theorem matrixOf_homOf (M : Matrix κ ι (End X)) : matrixOf φ ψ (homOf φ ψ M) = M := by
  ext b a
  change φ.incl a ≫ (∑ a', ∑ b', φ.proj a' ≫ (M b' a').asHom ≫ ψ.incl b') ≫ ψ.proj b =
    (M b a).asHom
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single b]
    · rw [Category.assoc, Category.assoc, ψ.incl_proj, ite_eq_left rfl, Category.comp_id,
        ← Category.assoc, φ.incl_proj, ite_eq_left rfl, Category.id_comp]
    · intro b' _ hb
      rw [Category.assoc, Category.assoc, ψ.incl_proj, ite_eq_right hb,
        Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro a' _ ha
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Category.assoc, ← Category.assoc, φ.incl_proj, ite_eq_right (Ne.symm ha), Limits.zero_comp]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem matrixOf_injective : Function.Injective (matrixOf φ ψ) :=
  Function.LeftInverse.injective (homOf_matrixOf φ ψ)

/-- The composition corresponds to the product of matrices. -/
theorem matrixOf_comp (f : F ⟶ G) (g : G ⟶ H) :
    matrixOf φ χ (f ≫ g) = matrixOf ψ χ g * matrixOf φ ψ f := by
  ext c a
  rw [Matrix.mul_apply, End.sum_asHom]
  change φ.incl a ≫ (f ≫ g) ≫ χ.proj c =
    ∑ b, (φ.incl a ≫ f ≫ ψ.proj b) ≫ ψ.incl b ≫ g ≫ χ.proj c
  calc _ = (φ.incl a ≫ f) ≫ (∑ b, ψ.proj b ≫ ψ.incl b) ≫ g ≫ χ.proj c := by
        rw [ψ.sum_proj_incl, Category.id_comp]
        simp only [Category.assoc]
    _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]

theorem matrixOf_id : matrixOf φ φ (𝟙 F) = 1 := by
  ext b a
  change φ.incl a ≫ 𝟙 F ≫ φ.proj b = _
  rw [Category.id_comp, φ.incl_proj, Matrix.one_apply]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rfl

theorem homOf_mul (M : Matrix μ κ (End X)) (N : Matrix κ ι (End X)) :
    homOf φ χ (M * N) = homOf φ ψ N ≫ homOf ψ χ M :=
  matrixOf_injective φ χ (by
    rw [matrixOf_comp φ ψ χ, matrixOf_homOf, matrixOf_homOf, matrixOf_homOf])

theorem homOf_one : homOf φ φ 1 = 𝟙 F :=
  matrixOf_injective φ φ (by rw [matrixOf_homOf, matrixOf_id])

theorem homOf_add (M N : Matrix κ ι (End X)) :
    homOf φ ψ (M + N) = homOf φ ψ M + homOf φ ψ N := by
  refine matrixOf_injective φ ψ ?_
  rw [matrixOf_homOf]
  conv_lhs => rw [← matrixOf_homOf φ ψ M, ← matrixOf_homOf φ ψ N]
  ext b a
  change φ.incl a ≫ homOf φ ψ M ≫ ψ.proj b + φ.incl a ≫ homOf φ ψ N ≫ ψ.proj b =
    φ.incl a ≫ (homOf φ ψ M + homOf φ ψ N) ≫ ψ.proj b
  rw [Preadditive.add_comp, Preadditive.comp_add]

theorem homOf_zero : homOf φ ψ 0 = 0 := by
  have h := homOf_add φ ψ 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- Objects with frames over the same index set are isomorphic. -/
def frameIso (φ' : ObjectFrame X G ι) : F ≅ G where
  hom := homOf φ φ' 1
  inv := homOf φ' φ 1
  hom_inv_id := by rw [← homOf_mul φ φ' φ, Matrix.one_mul, homOf_one]
  inv_hom_id := by rw [← homOf_mul φ' φ φ', Matrix.one_mul, homOf_one]

/-- The matrix of an automorphism. -/
def matrixUnit (f : F ≅ F) : GL ι (End X) where
  val := matrixOf φ φ f.hom
  inv := matrixOf φ φ f.inv
  val_inv := by rw [← matrixOf_comp φ φ φ, f.inv_hom_id, matrixOf_id]
  inv_val := by rw [← matrixOf_comp φ φ φ, f.hom_inv_id, matrixOf_id]

/-- The automorphism with a given invertible matrix. -/
def isoOf (A : GL ι (End X)) : F ≅ F where
  hom := homOf φ φ A.val
  inv := homOf φ φ A⁻¹.val
  hom_inv_id := by rw [← homOf_mul φ φ φ, Units.inv_mul, homOf_one]
  inv_hom_id := by rw [← homOf_mul φ φ φ, Units.mul_inv, homOf_one]

theorem matrixUnit_isoOf (A : GL ι (End X)) : matrixUnit φ (isoOf φ A) = A :=
  Units.ext (matrixOf_homOf φ φ A.val)

theorem frameIso_comm (φ' : ObjectFrame X G ι) (f : F ≅ F) :
    f.hom ≫ (frameIso φ φ').hom = (frameIso φ φ').hom ≫ (isoOf φ' (matrixUnit φ f)).hom := by
  change f.hom ≫ homOf φ φ' 1 = homOf φ φ' 1 ≫ homOf φ' φ' (matrixOf φ φ f.hom)
  rw [← homOf_mul φ φ' φ', Matrix.mul_one]
  conv_lhs => rw [← homOf_matrixOf φ φ f.hom, ← homOf_mul φ φ φ', Matrix.one_mul]

theorem matrixUnit_trans (f g : F ≅ F) :
    matrixUnit φ (f ≪≫ g) = matrixUnit φ g * matrixUnit φ f :=
  Units.ext (matrixOf_comp φ φ φ f.hom g.hom)

/-- **The class in `K₁(End X)` of the matrix of an automorphism does not depend on the frame.** More
generally, conjugate automorphisms have the same class. -/
theorem cls_matrixUnit_eq (e : F ≅ G) (f : F ≅ F) (g : G ≅ G) (h : f.hom ≫ e.hom = e.hom ≫ g.hom) :
    KOneOfRing.cls (matrixUnit φ f) = KOneOfRing.cls (matrixUnit ψ g) := by
  have h1 : matrixOf ψ φ e.inv * matrixOf φ ψ e.hom = 1 := by
    rw [← matrixOf_comp φ ψ φ, e.hom_inv_id, matrixOf_id]
  have h2 : matrixOf φ ψ e.hom * matrixOf ψ φ e.inv = 1 := by
    rw [← matrixOf_comp ψ φ ψ, e.inv_hom_id, matrixOf_id]
  rw [← KOneOfRing.cls_extendMatrix _ _ h1 (matrixUnit φ f)]
  refine congrArg KOneOfRing.cls (Units.ext ((extendMatrix_of_mul_eq_one _ _ h1 h2 _).trans ?_))
  change matrixOf φ ψ e.hom * matrixOf φ φ f.hom * matrixOf ψ φ e.inv = matrixOf ψ ψ g.hom
  rw [← matrixOf_comp φ φ ψ, ← matrixOf_comp ψ φ ψ, h, e.inv_hom_id_assoc]

/-- The frame of an extension which is given by frames of the subobject and the quotient. -/
def ofSplitting {S : ShortComplex C} (s : S.Splitting) (φ : ObjectFrame X S.X₁ ι)
    (ψ : ObjectFrame X S.X₃ κ) : ObjectFrame X S.X₂ (ι ⊕ κ) where
  incl := Sum.elim (fun a => φ.incl a ≫ S.f) fun b => ψ.incl b ≫ s.s
  proj := Sum.elim (fun a => s.r ≫ φ.proj a) fun b => S.g ≫ ψ.proj b
  incl_proj := by
    rintro (a | a) (b | b)
    · change (φ.incl a ≫ S.f) ≫ s.r ≫ φ.proj b = _
      rw [Category.assoc, s.f_r_assoc, φ.incl_proj]
      simp only [Sum.inl.injEq]
    · change (φ.incl a ≫ S.f) ≫ S.g ≫ ψ.proj b = _
      rw [Category.assoc, S.zero_assoc, Limits.zero_comp, Limits.comp_zero,
        ite_eq_right Sum.inl_ne_inr]
    · change (ψ.incl a ≫ s.s) ≫ s.r ≫ φ.proj b = _
      rw [Category.assoc, s.s_r_assoc, Limits.zero_comp, Limits.comp_zero,
        ite_eq_right Sum.inr_ne_inl]
    · change (ψ.incl a ≫ s.s) ≫ S.g ≫ ψ.proj b = _
      rw [Category.assoc, s.s_g_assoc, ψ.incl_proj]
      simp only [Sum.inr.injEq]
  sum_proj_incl := by
    rw [Fintype.sum_sum_type]
    change ∑ a, (s.r ≫ φ.proj a) ≫ φ.incl a ≫ S.f + ∑ b, (S.g ≫ ψ.proj b) ≫ ψ.incl b ≫ s.s = _
    have h1 : ∑ a, (s.r ≫ φ.proj a) ≫ φ.incl a ≫ S.f = s.r ≫ S.f := by
      calc _ = s.r ≫ (∑ a, φ.proj a ≫ φ.incl a) ≫ S.f := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            simp only [Category.assoc]
        _ = _ := by rw [φ.sum_proj_incl, Category.id_comp]
    have h2 : ∑ b, (S.g ≫ ψ.proj b) ≫ ψ.incl b ≫ s.s = S.g ≫ s.s := by
      calc _ = S.g ≫ (∑ b, ψ.proj b ≫ ψ.incl b) ≫ s.s := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            simp only [Category.assoc]
        _ = _ := by rw [ψ.sum_proj_incl, Category.id_comp]
    rw [h1, h2, s.id]

/-- **The class in `K₁(End X)` is additive for split exact sequences of automorphisms.** -/
theorem cls_matrixUnit_splitting {S : ShortComplex C} (s : S.Splitting) (φ : ObjectFrame X S.X₁ ι)
    (χ : ObjectFrame X S.X₂ μ) (ψ : ObjectFrame X S.X₃ κ) (f : S.X₁ ≅ S.X₁) (g : S.X₂ ≅ S.X₂)
    (h : S.X₃ ≅ S.X₃) (hf : f.hom ≫ S.f = S.f ≫ g.hom) (hg : g.hom ≫ S.g = S.g ≫ h.hom) :
    KOneOfRing.cls (matrixUnit χ g) =
      KOneOfRing.cls (matrixUnit φ f) + KOneOfRing.cls (matrixUnit ψ h) := by
  let ω := ofSplitting s φ ψ
  rw [cls_matrixUnit_eq χ ω (Iso.refl _) g g ((Category.comp_id _).trans (Category.id_comp _).symm)]
  refine KOneOfRing.cls_fromBlocks _ (fun a b => matrixOf ω ω g.hom (Sum.inl a) (Sum.inr b)) _ _ ?_
  ext (a | a) (b | b)
  · change (φ.incl b ≫ S.f) ≫ g.hom ≫ s.r ≫ φ.proj a = φ.incl b ≫ f.hom ≫ φ.proj a
    rw [Category.assoc, ← reassoc_of% hf, s.f_r_assoc]
  · rfl
  · change (φ.incl b ≫ S.f) ≫ g.hom ≫ S.g ≫ ψ.proj a = 0
    rw [Category.assoc, ← reassoc_of% hf, S.zero_assoc, Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero]
  · change (ψ.incl b ≫ s.s) ≫ g.hom ≫ S.g ≫ ψ.proj a = ψ.incl b ≫ h.hom ≫ ψ.proj a
    rw [Category.assoc, reassoc_of% hg, s.s_g_assoc]

/-- The inclusion of the summands with the indices `e a`, and the projection onto the other
summands, for an injective map `e` of the index sets. -/
def inclusionSequence (e : ι → κ) (φ : ObjectFrame X F ι) (ψ : ObjectFrame X G κ)
    [Fintype {b // b ∉ Set.range e}] (χ : ObjectFrame X H {b // b ∉ Set.range e}) :
    ShortComplex C where
  X₁ := F
  X₂ := G
  X₃ := H
  f := homOf φ ψ (inclusionMatrix e)
  g := homOf ψ χ (projectionMatrix Subtype.val)
  zero := by
    rw [← homOf_mul φ ψ χ, projectionMatrix_mul_eq_zero fun i j h => i.2 ⟨j, h.symm⟩, homOf_zero]

/-- The sequence `inclusionSequence` is split exact. -/
def inclusionSplitting (e : ι → κ) (he : Function.Injective e) (φ : ObjectFrame X F ι)
    (ψ : ObjectFrame X G κ) [Fintype {b // b ∉ Set.range e}]
    (χ : ObjectFrame X H {b // b ∉ Set.range e}) : (inclusionSequence e φ ψ χ).Splitting where
  r := homOf ψ φ (projectionMatrix e)
  s := homOf χ ψ (inclusionMatrix Subtype.val)
  f_r := by
    change homOf φ ψ (inclusionMatrix e) ≫ homOf ψ φ (projectionMatrix e) = 𝟙 F
    rw [← homOf_mul φ ψ φ, projectionMatrix_mul_self he, homOf_one]
  s_g := by
    change homOf χ ψ (inclusionMatrix Subtype.val) ≫ homOf ψ χ (projectionMatrix Subtype.val) = 𝟙 H
    rw [← homOf_mul χ ψ χ, projectionMatrix_mul_self Subtype.val_injective, homOf_one]
  id := by
    change homOf ψ φ (projectionMatrix e) ≫ homOf φ ψ (inclusionMatrix e) +
      homOf ψ χ (projectionMatrix Subtype.val) ≫ homOf χ ψ (inclusionMatrix Subtype.val) = 𝟙 G
    rw [← homOf_mul ψ φ ψ, ← homOf_mul ψ χ ψ, ← homOf_add, inclusionMatrix_mul_add he, homOf_one]

end ObjectFrame

end TopComb
