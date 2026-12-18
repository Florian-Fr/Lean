module

public import TopComb.Cohomology.SimplicialRelativeCap
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

@[expose] public section

/-!
# The cap boundary for a split chain and cochain support

If a chain is split into three parts and the cochain vanishes on the
support of the second part, a boundary supported there contributes zero
to its cap product. When the coboundary also vanishes on the first part,
the boundary of the capped first and third parts is the cap of the
third part with that coboundary, with the cap boundary sign.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
  {k : Type*} [Ring k] [Linear k C] [MonoidalLinear k C]

/-- The cap product of a simplicial chain with a cochain. -/
abbrev simplicialCapChain (X : SSet.{w}) (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N)
    (p q n : ℕ) (h : p + q = n) :=
  TauCeti.ChainComplex.capChain k (simplicialAlexanderWhitneyDiagonal X u)
    (X.chainComplexPairing μ) p q n h

/-- The cap product of chains and cochains obeys the projection formula. -/
@[reassoc]
theorem simplicialCapChain_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) (φ : (Y.chainComplex R).X p ⟶ M) :
    simplicialCapChain (k := k) X u μ p q n h ((SSet.chainComplexMap f R).f p ≫ φ) ≫
        (SSet.chainComplexMap f N).f q =
      (SSet.chainComplexMap f T).f n ≫ simplicialCapChain (k := k) Y u μ p q n h φ :=
  TauCeti.ChainComplex.capChain_naturality _ _ _ _ _ _ _ _
    (simplicialAlexanderWhitneyDiagonal_naturality f u)
    (SSet.chainComplexPairing_naturality f μ).symm p q n h φ

/-- A cochain that restricts to zero caps to zero on chains from that simplicial set. -/
@[reassoc]
theorem simplicialCapChain_vanishes_on {X Y : SSet.{w}} (f : X ⟶ Y) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) (φ : (Y.chainComplex R).X p ⟶ M)
    (hφ : (SSet.chainComplexMap f R).f p ≫ φ = 0) :
    (SSet.chainComplexMap f T).f n ≫ simplicialCapChain (k := k) Y u μ p q n h φ = 0 := by
  rw [← simplicialCapChain_naturality f u μ p q n h φ, hφ, map_zero, zero_comp]

/-- A chain whose boundary comes from a simplicial set on which the cochain
vanishes has cap boundary given by the cochain's coboundary alone. -/
theorem simplicialCapChain_boundary_of_vanishing {X Y : SSet.{w}} (f : X ⟶ Y)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) {Z : C} (p q n : ℕ) (h : p + q = n)
    (φ : (Y.chainComplex R).X p ⟶ M) (hφ : (SSet.chainComplexMap f R).f p ≫ φ = 0)
    (z : Z ⟶ (Y.chainComplex T).X (n + 1)) (dz : Z ⟶ (X.chainComplex T).X n)
    (hdz : z ≫ (Y.chainComplex T).d (n + 1) n = dz ≫ (SSet.chainComplexMap f T).f n) :
    z ≫ simplicialCapChain (k := k) Y u μ p (q + 1) (n + 1) (by omega) φ ≫
        (Y.chainComplex N).d (q + 1) q =
      -((-1 : ℤ) ^ p) • (z ≫ simplicialCapChain (k := k) Y u μ (p + 1) q (n + 1) (by omega)
        ((Y.chainComplex R).d (p + 1) p ≫ φ)) := by
  rw [TauCeti.ChainComplex.capChain_comp_d _ _ p q n h, Preadditive.comp_zsmul,
    Preadditive.comp_sub, ← Category.assoc, hdz, Category.assoc,
    simplicialCapChain_vanishes_on f u μ p q n h φ hφ, comp_zero, zero_sub, neg_smul, smul_neg]

/-- The cap boundary of the first and third parts of a split chain. The full
chain's boundary lies in the simplicial set of the second part, where `φ`
vanishes. The coboundary of `φ` vanishes on the first part. -/
theorem simplicialCapChain_boundary_split {X A B : SSet.{w}} (a : A ⟶ X) (b : B ⟶ X)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) {Z : C} (p q n : ℕ) (h : p + q = n)
    (φ : (X.chainComplex R).X p ⟶ M)
    (hφ : (SSet.chainComplexMap a R).f p ≫ φ = 0)
    (hdφ : (SSet.chainComplexMap b R).f (p + 1) ≫ (X.chainComplex R).d (p + 1) p ≫ φ = 0)
    (x : Z ⟶ (B.chainComplex T).X (n + 1)) (y : Z ⟶ (A.chainComplex T).X (n + 1))
    (w : Z ⟶ (X.chainComplex T).X (n + 1)) (dz : Z ⟶ (A.chainComplex T).X n)
    (hdz : (x ≫ (SSet.chainComplexMap b T).f (n + 1) +
        y ≫ (SSet.chainComplexMap a T).f (n + 1) + w) ≫ (X.chainComplex T).d (n + 1) n =
      dz ≫ (SSet.chainComplexMap a T).f n) :
    (x ≫ (SSet.chainComplexMap b T).f (n + 1) + w) ≫
        simplicialCapChain (k := k) X u μ p (q + 1) (n + 1) (by omega) φ ≫
          (X.chainComplex N).d (q + 1) q =
      -((-1 : ℤ) ^ p) • (w ≫ simplicialCapChain (k := k) X u μ (p + 1) q (n + 1) (by omega)
        ((X.chainComplex R).d (p + 1) p ≫ φ)) := by
  have hd : (x ≫ (SSet.chainComplexMap b T).f (n + 1) + w) ≫ (X.chainComplex T).d (n + 1) n =
      (dz - y ≫ (A.chainComplex T).d (n + 1) n) ≫ (SSet.chainComplexMap a T).f n := by
    calc
      _ = (x ≫ (SSet.chainComplexMap b T).f (n + 1) +
            y ≫ (SSet.chainComplexMap a T).f (n + 1) + w) ≫ (X.chainComplex T).d (n + 1) n -
          (y ≫ (SSet.chainComplexMap a T).f (n + 1)) ≫ (X.chainComplex T).d (n + 1) n := by
        simp only [Preadditive.add_comp]
        abel
      _ = _ := by rw [hdz, Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
        Preadditive.sub_comp]
  rw [simplicialCapChain_boundary_of_vanishing a u μ p q n h φ hφ _ _ hd, Preadditive.add_comp,
    Category.assoc, simplicialCapChain_vanishes_on b u μ (p + 1) q (n + 1) (by omega)
      ((X.chainComplex R).d (p + 1) p ≫ φ) hdφ, comp_zero, zero_add]

/-- The split cap boundary identity already holds in the simplicial set
containing the first and third parts when it embeds into the ambient set. -/
theorem simplicialCapChain_boundary_split_in_subobject {X A B U W : SSet.{w}}
    (a : A ⟶ X) (i : U ⟶ X) [Mono i] (b : B ⟶ U) (f : W ⟶ U)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) {Z : C} (p q n : ℕ) (h : p + q = n)
    (φ : (X.chainComplex R).X p ⟶ M)
    (hφ : (SSet.chainComplexMap a R).f p ≫ φ = 0)
    (hdφ : (SSet.chainComplexMap (b ≫ i) R).f (p + 1) ≫ (X.chainComplex R).d (p + 1) p ≫ φ = 0)
    (x : Z ⟶ (B.chainComplex T).X (n + 1)) (y : Z ⟶ (A.chainComplex T).X (n + 1))
    (w : Z ⟶ (W.chainComplex T).X (n + 1)) (dz : Z ⟶ (A.chainComplex T).X n)
    (hdz : (x ≫ (SSet.chainComplexMap (b ≫ i) T).f (n + 1) +
        y ≫ (SSet.chainComplexMap a T).f (n + 1) + w ≫ (SSet.chainComplexMap (f ≫ i) T).f (n + 1)) ≫
          (X.chainComplex T).d (n + 1) n = dz ≫ (SSet.chainComplexMap a T).f n) :
    (x ≫ (SSet.chainComplexMap b T).f (n + 1) + w ≫ (SSet.chainComplexMap f T).f (n + 1)) ≫
        simplicialCapChain (k := k) U u μ p (q + 1) (n + 1) (by omega)
          ((SSet.chainComplexMap i R).f p ≫ φ) ≫ (U.chainComplex N).d (q + 1) q =
      -((-1 : ℤ) ^ p) • (w ≫ simplicialCapChain (k := k) W u μ (p + 1) q (n + 1) (by omega)
        ((SSet.chainComplexMap (f ≫ i) R).f (p + 1) ≫ (X.chainComplex R).d (p + 1) p ≫ φ) ≫
          (SSet.chainComplexMap f N).f q) := by
  have : Mono ((SSet.chainComplexMap i N).f q) :=
    inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of i).hom N).f q))
  apply (cancel_mono ((SSet.chainComplexMap i N).f q)).1
  simp only [Category.assoc, Preadditive.zsmul_comp]
  rw [← HomologicalComplex.Hom.comm, simplicialCapChain_naturality_assoc i u μ p (q + 1) (n + 1)
    (by omega) φ, ← Category.assoc, Preadditive.add_comp, Category.assoc, Category.assoc,
    SSet.chainComplexMap_f_comp, SSet.chainComplexMap_f_comp]
  rw [← Category.assoc, ← Category.assoc, SSet.chainComplexMap_f_comp]
  simp only [Category.assoc]
  rw [simplicialCapChain_naturality (f ≫ i) u μ (p + 1) q (n + 1) (by omega)
      ((X.chainComplex R).d (p + 1) p ≫ φ)]
  simpa only [Category.assoc] using simplicialCapChain_boundary_split a (b ≫ i) u μ p q n h φ hφ hdφ x y
    (w ≫ (SSet.chainComplexMap (f ≫ i) T).f (n + 1)) dz hdz

end TopComb
