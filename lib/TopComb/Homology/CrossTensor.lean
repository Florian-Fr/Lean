module

public import TopComb.Homology.CrossHomology

/-!
# The Leibniz rule for tensor products of chains

We project to a specified total degree. At an endpoint of a nonnegative
complex this convention makes the missing boundary term zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe v u

namespace TopComb.RelativeProduct

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {U V : C} {K L : ChainComplex C ℕ} [HasTensor K L]

/-- A homogeneous tensor in degree `n`, or zero when the degrees do not add up. -/
def tensorChain (K L : ChainComplex C ℕ) [HasTensor K L] {p q : ℕ}
    (a : U ⟶ K.X p) (b : V ⟶ L.X q) (n : ℕ) : U ⊗ V ⟶ (HomologicalComplex.tensorObj K L).X n :=
  if h : p + q = n then (a ⊗ₘ b) ≫ ιTensorObj K L p q n h else 0

/-- Functoriality of homogeneous tensors for two chain maps. -/
theorem tensorChain_map {K' L' : ChainComplex C ℕ} [HasTensor K' L']
    (f : K ⟶ K') (g : L ⟶ L') {p q : ℕ} (a : U ⟶ K.X p) (b : V ⟶ L.X q) (n : ℕ) :
    tensorChain K L a b n ≫ (HomologicalComplex.tensorHom f g).f n =
      tensorChain K' L' (a ≫ f.f p) (b ≫ g.f q) n := by
  by_cases hn : p + q = n
  · simp only [tensorChain, dite_eq_left hn, Category.assoc]
    simp
    rw [tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft_assoc]
  · simp only [tensorChain, dite_eq_right hn, zero_comp]

/-- The horizontal differential on a tensor of two generalized elements. -/
theorem tensorChain_d₁ {p q i n : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hn : p + q = n + 1) (a : U ⟶ K.X p) (b : V ⟶ L.X q) :
    (a ⊗ₘ b) ≫ mapBifunctor.d₁ K L (curriedTensor C) (ComplexShape.down ℕ) p q n =
      tensorChain K L (a ≫ K.d p i) b n := by
  cases p with
  | zero =>
    rw [ChainComplex.next_nat_zero] at hi
    rw [mapBifunctor.d₁_eq_zero K L (curriedTensor C) (ComplexShape.down ℕ) 0 q n (by simp), comp_zero,
      tensorChain, dite_eq_right (by omega)]
  | succ p =>
    rw [ChainComplex.next_nat_succ] at hi
    subst i
    have h : p + q = n := by omega
    rw [mapBifunctor.d₁_eq K L (curriedTensor C) (ComplexShape.down ℕ) (i₁ := p + 1)
      (i₁' := p) rfl q n h, tensorChain, dite_eq_left h]
    simp
    rw [tensorHom_comp_whiskerRight_assoc]

/-- The vertical differential carries the Koszul sign of the first degree. -/
theorem tensorChain_d₂ {p q j n : ℕ} (hj : (ComplexShape.down ℕ).next q = j)
    (hn : p + q = n + 1) (a : U ⟶ K.X p) (b : V ⟶ L.X q) :
    (a ⊗ₘ b) ≫ mapBifunctor.d₂ K L (curriedTensor C) (ComplexShape.down ℕ) p q n =
      (-1 : ℤ)^p • tensorChain K L a (b ≫ L.d q j) n := by
  cases q with
  | zero =>
    rw [ChainComplex.next_nat_zero] at hj
    rw [mapBifunctor.d₂_eq_zero K L (curriedTensor C) (ComplexShape.down ℕ) p 0 n (by simp), comp_zero,
      tensorChain, dite_eq_right (by omega), smul_zero]
  | succ q =>
    rw [ChainComplex.next_nat_succ] at hj
    subst j
    have h : p + q = n := by omega
    rw [mapBifunctor.d₂_eq K L (curriedTensor C) (ComplexShape.down ℕ) p (i₂ := q + 1)
      (i₂' := q) rfl n h, tensorChain, dite_eq_left h]
    simp [Units.smul_def]
    rw [tensorHom_comp_whiskerLeft_assoc]

/-- The differential of a homogeneous tensor in all bidegrees of positive total degree. -/
theorem tensorChain_d {p q i j n : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
    (hj : (ComplexShape.down ℕ).next q = j) (hn : p + q = n + 1)
    (a : U ⟶ K.X p) (b : V ⟶ L.X q) :
    tensorChain K L a b (n + 1) ≫ (HomologicalComplex.tensorObj K L).d (n + 1) n =
      tensorChain K L (a ≫ K.d p i) b n + (-1 : ℤ)^p • tensorChain K L a (b ≫ L.d q j) n := by
  rw [tensorChain, dite_eq_left hn, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, Preadditive.comp_add, tensorChain_d₁ hi hn,
    tensorChain_d₂ hj hn]

end TopComb.RelativeProduct
