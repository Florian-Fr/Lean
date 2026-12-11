module

public import TopComb.Cohomology.Powers
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TopComb.Cohomology.Generated

public section

/-!
# The cup-1 product on mod-2 singular cochains

The first higher cup product on mod-two singular cochains. It is obtained by
evaluating the natural chain homotopy between the Alexander–Whitney diagonal
and its transpose. Its coboundary measures the failure of the cup product to
commute on cochains.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CupOneCochains.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory MonoidalCategory HomologicalComplex TauCeti Postnikov
open TauCeti.ChainComplex
attribute [local instance 1500] ModuleCat.instLinear

abbrev F := ZMod 2
abbrev M := co F
abbrev chains (X : Type) [TopologicalSpace X] := (TopCat.toSSet.obj (.of X)).chainComplex integers
abbrev cochains (X : Type) [TopologicalSpace X] := (TopCat.of X).singularCochainComplex integers ℤ M
abbrev Co (X : Type) [TopologicalSpace X] (n : ℕ) := (chains X).X n ⟶ M
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}
abbrev d {n : ℕ} (x : Co X n) : Co X (n+1) := (chains X).d (n+1) n ≫ x
abbrev restrict (f : C(X,Y)) {n : ℕ} (x : Co Y n) : Co X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integers).f n ≫ x

private abbrev u : integers ⟶ integers ⊗ integers := (λ_ integers).inv
private abbrev μ := multiplication F
private abbrev D (X : Type) [TopologicalSpace X] := (TopCat.of X).alexanderWhitneyDiagonal u
private abbrev homotopy (X : Type) [TopologicalSpace X] :=
  (TopCat.of X).alexanderWhitneyDiagonalKoszulBraidingHomotopy u

/-- The Alexander–Whitney product, evaluated in degree `n`. -/
def product (n : ℕ) (a : Co X p) (b : Co X q) : Co X n :=
  (D X).f n ≫ tensorCochain μ a b n

/-- The cup-one product, evaluated in degree `n`. Its supported degree is `p+q-1`. -/
def cupOne (n : ℕ) (a : Co X p) (b : Co X q) : Co X n :=
  (homotopy X).hom n (n+1) ≫ tensorCochain μ a b (n+1)

@[simp] theorem twice {A : ModuleCat.{0} ℤ} (a : A ⟶ M) : a+a=0 := by
  apply ModuleCat.hom_ext
  ext x
  exact CharTwo.add_self_eq_zero (a x)

theorem neg_eq {A : ModuleCat.{0} ℤ} (a : A ⟶ M) : -a=a := neg_eq_iff_add_eq_zero.mpr (twice a)

@[simp] theorem sign {A : ModuleCat.{0} ℤ} (n : ℕ) (a : A ⟶ M) : ((-1 : ℤ)^n) • a = a := by
  rcases neg_one_pow_eq_or ℤ n with h|h <;> simp [h,neg_eq]

private theorem braid_mul : (β_ M M).hom ≫ μ = μ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  exact mul_comm b a

@[simp] theorem cupOne_add_left (n : ℕ) (a a' : Co X p) (b : Co X q) :
    cupOne n (a+a') b = cupOne n a b + cupOne n a' b := by
  simp only [cupOne,tensorCochain_add_left,Preadditive.comp_add]

@[simp] theorem cupOne_add_right (n : ℕ) (a : Co X p) (b b' : Co X q) :
    cupOne n a (b+b') = cupOne n a b + cupOne n a b' := by
  simp only [cupOne,tensorCochain_add_right,Preadditive.comp_add]

@[simp] theorem cupOne_zero_left (n : ℕ) (b : Co X q) : cupOne n (0 : Co X p) b = 0 := by
  have e := cupOne_add_left n (0 : Co X p) 0 b
  simpa only [add_zero,twice] using e

@[simp] theorem cupOne_zero_right (n : ℕ) (a : Co X p) : cupOne n a (0 : Co X q) = 0 := by
  have e := cupOne_add_right n a (0 : Co X q) 0
  simpa only [add_zero,twice] using e

theorem cupOne_natural (f : C(X,Y)) (n : ℕ) (a : Co Y p) (b : Co Y q) :
    restrict f (cupOne n a b) = cupOne n (restrict f a) (restrict f b) := by
  unfold restrict cupOne
  rw [←Category.assoc,TopCat.alexanderWhitneyDiagonalKoszulBraidingHomotopy_hom_naturality,
    Category.assoc]
  congr 1
  exact tensorHom_f_comp_tensorCochain ..

theorem product_natural (f : C(X,Y)) (n : ℕ) (a : Co Y p) (b : Co Y q) :
    restrict f (product n a b) = product n (restrict f a) (restrict f b) := by
  unfold restrict product
  rw [←Category.assoc,←HomologicalComplex.comp_f,TopCat.alexanderWhitneyDiagonal_naturality,
    HomologicalComplex.comp_f,Category.assoc]
  congr 1
  exact tensorHom_f_comp_tensorCochain ..

@[simp] theorem product_add_left (n : ℕ) (a a' : Co X p) (b : Co X q) :
    product n (a+a') b = product n a b + product n a' b := by
  simp only [product,tensorCochain_add_left,Preadditive.comp_add]

@[simp] theorem product_add_right (n : ℕ) (a : Co X p) (b b' : Co X q) :
    product n a (b+b') = product n a b + product n a b' := by
  simp only [product,tensorCochain_add_right,Preadditive.comp_add]

@[simp] theorem product_zero_left (n : ℕ) (b : Co X q) : product n (0 : Co X p) b = 0 := by
  simpa only [add_zero,twice] using product_add_left n (0 : Co X p) 0 b

@[simp] theorem product_zero_right (n : ℕ) (a : Co X p) : product n a (0 : Co X q) = 0 := by
  simpa only [add_zero,twice] using product_add_right n a (0 : Co X q) 0

@[simp] theorem d_d (a : Co X p) : d (d a) = 0 := by simp [d]

theorem d_product (n : ℕ) (a : Co X p) (b : Co X q) :
    d (product n a b) = product (n+1) (d a) b + product (n+1) a (d b) := by
  simp only [d,product,← (D X).comm_assoc]
  rw [←Preadditive.comp_add]
  apply congrArg ((D X).f (n+1) ≫ ·)
  exact (d_comp_tensorCochain μ a b n).trans (by rw [sign])

/-- The defining differential identity for the first higher cup product. -/
theorem d_cupOne (n : ℕ) (a : Co X p) (b : Co X q) :
    d (cupOne n a b) = product (n+1) a b + product (n+1) b a +
      cupOne (n+1) (d a) b + cupOne (n+1) a (d b) := by
  have e := congrArg (fun k => k ≫ tensorCochain μ a b (n+1)) ((homotopy X).comm (n+1))
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
  have unit : u ≫ (β_ integers integers).hom = u := by
    change (λ_ (𝟙_ Coeff)).inv ≫ (β_ (𝟙_ Coeff) (𝟙_ Coeff)).hom = (λ_ (𝟙_ Coeff)).inv
    rw [braiding_tensorUnit_left,Iso.inv_hom_id_assoc,unitors_inv_equal]
  simp only [HomologicalComplex.comp_f,Preadditive.add_comp,Category.assoc,
    NatChainComplex.koszulBraidingHom_f_comp_tensorCochain,braid_mul,unit,sign,
    d_comp_tensorCochain,Preadditive.comp_add] at e
  change product (n+1) b a = d (cupOne n a b) +
    (cupOne (n+1) (d a) b + cupOne (n+1) a (d b)) + product (n+1) a b at e
  rw [e]
  generalize product (n+1) a b = v
  generalize cupOne (n+1) (d a) b = w
  generalize cupOne (n+1) a (d b) = z
  have reorder (t : Co X (n+1)) : v+(t+(w+z)+v)+w+z = t+(v+v)+(w+w)+(z+z) := by abel
  rw [reorder,twice,twice,twice,add_zero,add_zero,add_zero]

end TopComb.Geometry.CupOne
