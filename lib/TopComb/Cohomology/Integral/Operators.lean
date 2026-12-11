module

public import TopComb.Cohomology.Projective.CupRings
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import Mathlib.Algebra.DirectSum.Basic
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular

public section

/-!
# Integral cup products as operators

Integral cup products, viewed as operators on total cohomology. This lets
us compare products in a single ring while retaining their homogeneous degrees.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/IntegralCupOperators.lean`.
-/

noncomputable section
namespace TopComb.Geometry.IntegralCup

open CategoryTheory MonoidalCategory TauCeti Postnikov
open scoped DirectSum
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev IH (X : Type) [TopologicalSpace X] (d : ℕ) := ↥(H X integers d)
abbrev prod {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : IH X q) : IH X d :=
  cup (λ_ integers).hom h a b
abbrev total (X : Type) [TopologicalSpace X] := ⨁ q, IH X q
abbrev operators (X : Type) [TopologicalSpace X] := AddMonoid.End (total X)

/-- The operator of left cup multiplication by a homogeneous integral class. -/
def act {p : ℕ} (a : IH X p) : operators X :=
  DirectSum.toAddMonoid fun q => (DirectSum.of (IH X) (p+q)).comp
    (((_root_.TopCat.of X).singularCup ℤ (λ_ integers).inv (λ_ integers).hom p q _ rfl a).toAddMonoidHom)

theorem act_of {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : IH X q) :
    act a (DirectSum.of (IH X) q b) = DirectSum.of (IH X) d (prod h a b) := by
  subst d
  exact DirectSum.toAddMonoid_of (β := IH X) _ q b

theorem act_prod {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : IH X q) :
    act (prod h a b) = act a * act b := by
  apply DirectSum.addHom_ext
  intro r c
  change act (prod h a b) (DirectSum.of (IH X) r c) = act a (act b (DirectSum.of (IH X) r c))
  rw [act_of rfl, act_of rfl, act_of (show p+(q+r)=d+r by omega)]
  exact congrArg _ ((_root_.TopCat.of X).singularCup_assoc_unit ℤ h rfl rfl (by omega) a b c)

@[simp] theorem act_zero (p : ℕ) : act (0 : IH X p) = 0 := by
  apply DirectSum.addHom_ext
  intro q c
  change act (0 : IH X p) (DirectSum.of (IH X) q c) = 0
  rw [act_of rfl]
  simp [prod, cup]

theorem act_sub {p : ℕ} (a b : IH X p) : act (a-b) = act a - act b := by
  apply DirectSum.addHom_ext
  intro q c
  change act (a-b) (DirectSum.of (IH X) q c) =
    act a (DirectSum.of (IH X) q c) - act b (DirectSum.of (IH X) q c)
  rw [act_of rfl, act_of rfl, act_of rfl]
  simp [prod, cup]

/-- Left cup multiplication depends additively on its homogeneous class. -/
@[expose] def actHom (p : ℕ) : IH X p →+ operators X :=
  AddMonoidHom.ofMapSub act act_sub

theorem act_zsmul {p : ℕ} (c : ℤ) (a : IH X p) : act (c • a) = c • act a :=
  map_zsmul (actHom p) c a

theorem act_injective (p : ℕ) : Function.Injective (act (X := X) (p := p)) := by
  intro a b h
  let u := (_root_.TopCat.of X).singularCohomologyZeroOne (k := ℤ)
  have hu (c : IH X p) : prod (Nat.add_zero p) c u = c :=
    (_root_.TopCat.of X).singularCup_singularCohomologyZeroOne_right (Nat.add_zero p) c
  have e := DFunLike.congr_fun h (DirectSum.of (IH X) 0 u)
  rw [act_of (Nat.add_zero p), act_of (Nat.add_zero p), hu, hu] at e
  exact DirectSum.of_injective (β := IH X) p e

theorem act_unit : act ((_root_.TopCat.of X).singularCohomologyZeroOne (k := ℤ)) = 1 := by
  apply DirectSum.addHom_ext
  intro q c
  change act _ (DirectSum.of (IH X) q c) = DirectSum.of (IH X) q c
  rw [act_of (Nat.zero_add q)]
  exact congrArg _ ((_root_.TopCat.of X).singularCup_singularCohomologyZeroOne_left (Nat.zero_add q) c)

theorem commute_two {q : ℕ} (a : IH X 2) (b : IH X q) : Commute (act a) (act b) := by
  change act a * act b = act b * act a
  rw [← act_prod rfl, ← act_prod (show q+2=2+q by omega)]
  congr 1
  have h := (_root_.TopCat.of X).singularCup_gradedComm_tensorUnit ℤ
    (μ := (λ_ integers).hom) (IsCommMonObj.mul_comm _) rfl a b
  change prod (show q+2=2+q by omega) b a = ((-1 : ℤ)^(2*q)) • prod rfl a b at h
  simpa only [pow_mul, neg_one_sq, one_pow, one_zsmul] using h.symm

theorem act_power {r : ℕ} (a : IH X r) (j : ℕ) :
    act (posPower a j) = act a ^ (j+1) := by
  induction j with
  | zero =>
    change act (cast (congrArg (fun d => IH X d) (mul_one r).symm) a) = _
    have cast_act {i j : ℕ} (e : i=j) (v : IH X i) :
        act (cast (congrArg (fun k => IH X k) e) v) = act v := by subst j; rfl
    rw [cast_act (mul_one r).symm, pow_one]
  | succ j ih =>
    have hm : multiplication ℤ = (λ_ integers).hom := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro b c
      change b*c=b • c
      simp
    rw [posPower, hm, pow_succ (act a) (j+1), ← ih]
    exact act_prod _ _ _

/-- Any two integral classes vanishing respectively on the members of an open
cover have zero cup product. -/
theorem zero_of_open_cover {M : Coeff} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = Set.univ)
    {p q d : ℕ} (h : p+q=d) (a : IH X p) (b : H X M q)
    (ha : pull (ContinuousMap.subtypeVal U) integers p a = 0)
    (hb : pull (ContinuousMap.subtypeVal V) M q b = 0) : cup (λ_ M).hom h a b = 0 := by
  have lift {A : Coeff} {W : Set X} {m : ℕ} (c : H X A m)
      (hc : pull (ContinuousMap.subtypeVal W) A m c = 0) :=
    (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset (X := _root_.TopCat.of X) W).singularCohomology_exact_space integers ℤ A m) c hc
  obtain ⟨a',rfl⟩ := lift a ha
  obtain ⟨b',rfl⟩ := lift b hb
  have eq := TopCat.singularCohomologyπ_singularRelativeCup (X := _root_.TopCat.of X) ℤ
    (λ_ integers).inv (λ_ M).hom U V (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) p q d h a' b'
  have van (z : (TopPair.ofSubset (X := _root_.TopCat.of X) (U ∪ V)).singularCohomology integers ℤ M d) :
      (TopPair.ofSubset (X := _root_.TopCat.of X) (U ∪ V)).singularCohomologyπ integers ℤ M d z = 0 := by
    revert z
    rw [cover]
    exact fun z => ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z
  exact eq.symm.trans (van _)

variable {ι : Type}
@[expose] def word (a : ι → IH X 2) : (w : List ι) → IH X (2*w.length)
  | [] => (_root_.TopCat.of X).singularCohomologyZeroOne (k := ℤ)
  | i::w => prod (by simp; omega) (a i) (word a w)

theorem act_word (a : ι → IH X 2) (w : List ι) : act (word a w) = (w.map (act ∘ a)).prod := by
  induction w with
  | nil => exact act_unit
  | cons i w ih => rw [word, act_prod, ih]; rfl

theorem word_map (f : C(X,Y)) (a : ι → IH Y 2) (w : List ι) :
    pull f integers _ (word a w) = word (fun i => pull f integers 2 (a i)) w := by
  induction w with
  | nil => exact singularCohomologyMap_singularCohomologyZeroOne (k := ℤ) (_root_.TopCat.ofHom f)
  | cons i w ih => rw [word, word, prod, natural_cup, ih]; rfl

theorem word_generated (a : ι → IH X 2) (w : List ι) : Generated X 2 integers _ (word a w) := by
  induction w with
  | nil => exact .input _ (by simp)
  | cons i w ih => exact .mul _ _ (.input _ le_rfl) ih

end TopComb.Geometry.IntegralCup
