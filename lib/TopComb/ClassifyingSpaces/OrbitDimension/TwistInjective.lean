module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.Multiplication
public import TopComb.ClassifyingSpaces.OrbitDimension.CyclicTwist
public import TopComb.ClassifyingSpaces.OrbitDimension.TrivialAction
public import TopComb.Cohomology.LerayHirschProduct
public import TopComb.Volovikov.Kunneth

/-!
# The multiplication by `t` for trivial actions of `ℤ/p`

Let `G = ℤ/p` act trivially on `F`, let `A ⊆ F` and let `K` be a field of characteristic `p`. The
multiplication by `t ∈ H²(BS¹; K)` on `H^*(BG × (F, A); K)` is injective: `H^*(BG; K)` is
one-dimensional in each degree, the multiplication by `t` on it is injective, and by the Künneth
theorem `H^*(BG × F; K)` is the tensor product. In terms of the circle space `Y = S¹/G × F` this is
the multiplication by `t` on `H^*_{S¹}(Y, Y_A; K)`. So (6.3) in T. tom Dieck, *Transformation
Groups* (de Gruyter 1987), III.6, p. 219, holds for `p ≠ 0`.

* `TopComb.OrbitDimension.injective_cup_rootsOrbit`: the multiplication by `t` on `H^*(BG; K)`;
* `TopComb.OrbitDimension.injective_relCup_prod`: products with a space and pairs;
* `TopComb.OrbitDimension.injective_borelOperator_twist`: the theorem.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet pairMap rel_rel mk_mem_orbitSet relCup Double toDouble
  ofFold fold injective_toDouble toDouble_cup)

namespace TopComb.OrbitDimension

open OrbitPairs
open Volovikov.Periodicity (Cg)
open PairCohomology (Total of)

variable {K : Type} [Field K]

/-! ### The classifying space -/

section Roots

variable {m : ℕ} (hm : m ≠ 0) (hK : (m : K) = 0)

/-- The class `t ∈ H²(ES¹/μ_m; K)`. -/
abbrev rootsClass (K : Type) [Field K] (m : ℕ) :
    H (ModuleCat.of K K) (TopCat.of (RootsOrbit m)) 2 :=
  cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K)

include hm hK

/-- **The multiplication by** `t` on `H^*(ES¹/μ_m; K)` is injective if `m = 0` in `K`. -/
theorem injective_cup_rootsOrbit (i n : ℕ) (h : 2 + i = n) :
    Function.Injective ((TopCat.of (RootsOrbit m)).singularCup K (λ_ (ModuleCat.of K K)).inv
      (λ_ (ModuleCat.of K K)).hom 2 i n h (rootsClass K m)) := by
  obtain rfl : n = i + 2 := by omega
  suffices hi : Function.Injective (cupRight (ModuleCat.of K K) (rootsClass K m) i (i + 2) rfl) by
    intro a b hab
    exact hi ((cupRight_two_eq _ _ rfl h a).trans (hab.trans (cupRight_two_eq _ _ rfl h b).symm))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := surjective_rootsProj_even K hm 0 x
    have h₁ := (pull_cupRight (ModuleCat.of K K) (rootsOrbitProj m) (circleChern K) 0 2 rfl
      y).trans hx
    obtain ⟨z, hz⟩ := (rootsProj_eq_zero_iff K hm two_ne_zero _).1 h₁
    have h₂ : cupRight (ModuleCat.of K K) (circleChern K) 0 2 rfl y = 0 := by
      rw [← hz, ← Nat.cast_smul_eq_nsmul K, hK, zero_smul]
    rw [(injective_iff_map_eq_zero _).1 (bijective_cup_circleChern (ModuleCat.of K K) 0).1 y h₂]
    exact map_zero _
  · exact (bijective_cup_rootsOrbit (ModuleCat.of K K) hm hi).1

/-- The cohomology of `ES¹/μ_m` is finite dimensional in each degree. -/
theorem finite_cohomology_rootsOrbit (n : ℕ) :
    Module.Finite K (CohomologyGroup K (TopCat.of (RootsOrbit m)) n) := by
  have hB (n : ℕ) : Module.Finite K
      (CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Module.Finite.of_surjective (LinearMap.toSpanSingleton K _ (circleChernPow K k))
        (bijective_smul_circleChernPow K k).2
    · have := subsingleton_cohomology_circle_of_odd K (n := 2 * k + 1) ⟨k, rfl⟩
      infer_instance
  cases n with
  | zero =>
    have h : Module.Finite K (CohomologyGroup K (TopCat.of (RootsOrbit m)) (2 * 0)) :=
      Module.Finite.of_surjective (LinearMap.toSpanSingleton K _ (rootsChernPow K m 0))
        (surjective_smul_rootsChernPow K hm 0)
    exact h
  | succ n =>
    obtain ⟨ψ, -, h₁, h₂⟩ := exists_split_gysin_rootsProj (ModuleCat.of K K) hm hK
    have := hB (n + 1)
    have := hB n
    exact Module.Finite.of_exact (f := cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) (n + 1))
      (h₁ (n + 1) n rfl) (h₂ (n + 1) n rfl)

end Roots

/-! ### Products -/

section Products

variable {Z F : Type} [TopologicalSpace Z] [TopologicalSpace F] (A : Set F)

/-- The double of `Z × F` along `Z × A` is the product of `Z` with the double of `F`. -/
def doubleProdHomeomorph : Double {v : Z × F | v.2 ∈ A} ≃ₜ Z × Double A where
  toFun x := (x.1.1.1, ⟨(x.1.1.2, x.1.2), x.2⟩)
  invFun x := ⟨((x.1, x.2.1.1), x.2.1.2), x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Products**: let the product with `e ∈ H²(Z; K)` be injective on `H^*(Z; K)`, and let `Z` have
finite dimensional cohomology in each degree. Then the product with `e × 1` is injective on
`H^*(Z × F, Z × A; K)`, for every pair `(F, A)`. -/
theorem injective_relCup_prod (e : H (ModuleCat.of K K) (TopCat.of Z) 2)
    (hZ : ∀ n, Module.Finite K (CohomologyGroup K (TopCat.of Z) n))
    (he : ∀ i n (h : 2 + i = n), Function.Injective ((TopCat.of Z).singularCup K
      (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 i n h e))
    (i n : ℕ) (h : 2 + i = n) :
    Function.Injective (relCup (ModuleCat.of K K) {v : Z × F | v.2 ∈ A}
      (pull (ModuleCat.of K K) (TopCat.ofHom ContinuousMap.fst) 2 e) i n h) := by
  let S : Set (Z × F) := {v | v.2 ∈ A}
  let f : TopCat.of (Double S) ⟶ TopCat.of Z ⊗ TopCat.of (Double A) :=
    TopCat.ofHom ⟨doubleProdHomeomorph A, (doubleProdHomeomorph A).continuous⟩
  have hf (j : ℕ) : Function.Bijective (pull (ModuleCat.of K K) f j) :=
    (homotopyPullback (doubleProdHomeomorph (Z := Z) A).toHomotopyEquiv
      (ModuleCat.of K K) j).bijective
  have h₁ := Volovikov.injective_singularCup_singularCohomologyMap K f hf _
    (Volovikov.injective_singularCup_fst K (TopCat.of Z) (TopCat.of (Double A))
      (fun j ↦ finite_singularHomology_of_finite_singularCohomology _ j (hZ j)) e
      fun i n h ↦ he i n h) i n h
  have h₂ : pull (ModuleCat.of K K) f 2 (pull (ModuleCat.of K K)
      (CartesianMonoidalCategory.fst (TopCat.of Z) (TopCat.of (Double A))) 2 e) =
        ofFold (ModuleCat.of K K) S 2
          (pull (ModuleCat.of K K) (TopCat.ofHom ContinuousMap.fst) 2 e) :=
    (RelativeDouble.pull_pull _ _ _ 2 e).trans (RelativeDouble.pull_pull (ModuleCat.of K K)
      (TopCat.ofHom (fold S)) (TopCat.ofHom ContinuousMap.fst) 2 e).symm
  intro x y hxy
  refine injective_toDouble (ModuleCat.of K K) S i (h₁ ?_)
  have h₃ (x) := (congrArg (fun u ↦ (TopCat.of (Double S)).singularCup K
    (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 i n h u
      (toDouble (ModuleCat.of K K) S i x)) h₂).trans
        (toDouble_cup (B := S) h _ x).symm
  exact (h₃ x).trans ((congrArg (toDouble (ModuleCat.of K K) S n) hxy).trans (h₃ y).symm)

end Products

/-! ### Trivial actions -/

section Trivial

variable (p : ℕ) [NeZero p]

/-- The rotations are the `p`-th roots of unity. -/
theorem rot_mem_circleRoots (g : Cg p) : RotationCircle.rot p g ∈ circleRoots p :=
  mem_circleRoots.2 (Volovikov.pow_eq_one_iff_exists_toCircle.2 ⟨_, rfl⟩)

/-- Every `p`-th root of unity is a rotation. -/
theorem exists_rot_eq {w : Circle} (hw : w ∈ circleRoots p) :
    ∃ g : Cg p, RotationCircle.rot p g = w :=
  let ⟨a, ha⟩ := Volovikov.pow_eq_one_iff_exists_toCircle.1 (mem_circleRoots.1 hw)
  ⟨Multiplicative.ofAdd a, ha⟩

variable {F : Type} [TopologicalSpace F] [MulAction (Cg p) F] (ht : ∀ (g : Cg p) (x : F), g • x = x)
  (Q : Type) [TopologicalSpace Q] [MulAction Circle Q] [ContinuousConstSMul Circle Q]

/-- **Trivial actions**: `Q/μ_p × F ≅ (Q × F)/G`, `G = ℤ/p`, if `G` acts trivially on `F`. -/
def trivialOrbits : orbitRel.Quotient (circleRoots p) Q × F ≃ₜ
    orbitRel.Quotient (Cg p) (Rotated p Q × F) where
  toFun v := Quotient.lift (fun q : Q ↦
    Quotient.mk (orbitRel (Cg p) (Rotated p Q × F)) (q, v.2)) (by
      rintro _ q ⟨w, rfl⟩
      obtain ⟨g, hg⟩ := exists_rot_eq p w.2
      exact Quotient.sound ⟨g, Prod.ext (congrArg (· • q) hg) (ht g v.2)⟩) v.1
  invFun := Quotient.lift (fun v ↦ (Quotient.mk (orbitRel (circleRoots p) Q) v.1, v.2)) (by
    rintro _ v ⟨g, rfl⟩
    exact Prod.ext (Quotient.sound ⟨⟨_, rot_mem_circleRoots p g⟩, rfl⟩) (ht g v.2))
  left_inv v := by
    obtain ⟨q, x⟩ := v
    induction q using Quotient.inductionOn with | _ q
    rfl
  right_inv v := by
    induction v using Quotient.inductionOn with | _ v
    rfl
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Quotient.mk (orbitRel (circleRoots p) Q)) :=
      isOpenQuotientMap_quotientMk
    have h := hq.prodMap (IsOpenQuotientMap.id (X := F))
    rw [h.isQuotientMap.continuous_iff]
    exact continuous_quotient_mk' (s := orbitRel (Cg p) (Rotated p Q × F))
  continuous_invFun := Continuous.quotient_lift
    ((continuous_quotient_mk' (s := orbitRel (circleRoots p) Q)).prodMap continuous_id) _

variable [ContinuousConstSMul (Cg p) F] (A : SubMulAction (Cg p) F)

/-- If the products with `c` on `H^*(P/S¹, B/S¹; K)` are injective in each degree, then the operator
is injective. -/
theorem injective_chernOperator_of_relCup {P : Type} [TopologicalSpace P] [MulAction Circle P]
    (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
    (B : SubMulAction Circle P) (h : ∀ i, Function.Injective (relCup (ModuleCat.of K K) (orbitSet B)
      (CircleNumeration.chern K l hl) i (i + 2) (add_comm 2 i))) :
    Function.Injective (chernOperator (K := K) l hl B) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
  exact (injective_iff_map_eq_zero _).1 (h n) _ ((chernOperator_apply l hl B x n).symm.trans
    (congrArg (fun y : Total K (pair (orbitSet B)) ↦ y (n + 2)) hx))

include ht in
/-- **The multiplication by** `t` on `H^*_{S¹}(Y, Y_A; K)`, `Y = (F × S¹)/G`, is injective if
`G = ℤ/p` acts trivially on `F` and `p = 0` in `K`. -/
theorem injective_borelOperator_twist (hK : (p : K) = 0) :
    Function.Injective (borelOperator K (twistSub p A)) := by
  have hp : p ≠ 0 := NeZero.ne p
  refine injective_chernOperator_of_relCup _ _ _ fun i ↦ ?_
  let e := (trivialOrbits p ht (MilnorJoin Circle)).trans (twistOrbits p F (MilnorJoin Circle))
  let S : Set (RootsOrbit p × F) := {v | v.2 ∈ A}
  have he (v) : v ∈ S ↔ e v ∈ orbitSet (CirclePeriodicity.total (twistSub p A)) := by
    refine Iff.trans ?_ (mem_twistOrbits p (MilnorJoin Circle) A _)
    obtain ⟨q, x⟩ := v
    induction q using Quotient.inductionOn with | _ q
    exact (mk_mem_orbitSet (prodRight (Rotated p (MilnorJoin Circle)) A)
      (x := ((show Rotated p (MilnorJoin Circle) from q), x))).symm
  let f : pair S ⟶ pair (orbitSet (CirclePeriodicity.total (twistSub p A))) :=
    pairMap ⟨e, e.continuous⟩ fun x hx ↦ (he x).1 hx
  have hf (n : ℕ) : Function.Bijective (rel (ModuleCat.of K K) f n) :=
    bijective_rel_homeomorph (ModuleCat.of K K) e he n
  have h₁ := injective_relCup_prod (A : Set F) (rootsClass K p)
    (finite_cohomology_rootsOrbit hp hK) (injective_cup_rootsOrbit hp hK) i (i + 2) (add_comm 2 i)
  let c := CircleNumeration.chern K
    (ContinuousMap.fst : C(MilnorJoin Circle × Twist p F, MilnorJoin Circle)) fun _ _ ↦ rfl
  have hc : pull (ModuleCat.of K K) (TopPair.Hom.fst f) 2 c =
      pull (ModuleCat.of K K) (TopCat.ofHom ContinuousMap.fst) 2 (rootsClass K p) := by
    refine (RelativeDouble.pull_pull _ _ _ 2 _).trans
      (Eq.trans ?_ (RelativeDouble.pull_pull _ _ _ 2 _).symm)
    refine congrArg (fun φ ↦ pull (ModuleCat.of K K) φ 2 (circleChern K)) (TopCat.ext fun v ↦ ?_)
    refine (congrArg (MilnorJoin.onOrbits (ContinuousMap.fst :
      C(MilnorJoin Circle × Twist p F, MilnorJoin Circle)) fun _ _ ↦ rfl)
        (ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst _ _) v)).trans ?_
    obtain ⟨q, x⟩ := v
    induction q using Quotient.inductionOn with | _ q
    rfl
  have h₂ (x) : relCup (ModuleCat.of K K) S
      (pull (ModuleCat.of K K) (TopCat.ofHom ContinuousMap.fst) 2 (rootsClass K p)) i (i + 2)
        (add_comm 2 i) (rel (ModuleCat.of K K) f i x) =
      rel (ModuleCat.of K K) f (i + 2) (relCup (ModuleCat.of K K) _ c i (i + 2) (add_comm 2 i) x) :=
    hc ▸ TopPair.singularCup_naturality K f (λ_ (ModuleCat.of K K)).inv
      (λ_ (ModuleCat.of K K)).hom 2 i (i + 2) (add_comm 2 i) c x
  intro x y hxy
  refine (hf i).1 (h₁ ?_)
  exact (h₂ x).trans ((congrArg (rel (ModuleCat.of K K) f (i + 2)) hxy).trans (h₂ y).symm)

end Trivial

end TopComb.OrbitDimension
