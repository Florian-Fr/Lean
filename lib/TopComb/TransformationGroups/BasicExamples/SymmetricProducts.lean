module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Data.Fintype.Fiber
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Symmetric products

The symmetric group of a finite set `ι` acts on the product `X^ι` by permuting the factors. The
orbit space is the symmetric product `TopComb.SymmetricProduct ι X`.

* `TopComb.SymmetricProduct.homeomorph`: a continuous surjection `f` from the compact space `X^ι`
  onto a Hausdorff space, with `f x = f y` if and only if `x` and `y` agree up to a permutation,
  identifies the symmetric product with its target.
* `TopComb.symmetricProductCircleHomeomorph`: the symmetric product of circles is the space of
  conjugacy classes of the unitary group.
* `TopComb.binaryFormHomeomorph`: the symmetric product `SPⁿ(P¹)` of the projective line over `ℝ`
  or `ℂ` is the space of the points `[c₀, …, cₙ]` of `Pⁿ` for which the binary form
  `∑ cⱼ xⁿ⁻ʲ yʲ` is a product of linear forms; over `ℂ` this is all of `Pⁿ`
  (`TopComb.binaryFormMap_surjective`, `TopComb.symmetricProductComplexLine`).

These are parts of Exercises 10 and 11 of I.(2.19) of T. tom Dieck, *Transformation Groups*.
-/

@[expose] public section

open Set Topology MulAction Polynomial
open scoped LinearAlgebra.Projectivization

namespace TopComb

/-! ### Symmetric products of spaces -/

section General

variable (ι X : Type*)

/-- The action of the symmetric group on `X^ι` by permuting the factors, `(σ x)ᵢ = x_{σ⁻¹ i}`. -/
abbrev permuteFactors : MulAction (Equiv.Perm ι) (ι → X) := arrowAction

/-- The symmetric product of `X`: the orbit space of the action of the symmetric group on `X^ι`. -/
def SymmetricProduct : Type _ := @orbitRel.Quotient (Equiv.Perm ι) (ι → X) _ (permuteFactors ι X)

namespace SymmetricProduct

variable {ι X}

/-- The class of a family of points in the symmetric product. -/
def mk (x : ι → X) : SymmetricProduct ι X := Quotient.mk _ x

theorem mk_surjective : Function.Surjective (mk : (ι → X) → SymmetricProduct ι X) :=
  Quotient.mk_surjective

theorem mem_orbit_iff {x y : ι → X} :
    x ∈ @orbit (Equiv.Perm ι) (ι → X) (permuteFactors ι X).toSMul y ↔
      ∃ σ : Equiv.Perm ι, y ∘ σ = x :=
  ⟨fun ⟨σ, h⟩ => ⟨σ⁻¹, h⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, by
    rw [← h]; funext i; change y (σ⁻¹⁻¹ i) = y (σ i); rw [inv_inv]⟩⟩

theorem mk_eq_mk_iff {x y : ι → X} : mk x = mk y ↔ ∃ σ : Equiv.Perm ι, y ∘ σ = x :=
  Quotient.eq.trans (Iff.trans (by rfl) mem_orbit_iff)

/-- Two finite families have the same class if and only if they define the same multiset. -/
theorem mk_eq_mk_iff_map_univ [Fintype ι] {x y : ι → X} :
    mk x = mk y ↔ Finset.univ.val.map x = Finset.univ.val.map y := by
  rw [mk_eq_mk_iff]
  refine ⟨?_, Function.exists_perm_of_map_univ_eq⟩
  rintro ⟨σ, rfl⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable [TopologicalSpace X]

instance : TopologicalSpace (SymmetricProduct ι X) :=
  inferInstanceAs (TopologicalSpace (@orbitRel.Quotient (Equiv.Perm ι) (ι → X) _
    (permuteFactors ι X)))

theorem isQuotientMap_mk : IsQuotientMap (mk : (ι → X) → SymmetricProduct ι X) :=
  isQuotientMap_quotient_mk'

variable {Y : Type*} [TopologicalSpace Y]

/-- A quotient map on `X^ι` whose fibres are the classes up to permutation identifies the symmetric
product with its target. -/
noncomputable def homeomorphOfIsQuotientMap (f : (ι → X) → Y) (hf : IsQuotientMap f)
    (h : ∀ x y, f x = f y ↔ mk x = mk y) : SymmetricProduct ι X ≃ₜ Y :=
  letI := permuteFactors ι X
  orbitSpaceHomeomorph (G := Equiv.Perm ι) f hf fun x y =>
    (h x y).trans (mk_eq_mk_iff.trans mem_orbit_iff.symm)

@[simp]
theorem homeomorphOfIsQuotientMap_mk (f : (ι → X) → Y) (hf : IsQuotientMap f)
    (h : ∀ x y, f x = f y ↔ mk x = mk y) (x : ι → X) :
    homeomorphOfIsQuotientMap f hf h (mk x) = f x :=
  rfl

/-- A continuous surjection of the compact space `X^ι` onto a Hausdorff space whose fibres are the
classes up to permutation identifies the symmetric product with its target. -/
noncomputable def homeomorph [CompactSpace X] [T2Space Y] (f : (ι → X) → Y) (hf : Continuous f)
    (hs : Function.Surjective f) (h : ∀ x y, f x = f y ↔ mk x = mk y) :
    SymmetricProduct ι X ≃ₜ Y :=
  homeomorphOfIsQuotientMap f (hf.isClosedMap.isQuotientMap hf hs) h

@[simp]
theorem homeomorph_mk [CompactSpace X] [T2Space Y] (f : (ι → X) → Y) (hf : Continuous f)
    (hs : Function.Surjective f) (h : ∀ x y, f x = f y ↔ mk x = mk y) (x : ι → X) :
    homeomorph f hf hs h (mk x) = f x :=
  rfl

/-- A homeomorphism `X ≃ Y` induces a homeomorphism of symmetric products. -/
noncomputable def congr (e : X ≃ₜ Y) : SymmetricProduct ι X ≃ₜ SymmetricProduct ι Y :=
  homeomorphOfIsQuotientMap (fun x => mk (e ∘ x))
    (isQuotientMap_mk.comp (Homeomorph.piCongrRight fun _ : ι => e).isQuotientMap) fun x y => by
      rw [mk_eq_mk_iff, mk_eq_mk_iff]
      refine exists_congr fun σ => ?_
      rw [Function.comp_assoc]
      exact e.injective.comp_left.eq_iff

@[simp]
theorem congr_mk (e : X ≃ₜ Y) (x : ι → X) : congr e (mk x) = mk (e ∘ x) :=
  rfl

end SymmetricProduct

end General

/-! ### Conjugacy classes of the unitary group -/

section Unitary

open Matrix TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two diagonal unitary matrices are conjugate in `U(n)` if and only if their diagonal entries
agree up to a permutation. -/
theorem isConj_unitaryTorusHom_iff {z w : n → Circle} :
    IsConj (unitaryTorusHom n z) (unitaryTorusHom n w) ↔
      SymmetricProduct.mk z = SymmetricProduct.mk w := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := isConj_iff.1 h
    have hchar : (diagonal fun i => (z i : ℂ)).charpoly =
        (diagonal fun i => (w i : ℂ)).charpoly := by
      have h1 : (u : Matrix n n ℂ) * (diagonal fun i => (z i : ℂ)) * star (u : Matrix n n ℂ) =
          diagonal fun i => (w i : ℂ) := by
        have := congrArg (Subtype.val : unitaryGroup n ℂ → Matrix n n ℂ) hu
        simpa using this
      rw [← h1, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        mem_unitaryGroup_iff'.1 u.2, Matrix.mul_one]
    rw [charpoly_diagonal, charpoly_diagonal] at hchar
    have hroots : Finset.univ.val.map (fun i => (z i : ℂ)) =
        Finset.univ.val.map (fun i => (w i : ℂ)) := by
      have key : ∀ v : n → ℂ, (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := fun v => by
        rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map v), Multiset.map_map]; rfl
      rw [← key, ← key, hchar]
    refine SymmetricProduct.mk_eq_mk_iff_map_univ.2
      (Multiset.map_injective (f := fun c : Circle => (c : ℂ)) Circle.coe_injective ?_)
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots
  · intro h
    obtain ⟨σ, rfl⟩ := SymmetricProduct.mk_eq_mk_iff.1 h
    refine isConj_iff.2 ⟨permutationUnitary σ, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    ext i j
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_permutationUnitary, coe_unitaryTorusHom,
      coe_unitaryTorusHom, mul_diagonal, diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_some_iff, Function.comp_apply]
    split_ifs with h
    · subst h; simp
    · simp

/-- The space of conjugacy classes of a compact Hausdorff group is a Hausdorff space. -/
theorem t2Space_quotient_conjAct (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] : T2Space (orbitRel.Quotient (ConjAct G) G) := by
  let : TopologicalSpace (ConjAct G) := inferInstanceAs (TopologicalSpace G)
  have : IsTopologicalGroup (ConjAct G) := inferInstanceAs (IsTopologicalGroup G)
  have : CompactSpace (ConjAct G) := inferInstanceAs (CompactSpace G)
  have : ContinuousSMul (ConjAct G) G := ⟨by
    change Continuous fun p : G × G => p.1 * p.2 * p.1⁻¹
    fun_prop⟩
  exact t2Space_orbitRel_quotient

variable (n) in
/-- The symmetric product of circles is the space of conjugacy classes of the unitary group: the
class of `(zᵢ)` corresponds to the conjugacy class of the diagonal matrix with entries `zᵢ`. -/
noncomputable def symmetricProductCircleHomeomorph :
    SymmetricProduct n Circle ≃ₜ
      orbitRel.Quotient (ConjAct (unitaryGroup n ℂ)) (unitaryGroup n ℂ) :=
  haveI : T2Space (orbitRel.Quotient (ConjAct (unitaryGroup n ℂ)) (unitaryGroup n ℂ)) :=
    t2Space_quotient_conjAct _
  SymmetricProduct.homeomorph
    (fun z => Quotient.mk (orbitRel (ConjAct (unitaryGroup n ℂ)) _) (unitaryTorusHom n z))
    (continuous_quotient_mk'.comp continuous_unitaryTorusHom)
    (fun q => Quotient.inductionOn q fun g => by
      obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom g
      exact ⟨z, Quotient.sound (orbitRel_apply.2 (ConjAct.mem_orbit_conjAct.2 hz.symm))⟩)
    fun z w => by
      rw [← isConj_unitaryTorusHom_iff, Quotient.eq, orbitRel_apply, ConjAct.mem_orbit_conjAct]

theorem symmetricProductCircleHomeomorph_mk (z : n → Circle) :
    symmetricProductCircleHomeomorph n (SymmetricProduct.mk z) =
      Quotient.mk (orbitRel (ConjAct (unitaryGroup n ℂ)) _) (unitaryTorusHom n z) :=
  rfl

end Unitary

/-! ### Binary forms -/

section BinaryForms

variable {K : Type*} [Field K]

/-- The polynomial `∏ (aᵢ + bᵢ T)` of a family of pairs `(aᵢ, bᵢ)`. -/
noncomputable def linearProduct {ι : Type*} (s : Finset ι) (v : ι → Fin 2 → K) : K[X] :=
  ∏ i ∈ s, (C (v i 0) + C (v i 1) * X)

theorem natDegree_linearProduct_le {ι : Type*} (s : Finset ι) (v : ι → Fin 2 → K) :
    (linearProduct s v).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans
    (by simp))
  rw [add_comm]; exact natDegree_linear_le

theorem linear_ne_zero {v : Fin 2 → K} (hv : v ≠ 0) : C (v 0) + C (v 1) * X ≠ 0 := by
  intro h
  refine hv (funext fun j => ?_)
  fin_cases j
  · simpa using congrArg (fun p : K[X] => p.coeff 0) h
  · simpa [coeff_C] using congrArg (fun p : K[X] => p.coeff 1) h

theorem linearProduct_ne_zero {ι : Type*} (s : Finset ι) {v : ι → Fin 2 → K} (hv : ∀ i, v i ≠ 0) :
    linearProduct s v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => linear_ne_zero (hv i)

/-- The coefficients `(c₀, …, cₙ)` of `∏ (aᵢ x + bᵢ y) = ∑ cⱼ xⁿ⁻ʲ yʲ`. -/
noncomputable def formCoeff {n : ℕ} (v : Fin n → Fin 2 → K) : Fin (n + 1) → K :=
  fun j => (linearProduct Finset.univ v).coeff j

theorem prod_eq_sum_formCoeff {n : ℕ} (v : Fin n → Fin 2 → K) (x y : K) :
    ∏ i, (v i 0 * x + v i 1 * y) = ∑ j, formCoeff v j * (x ^ (n - j : ℕ) * y ^ (j : ℕ)) := by
  have key : ∀ (m : ℕ) (p : Fin m → Fin 2 → K),
      ∏ i, (p i 0 * x + p i 1 * y) =
        ∑ j ∈ Finset.range (m + 1), (linearProduct Finset.univ p).coeff j *
          (x ^ (m - j) * y ^ j) := by
    intro m
    induction m with
    | zero => intro p; simp [linearProduct]
    | succ m ih =>
      intro p
      have hL : linearProduct Finset.univ p = (C (p 0 0) + C (p 0 1) * X) *
          linearProduct Finset.univ fun i : Fin m => p i.succ := by
        rw [linearProduct, Fin.prod_univ_succ]; rfl
      set q := linearProduct Finset.univ fun i : Fin m => p i.succ with hq
      have hdeg : q.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le ((natDegree_linearProduct_le _ _).trans (by simp)))
      have h0 : ∀ j, (C (p 0 0) * q).coeff j = p 0 0 * q.coeff j := fun j => coeff_C_mul _
      have h1 : ∀ j, ((C (p 0 1) * X) * q).coeff (j + 1) = p 0 1 * q.coeff j := fun j => by
        rw [mul_assoc, coeff_C_mul, coeff_X_mul]
      have h2 : ((C (p 0 1) * X) * q).coeff 0 = 0 := by
        rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
      rw [Fin.prod_univ_succ, ih fun i => p i.succ, ← hq, hL, add_mul]
      simp only [coeff_add, add_mul, Finset.sum_add_distrib, h0]
      congr 1
      · rw [Finset.sum_range_succ _ (m + 1), hdeg]
        simp only [mul_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_succ]
        ring
      · rw [Finset.sum_range_succ' _ (m + 1), h2]
        simp only [h1, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.add_sub_add_right, pow_succ]
        ring
  rw [key, Finset.sum_range]
  rfl

theorem formCoeff_ne_zero {n : ℕ} {v : Fin n → Fin 2 → K} (hv : ∀ i, v i ≠ 0) :
    formCoeff v ≠ 0 := by
  intro h
  refine linearProduct_ne_zero Finset.univ hv
    (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_))
  by_cases hj : j < n + 1
  · exact congrFun h ⟨j, hj⟩
  · simpa using coeff_eq_zero_of_natDegree_lt ((natDegree_linearProduct_le _ _).trans_lt
      (by simpa using hj))

theorem formCoeff_smul {n : ℕ} (c : Fin n → K) (v : Fin n → Fin 2 → K) :
    formCoeff (fun i => c i • v i) = (∏ i, c i) • formCoeff v := by
  funext j
  have : linearProduct Finset.univ (fun i => c i • v i) =
      C (∏ i, c i) * linearProduct Finset.univ v := by
    rw [linearProduct, linearProduct, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  rw [formCoeff, this, coeff_C_mul]; rfl

/-- The point of the projective line at which a linear form `a x + b y` corresponds to a root
`-a/b` of `a + b T`, or `∞` for `b = 0`. -/
noncomputable def lineCoordinate : ℙ K (Fin 2 → K) ≃ OnePoint K :=
  open Classical in (OnePoint.equivProjectivization K).symm

open Classical in
theorem lineCoordinate_mk (v : Fin 2 → K) (hv : v ≠ 0) :
    lineCoordinate (.mk K v hv) =
      if v 1 = 0 then OnePoint.infty else (((v 1)⁻¹ * v 0 : K) : OnePoint K) := by
  rw [lineCoordinate]
  convert OnePoint.equivProjectivization_symm_apply_mk (K := K) v hv

open Classical in
/-- The multiplicity of `-t` as a root of `∏ (aᵢ + bᵢ T)` is the number of the `i` for which the
line of `(aᵢ, bᵢ)` has the coordinate `t`. -/
theorem count_roots_linearProduct {ι : Type*} (s : Finset ι) {v : ι → Fin 2 → K}
    (hv : ∀ i, v i ≠ 0) (t : K) :
    (linearProduct s v).roots.count (-t) =
      (s.val.map fun i => lineCoordinate (.mk K (v i) (hv i))).count (t : OnePoint K) := by
  induction s using Finset.induction_on with
  | empty => simp [linearProduct]
  | insert i s hi ih =>
    have h : linearProduct (insert i s) v = (C (v i 0) + C (v i 1) * X) * linearProduct s v :=
      Finset.prod_insert hi
    rw [h, roots_mul (h ▸ linearProduct_ne_zero _ hv), Multiset.count_add, ih,
      Finset.insert_val_of_notMem hi, Multiset.map_cons, Multiset.count_cons, add_comm]
    congr 1
    rw [lineCoordinate_mk, add_comm (C (v i 0))]
    by_cases h1 : v i 1 = 0
    · simp [h1, OnePoint.coe_ne_infty]
    · rw [roots_C_mul_X_add_C _ h1, Multiset.count_singleton]
      simp [h1]

omit [Field K] in
/-- Two multisets in `OnePoint K` with the same number of elements agree if all elements of `K` have
the same multiplicities. -/
theorem eq_of_count_coe_eq [DecidableEq (OnePoint K)] (A B : Multiset (OnePoint K))
    (hcard : A.card = B.card) (h : ∀ t : K, A.count (t : OnePoint K) = B.count (t : OnePoint K)) :
    A = B := by
  have hf : A.filter (· ≠ OnePoint.infty) = B.filter (· ≠ OnePoint.infty) := by
    ext a
    rw [Multiset.count_filter, Multiset.count_filter]
    induction a using OnePoint.rec with
    | infty => simp
    | coe t => simp [h t]
  have hA := Multiset.filter_add_not (· ≠ OnePoint.infty) A
  have hB := Multiset.filter_add_not (· ≠ OnePoint.infty) B
  have hi : ∀ D : Multiset (OnePoint K), D.filter (fun a => ¬ a ≠ OnePoint.infty) =
      Multiset.replicate (D.card - (D.filter (· ≠ OnePoint.infty)).card) OnePoint.infty := by
    intro D
    refine Multiset.eq_replicate.2 ⟨?_, fun b hb => not_not.1 (Multiset.mem_filter.1 hb).2⟩
    have := congrArg Multiset.card (Multiset.filter_add_not (· ≠ OnePoint.infty) D)
    rw [Multiset.card_add] at this
    omega
  rw [← hA, ← hB, hi A, hi B, hf, hcard]

/-- The points of `P¹` defined by the pairs `(aᵢ, bᵢ)` are determined up to a permutation by the
product of the linear forms `aᵢ x + bᵢ y` up to a scalar. -/
theorem mk_eq_mk_of_formCoeff {n : ℕ} {v w : Fin n → Fin 2 → K} (hv : ∀ i, v i ≠ 0)
    (hw : ∀ i, w i ≠ 0) {c : K} (hc : c ≠ 0) (h : formCoeff v = c • formCoeff w) :
    SymmetricProduct.mk (fun i => Projectivization.mk K (v i) (hv i)) =
      SymmetricProduct.mk fun i => Projectivization.mk K (w i) (hw i) := by
  classical
  have hp : linearProduct Finset.univ v = C c * linearProduct Finset.univ w := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    rw [coeff_C_mul]
    by_cases hj : j < n + 1
    · exact congrFun h ⟨j, hj⟩
    · have hd : ∀ u : Fin n → Fin 2 → K, (linearProduct Finset.univ u).coeff j = 0 := fun u =>
        coeff_eq_zero_of_natDegree_lt ((natDegree_linearProduct_le _ _).trans_lt
          (by simpa using hj))
      rw [hd, hd, mul_zero]
  rw [SymmetricProduct.mk_eq_mk_iff_map_univ]
  refine Multiset.map_injective lineCoordinate.injective ?_
  rw [Multiset.map_map, Multiset.map_map]
  have hfin : ∀ t : K,
      (Finset.univ.val.map fun i => lineCoordinate (.mk K (v i) (hv i))).count (t : OnePoint K) =
        (Finset.univ.val.map fun i =>
          lineCoordinate (.mk K (w i) (hw i))).count (t : OnePoint K) := fun t => by
    rw [← count_roots_linearProduct _ hv, ← count_roots_linearProduct _ hw, hp, roots_C_mul _ hc]
  exact eq_of_count_coe_eq _ _ (by simp) hfin

/-- The map `(P¹)ⁿ → Pⁿ` which sends `([a₁, b₁], …, [aₙ, bₙ])` to the point `[c₀, …, cₙ]` defined
by the coefficients of `∏ (aᵢ x + bᵢ y) = ∑ cⱼ xⁿ⁻ʲ yʲ`. -/
noncomputable def binaryFormMap {n : ℕ} (q : Fin n → ℙ K (Fin 2 → K)) : ℙ K (Fin (n + 1) → K) :=
  .mk K (formCoeff fun i => (q i).rep) (formCoeff_ne_zero fun i => (q i).rep_ne_zero)

theorem binaryFormMap_mk {n : ℕ} (v : Fin n → Fin 2 → K) (hv : ∀ i, v i ≠ 0) :
    binaryFormMap (fun i => Projectivization.mk K (v i) (hv i)) =
      .mk K (formCoeff v) (formCoeff_ne_zero hv) := by
  choose c hc using fun i => Projectivization.exists_smul_eq_mk_rep K (v i) (hv i)
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨∏ i, (c i : K), ?_⟩
  rw [← formCoeff_smul]
  exact congrArg formCoeff (funext hc)

theorem binaryFormMap_eq_iff {n : ℕ} (p q : Fin n → ℙ K (Fin 2 → K)) :
    binaryFormMap p = binaryFormMap q ↔ SymmetricProduct.mk p = SymmetricProduct.mk q := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact formCoeff_ne_zero (fun i => (p i).rep_ne_zero) (by rw [← hc, zero_smul])
    have := mk_eq_mk_of_formCoeff (fun i => (p i).rep_ne_zero) (fun i => (q i).rep_ne_zero) hc0
      hc.symm
    simpa only [Projectivization.mk_rep] using this
  · intro h
    obtain ⟨σ, rfl⟩ := SymmetricProduct.mk_eq_mk_iff.1 h
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨1, ?_⟩
    rw [one_smul]
    refine funext fun j => congrArg (fun r : K[X] => r.coeff j) ?_
    exact (Equiv.prod_comp σ fun i => C ((q i).rep 0) + C ((q i).rep 1) * X).symm

/-- Over an algebraically closed field every nonzero binary form is a product of linear forms. -/
theorem binaryFormMap_surjective [IsAlgClosed K] {n : ℕ} :
    Function.Surjective (binaryFormMap : (Fin n → ℙ K (Fin 2 → K)) → ℙ K (Fin (n + 1) → K)) := by
  classical
  intro y
  induction y using Projectivization.ind with | h c hc =>
  let P : K[X] := ∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ)
  have hPc : ∀ j : Fin (n + 1), P.coeff j = c j := fun j => by
    simp [P, coeff_X_pow, Fin.val_inj]
  have hP0 : P ≠ 0 := fun h => hc (funext fun j => by rw [← hPc, h]; simp)
  have hPd : P.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)
  let S : Multiset (OnePoint K) := P.roots.map (fun r => ((-r : K) : OnePoint K)) +
    Multiset.replicate (n - P.roots.card) OnePoint.infty
  have hS : S.card = Fintype.card (Fin n) := by
    have := (card_roots' P).trans hPd
    simp only [S, Multiset.card_add, Multiset.card_map, Multiset.card_replicate, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ := Multiset.exists_map_univ_eq S hS
  let q : Fin n → ℙ K (Fin 2 → K) := fun i => lineCoordinate.symm (u i)
  have hq : ∀ i, lineCoordinate (.mk K (q i).rep (q i).rep_ne_zero) = u i := fun i => by
    rw [Projectivization.mk_rep, Equiv.apply_symm_apply]
  let R := linearProduct Finset.univ fun i => (q i).rep
  have hR0 : R ≠ 0 := linearProduct_ne_zero _ fun i => (q i).rep_ne_zero
  have hroots : R.roots = P.roots := by
    ext r
    have h1 := count_roots_linearProduct Finset.univ (fun i => (q i).rep_ne_zero) (-r)
    rw [neg_neg] at h1
    rw [h1]
    simp only [hq]
    rw [hu, Multiset.count_add, Multiset.count_replicate, ite_eq_right (OnePoint.infty_ne_coe _),
      add_zero]
    exact Multiset.count_map_eq_count' _ _
      (OnePoint.coe_injective.comp neg_injective) r
  have hsplit : ∀ T : K[X], T = C T.leadingCoeff * (T.roots.map fun a => X - C a).prod := fun T =>
    (IsAlgClosed.splits T).eq_prod_roots
  refine ⟨q, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    ⟨R.leadingCoeff / P.leadingCoeff, funext fun j => ?_⟩⟩
  have hRP : R = C (R.leadingCoeff / P.leadingCoeff) * P := by
    have h1 := hsplit R
    rw [hroots] at h1
    have h2 := congrArg (C (R.leadingCoeff / P.leadingCoeff) * ·) (hsplit P)
    simp only [← mul_assoc, ← C_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 hP0)] at h2
    exact h1.trans h2.symm
  exact ((congrArg (fun T : K[X] => T.coeff j) hRP).trans
    ((coeff_C_mul _).trans (congrArg _ (hPc j)))).symm

end BinaryForms

section BinaryFormTopology

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

theorem continuous_formCoeff {n : ℕ} :
    Continuous (formCoeff : (Fin n → Fin 2 → K) → Fin (n + 1) → K) := by
  classical
  have key : ∀ (s : Finset (Fin n)) (k : ℕ),
      Continuous fun v : Fin n → Fin 2 → K => (linearProduct s v).coeff k := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro k; simp only [linearProduct, Finset.prod_empty]; exact continuous_const
    | insert i s hi ih =>
      intro k
      have h : ∀ v : Fin n → Fin 2 → K, (linearProduct (insert i s) v).coeff k =
          ∑ x ∈ Finset.antidiagonal k,
            (C (v i 0) + C (v i 1) * X).coeff x.1 * (linearProduct s v).coeff x.2 := fun v => by
        rw [linearProduct, Finset.prod_insert hi, coeff_mul]; rfl
      simp only [h]
      refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ (ih _)
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      split_ifs <;> fun_prop
  exact continuous_pi fun j => key _ _

theorem continuous_binaryFormMap {n : ℕ} :
    Continuous (binaryFormMap : (Fin n → ℙ K (Fin 2 → K)) → ℙ K (Fin (n + 1) → K)) := by
  have hq : IsOpenQuotientMap fun (v : Fin n → {v : Fin 2 → K // v ≠ 0}) i =>
      Projectivization.mk' K (v i) :=
    .piMap fun _ => Projectivization.isOpenQuotientMap_mk'
  rw [hq.isQuotientMap.continuous_iff]
  have h : (binaryFormMap ∘ fun (v : Fin n → {v : Fin 2 → K // v ≠ 0}) i =>
      Projectivization.mk' K (v i)) = fun v => .mk K (formCoeff fun i => (v i).1)
        (formCoeff_ne_zero fun i => (v i).2) := funext fun v =>
    binaryFormMap_mk (fun i => (v i).1) fun i => (v i).2
  rw [h]
  exact Projectivization.continuous_mk (continuous_formCoeff.comp (by fun_prop)) _

variable (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)

/-- The symmetric product of the projective line over `ℝ` or `ℂ` is the space of the points
`[c₀, …, cₙ]` for which `∑ cⱼ xⁿ⁻ʲ yʲ` is a product of linear forms. -/
noncomputable def binaryFormHomeomorph :
    SymmetricProduct (Fin n) (ℙ 𝕜 (Fin 2 → 𝕜)) ≃ₜ
      range (binaryFormMap : (Fin n → ℙ 𝕜 (Fin 2 → 𝕜)) → ℙ 𝕜 (Fin (n + 1) → 𝕜)) :=
  SymmetricProduct.homeomorph (rangeFactorization binaryFormMap)
    continuous_binaryFormMap.rangeFactorization rangeFactorization_surjective fun p q =>
      Subtype.ext_iff.trans (binaryFormMap_eq_iff p q)

theorem binaryFormHomeomorph_mk (q : Fin n → ℙ 𝕜 (Fin 2 → 𝕜)) :
    (binaryFormHomeomorph 𝕜 n (SymmetricProduct.mk q) : ℙ 𝕜 (Fin (n + 1) → 𝕜)) =
      binaryFormMap q :=
  rfl

/-- **`SPⁿ(CP¹) ≅ CPⁿ`**, by the coefficients of the products of `n` linear forms. -/
noncomputable def symmetricProductComplexLine :
    SymmetricProduct (Fin n) (ℙ ℂ (Fin 2 → ℂ)) ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) :=
  SymmetricProduct.homeomorph binaryFormMap continuous_binaryFormMap binaryFormMap_surjective
    binaryFormMap_eq_iff

theorem symmetricProductComplexLine_mk (q : Fin n → ℙ ℂ (Fin 2 → ℂ)) :
    symmetricProductComplexLine n (SymmetricProduct.mk q) = binaryFormMap q :=
  rfl

/-- The complex projective line is the one-point compactification of `ℂ`: `t` corresponds to the
point `[t, 1]`, and `∞` to `[1, 0]`. -/
noncomputable def onePointHomeomorphComplexLine : OnePoint ℂ ≃ₜ ℙ ℂ (Fin 2 → ℂ) :=
  Continuous.homeoOfEquivCompactToT2 (f := OnePoint.equivProjectivization ℂ) <| by
    have hne : ∀ t : ℂ, (![t, 1] : Fin 2 → ℂ) ≠ 0 := fun t h => by simpa using congrFun h 1
    refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
    · have h0 : ∀ t : ℂ, (![1, t] : Fin 2 → ℂ) ≠ 0 := fun t h => by simpa using congrFun h 0
      have hc : Continuous fun t : ℂ => Projectivization.mk ℂ (![1, t] : Fin 2 → ℂ) (h0 t) :=
        Projectivization.continuous_mk (by fun_prop) _
      have h1 : Filter.Tendsto (fun t : ℂ => Projectivization.mk ℂ (![1, t⁻¹] : Fin 2 → ℂ) (h0 _))
          (Filter.coclosedCompact ℂ) (𝓝 (.mk ℂ (![1, 0] : Fin 2 → ℂ) (h0 0))) := by
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact (hc.tendsto 0).comp Filter.tendsto_inv₀_cobounded
      rw [OnePoint.equivProjectivization_apply_infinity]
      refine h1.congr' ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      filter_upwards [Metric.cobounded_eq_cocompact (α := ℂ) ▸
        (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
      rw [OnePoint.equivProjectivization_apply_coe]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t⁻¹, by
        funext j; fin_cases j
        · simpa using inv_mul_cancel₀ ht
        · simp⟩
    · simp only [OnePoint.equivProjectivization_apply_coe]
      exact Projectivization.continuous_mk (by fun_prop) hne

/-- The unit sphere `S²` of `ℝ³` is homeomorphic to the complex projective line. -/
noncomputable def sphereTwoHomeomorphComplexLine :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ ℙ ℂ (Fin 2 → ℂ) :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (by simp)).symm.trans onePointHomeomorphComplexLine

end BinaryFormTopology

end TopComb
