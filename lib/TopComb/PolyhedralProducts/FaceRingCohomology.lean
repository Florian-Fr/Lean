module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.Cohomology.LerayHirschCover
public import TopComb.Cohomology.Singular
public import TopComb.PolyhedralProducts.Basic

/-!
# The face ring as the cohomology ring of a polyhedral product

Let `X i`, `i ∈ ι`, be finitely many spaces with base points `b i`, and let `x i` be classes of
positive degrees in the cohomology of `X i` with coefficients in a commutative ring `K₀`. Suppose
that the polynomial ring `K₀[x i | i ∈ ι]` is the cohomology ring of the product `∏ X i`, with
`x i` the pullback of the class of `X i`. Then the restriction to the polyhedral product
`(X, b)^K` is surjective, and its kernel is the Stanley–Reisner ideal of `K`. So the cohomology ring
of `(X, b)^K` is the face ring `K₀[K]`.

The assumption on the base points is `IsContractionNhd`: there are an open set `W i` that contains
`b i` and a deformation of `X i` that preserves `W i` and `b i` and shrinks `W i` to `b i`.

## Main statements

* `ringPull`: the ring map of a continuous map in singular cohomology.
* `eq_zero_of_ringPull_eq_zero`: a consequence of the Mayer–Vietoris sequence.
* `restrictsToFaceRing`: the restriction to `(X, b)^K` is surjective, and a polynomial `p` lies in
  the kernel if and only if no monomial of `p` is supported on a face.
* `faceRingEquiv`: the isomorphism of the face ring with the cohomology ring of `(X, b)^K`.

## Proof

The spaces `(X, W)^K` are open in the product, and they are compatible with unions and intersections
of complexes. The statement holds for a simplex, because `(X, W)^σ` is a retract up to homotopy of
the product. The general case is an induction on the number of simplices that generate `K`, with the
Mayer–Vietoris sequence.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, 1991.
* V. M. Buchstaber, T. E. Panov, *Toric Topology*, 2015.
-/

@[expose] public section

open Set CategoryTheory TauCeti PreAbstractSimplicialComplex

namespace TopComb.PolyhedralProducts

/-! ### Ring maps in cohomology -/

section RingPull

variable (K₀ : Type) [CommRing K₀] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The ring map of a continuous map in singular cohomology. -/
noncomputable def ringPull (f : C(X, Y)) :
    CohomologyRing K₀ (TopCat.of Y) →ₐ[K₀] CohomologyRing K₀ (TopCat.of X) :=
  cohomologyRingMap (TopCat.ofHom f)

theorem ringPull_comp (g : C(Y, Z)) (f : C(X, Y)) (z : CohomologyRing K₀ (TopCat.of Z)) :
    ringPull K₀ (g.comp f) z = ringPull K₀ f (ringPull K₀ g z) :=
  cohomologyRingMap_comp (TopCat.ofHom f) (TopCat.ofHom g) z

theorem ringPull_id (z : CohomologyRing K₀ (TopCat.of X)) : ringPull K₀ (.id X) z = z :=
  cohomologyRingMap_id z

theorem ringPull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : ringPull K₀ f = ringPull K₀ g :=
  AlgHom.ext fun z => DFinsupp.ext fun n => by
    change cohomologyRingMap (TopCat.ofHom f) z n = cohomologyRingMap (TopCat.ofHom g) z n
    rw [cohomologyRingMap_apply, cohomologyRingMap_apply]
    exact congrArg (fun u => u.hom (z n)) (Postnikov.pull_homotopic h (ModuleCat.of K₀ K₀) n)

/-- A homotopy equivalence induces a bijection of cohomology rings. -/
theorem bijective_ringPull (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (ringPull K₀ e.toFun) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨ringPull K₀ e.invFun, fun z => ?_, fun z => ?_⟩
  · rw [← ringPull_comp, ringPull_homotopic K₀ e.right_inv, ringPull_id]
  · rw [← ringPull_comp, ringPull_homotopic K₀ e.left_inv, ringPull_id]

/-- A constant map is zero on the classes of positive degree. -/
theorem ringPull_const (y : Y) {n : ℕ} (hn : n ≠ 0) (a : CohomologyGroup K₀ (TopCat.of Y) n) :
    ringPull K₀ (.const X y) (cohomologyOf n a) = 0 := by
  have h : (ContinuousMap.const X y) =
      (ContinuousMap.const PUnit.{1} y).comp (ContinuousMap.const X PUnit.unit) := rfl
  have h₀ : ringPull K₀ (.const PUnit.{1} y) (cohomologyOf n a) = 0 := by
    refine (cohomologyRingMap_of (TopCat.ofHom (.const PUnit.{1} y)) n a).trans ?_
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace
      (ModuleCat.of K₀ K₀) K₀ (ModuleCat.of K₀ K₀) (TopCat.of PUnit.{1}) hn)
    rw [Subsingleton.elim (cohomologyMap (TopCat.ofHom (ContinuousMap.const PUnit.{1} y)) n a) 0,
      map_zero]
  rw [h, ringPull_comp, h₀, map_zero]

variable {K₀}

/-- **A consequence of the Mayer–Vietoris sequence.** Let `U` and `V` be an open cover of `Y`. If
the restriction from `V` to `U ∩ V` is surjective in cohomology, then a class of `Y` that
vanishes on `U` and on `V` is zero. -/
theorem eq_zero_of_ringPull_eq_zero {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hs : Function.Surjective (ringPull K₀
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))))
    {z : CohomologyRing K₀ (TopCat.of Y)} (h₁ : ringPull K₀ (ContinuousMap.subtypeVal U) z = 0)
    (h₂ : ringPull K₀ (ContinuousMap.subtypeVal V) z = 0) : z = 0 := by
  have h (n : ℕ) : baseToProd (Y := TopCat.of Y) (M := ModuleCat.of K₀ K₀) U V n (z n) = 0 := by
    refine Prod.ext ?_ ?_
    · exact (cohomologyRingMap_apply (TopCat.ofHom (ContinuousMap.subtypeVal U)) z n).symm.trans
        (congrArg (fun w : CohomologyRing K₀ (TopCat.of U) => w n) h₁)
    · exact (cohomologyRingMap_apply (TopCat.ofHom (ContinuousMap.subtypeVal V)) z n).symm.trans
        (congrArg (fun w : CohomologyRing K₀ (TopCat.of V) => w n) h₂)
  refine DFinsupp.ext fun n => ?_
  cases n with
  | zero =>
    exact injective_baseToProd_zero (Y := TopCat.of Y) (M := ModuleCat.of K₀ K₀) hU hV hUV
      ((h 0).trans (map_zero _).symm)
  | succ n =>
    obtain ⟨y, hy⟩ := (exact_δ_baseToProd (Y := TopCat.of Y) (M := ModuleCat.of K₀ K₀) hU hV hUV n
      (z (n + 1))).mp (h (n + 1))
    obtain ⟨w, hw⟩ := hs (cohomologyOf n y)
    have hw' : cohomologyMap (K := K₀) (TopCat.ofHom (ContinuousMap.inclusion
        (inter_subset_right : U ∩ V ⊆ V))) n (w n) = y :=
      (cohomologyRingMap_apply _ w n).symm.trans
        ((congrArg (fun w : CohomologyRing K₀ (TopCat.of ↥(U ∩ V)) => w n) hw).trans
          (DirectSum.of_eq_same _ _))
    have h₃ := (exact_baseFromProd_δ (Y := TopCat.of Y) (M := ModuleCat.of K₀ K₀) hU hV hUV n
      y).mpr ⟨(0, -w n), by
        refine (LinearMap.coprod_apply _ _ _).trans ?_
        rw [map_zero, zero_add, map_neg]
        exact (neg_neg _).trans hw'⟩
    exact hy.symm.trans h₃

end RingPull

/-! ### Setting variables to zero -/

section Algebra

variable {ι : Type*} [DecidableEq ι] {K₀ : Type*} [CommRing K₀]

/-- The endomorphism of the polynomial ring that maps the variables outside `σ` to zero. -/
noncomputable def killOutside (K₀ : Type*) [CommRing K₀] (σ : Finset ι) :
    MvPolynomial ι K₀ →ₐ[K₀] MvPolynomial ι K₀ :=
  MvPolynomial.aeval fun i => if i ∈ σ then MvPolynomial.X i else 0

theorem killOutside_monomial (σ : Finset ι) (m : ι →₀ ℕ) (a : K₀) :
    killOutside K₀ σ (MvPolynomial.monomial m a) =
      if m.support ⊆ σ then MvPolynomial.monomial m a else 0 := by
  rw [killOutside, MvPolynomial.aeval_monomial]
  split_ifs with h
  · rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => by simp only [h hi, ite_true])
  · obtain ⟨i, hi, hiσ⟩ := Finset.not_subset.mp h
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_)
    simp only [hiσ, ite_false]
    exact zero_pow (Finsupp.mem_support_iff.mp hi)

theorem coeff_killOutside (σ : Finset ι) (p : MvPolynomial ι K₀) (m : ι →₀ ℕ) :
    (killOutside K₀ σ p).coeff m = if m.support ⊆ σ then p.coeff m else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [killOutside_monomial, MvPolynomial.coeff_monomial]
    by_cases h : n = m
    · subst h
      by_cases hn : n.support ⊆ σ <;> simp [hn]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, h]
  | add p q hp hq =>
    have h (r s : MvPolynomial ι K₀) : (r + s).coeff m = r.coeff m + s.coeff m := rfl
    rw [map_add, h, hp, hq, h]
    split_ifs <;> simp

theorem killOutside_eq_zero_iff (σ : Finset ι) (p : MvPolynomial ι K₀) :
    killOutside K₀ σ p = 0 ↔ ∀ m : ι →₀ ℕ, m.support ⊆ σ → p.coeff m = 0 := by
  constructor
  · intro h m hm
    have := coeff_killOutside σ p m
    rw [h, ite_eq_left hm] at this
    exact this.symm
  · intro h
    ext m
    rw [coeff_killOutside]
    split_ifs with hm
    · exact h m hm
    · rfl

open Classical in
/-- A polynomial without the monomials that are supported on one of the sets `τ ∩ σ`, `τ ∈ T`, is
the sum of a polynomial without the monomials supported on sets of `T` and one without the
monomials supported on `σ`. -/
theorem exists_sub_of_coeff_eq_zero {T : Set (Finset ι)} {σ : Finset ι} {q : MvPolynomial ι K₀}
    (h : ∀ τ ∈ T, ∀ m : ι →₀ ℕ, m.support ⊆ τ ∩ σ → q.coeff m = 0) :
    ∃ u : MvPolynomial ι K₀, (∀ τ ∈ T, ∀ m : ι →₀ ℕ, m.support ⊆ τ → u.coeff m = 0) ∧
      ∀ m : ι →₀ ℕ, m.support ⊆ σ → (q - u).coeff m = 0 := by
  let u : MvPolynomial ι K₀ := ∑ n ∈ q.support with ∀ τ ∈ T, ¬ n.support ⊆ τ,
    MvPolynomial.monomial n (q.coeff n)
  have hu (m : ι →₀ ℕ) : u.coeff m = if ∀ τ ∈ T, ¬ m.support ⊆ τ then q.coeff m else 0 := by
    simp only [u, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_filter, MvPolynomial.mem_support_iff]
    by_cases h₁ : q.coeff m = 0
    · simp [h₁]
    · simp [h₁]
  refine ⟨u, fun τ hτ m hm => ?_, fun m hm => ?_⟩
  · rw [hu, ite_eq_right fun h' => h' τ hτ hm]
  · rw [MvPolynomial.coeff_sub, hu]
    split_ifs with h'
    · exact sub_self _
    · push Not at h'
      obtain ⟨τ, hτ, hm'⟩ := h'
      rw [h τ hτ m (Finset.subset_inter hm' hm), sub_zero]

end Algebra

/-! ### Neighbourhoods that contract to the base point -/

/-- The open set `W` contains `b`, and there is a deformation of the space that preserves `W` and
`b` and ends with a map that carries `W` to `b`. -/
def IsContractionNhd {X : Type*} [TopologicalSpace X] (W : Set X) (b : X) : Prop :=
  IsOpen W ∧ b ∈ W ∧ ∃ g : C(X, X), MapsTo g W {b} ∧
    g.HomotopicWith (.id X) fun u => MapsTo u W W ∧ u b = b

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  {K₀ : Type} [CommRing K₀] {b : ∀ i, X i} {W : ∀ i, Set (X i)}

/-- The cohomology classes on the product restrict along `j` to the quotient of the polynomial ring
by the monomials that are not supported on a set of `T`. -/
def RestrictsToFaceRing (φ : MvPolynomial ι K₀ →ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i)))
    (T : Set (Finset ι)) {Z : Type} [TopologicalSpace Z] (j : C(Z, ∀ i, X i)) : Prop :=
  Function.Surjective (fun p => ringPull K₀ j (φ p)) ∧
    ∀ p, ringPull K₀ j (φ p) = 0 ↔ ∀ τ ∈ T, ∀ m : ι →₀ ℕ, m.support ⊆ τ → p.coeff m = 0

omit [Fintype ι] [DecidableEq ι] in
theorem RestrictsToFaceRing.comp
    {φ : MvPolynomial ι K₀ →ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))} {T : Set (Finset ι)}
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {j : C(Z, ∀ i, X i)}
    (h : RestrictsToFaceRing φ T j) (e : ContinuousMap.HomotopyEquiv Z' Z) :
    RestrictsToFaceRing φ T (j.comp e.toFun) := by
  have he := bijective_ringPull K₀ e
  refine ⟨fun z => ?_, fun p => ?_⟩
  · obtain ⟨y, rfl⟩ := he.2 z
    obtain ⟨p, rfl⟩ := h.1 y
    exact ⟨p, ringPull_comp K₀ _ _ _⟩
  · rw [ringPull_comp, ← h.2 p]
    exact ⟨fun h' => he.1 (h'.trans (map_zero _).symm), fun h' => by rw [h', map_zero]⟩

/-- The points of the product whose coordinates outside a set of `T` lie in `W`. -/
def generatedSet (W : ∀ i, Set (X i)) (T : Set (Finset ι)) : Set (∀ i, X i) :=
  {x | ∃ τ ∈ T, ∀ i ∉ τ, x i ∈ W i}

omit [DecidableEq ι] in
theorem isOpen_generatedSet (hW : ∀ i, IsOpen (W i)) (T : Set (Finset ι)) :
    IsOpen (generatedSet W T) := by
  have : generatedSet W T = ⋃ τ ∈ T, {x | ∀ i ∉ τ, x i ∈ W i} := by
    ext x
    simp [generatedSet]
  rw [this]
  refine isOpen_biUnion fun τ _ => ?_
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    (hW i).preimage (continuous_apply i)

omit [Fintype ι] in
/-- The subspace of a simplex is a retract of the product up to homotopy. -/
theorem restrictsToFaceRing_singleton (hW : ∀ i, IsContractionNhd (W i) (b i))
    (φ : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))) {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (x : ∀ i, CohomologyGroup K₀ (TopCat.of (X i)) (d i))
    (hφ : ∀ i, φ (MvPolynomial.X i) = ringPull K₀ (ContinuousMap.eval i) (cohomologyOf (d i) (x i)))
    (σ : Finset ι) : RestrictsToFaceRing φ.toAlgHom {σ}
      (ContinuousMap.subtypeVal (generatedSet W {σ})) := by
  choose g hg H using fun i => (hW i).2.2
  replace H := fun i => (H i).some
  let j : C(generatedSet W {σ}, ∀ i, X i) := ContinuousMap.subtypeVal _
  let r : C(∀ i, X i, generatedSet W {σ}) :=
    ⟨fun y => ⟨fun i => if i ∈ σ then y i else b i, σ, rfl, fun i hi => by
        simp only [hi, ite_false]; exact (hW i).2.1⟩,
      Continuous.subtype_mk (continuous_pi fun i => by
        by_cases hi : i ∈ σ
        · simp only [hi, ite_true]
          exact continuous_apply i
        · simp only [hi, ite_false]
          exact continuous_const) _⟩
  have hmem (t : unitInterval) (y : generatedSet W {σ}) :
      (fun i => if i ∈ σ then y.1 i else H i (t, y.1 i)) ∈ generatedSet W {σ} := by
    obtain ⟨τ, rfl, hy⟩ := y.2
    refine ⟨τ, rfl, fun i hi => ?_⟩
    simp only [hi, ite_false]
    exact ((H i).prop t).1 (hy i hi)
  have h₁ : (r.comp j).Homotopic (.id _) := by
    refine ⟨⟨⟨fun p => ⟨_, hmem p.1 p.2⟩, Continuous.subtype_mk (continuous_pi fun i => ?_) _⟩,
      fun y => Subtype.ext (funext fun i => ?_), fun y => Subtype.ext (funext fun i => ?_)⟩⟩
    · have hc : Continuous fun p : unitInterval × generatedSet W {σ} => p.2.1 i :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      by_cases hi : i ∈ σ
      · simp only [hi, ite_true]
        exact hc
      · simp only [hi, ite_false]
        exact (H i).continuous.comp (continuous_fst.prodMk hc)
    · change (if i ∈ σ then y.1 i else H i (0, y.1 i)) = if i ∈ σ then y.1 i else b i
      split_ifs with hi
      · rfl
      · obtain ⟨τ, rfl, hy⟩ := y.2
        rw [(H i).apply_zero]
        exact hg i (hy i hi)
    · change (if i ∈ σ then y.1 i else H i (1, y.1 i)) = y.1 i
      split_ifs with hi
      · rfl
      · rw [(H i).apply_one]
        rfl
  have h₂ (z : CohomologyRing K₀ (TopCat.of (generatedSet W {σ}))) :
      ringPull K₀ j (ringPull K₀ r z) = z := by
    rw [← ringPull_comp, ringPull_homotopic K₀ h₁, ringPull_id]
  have h₃ (p : MvPolynomial ι K₀) : ringPull K₀ (j.comp r) (φ p) = φ (killOutside K₀ σ p) := by
    have : ((ringPull K₀ (j.comp r)).comp φ.toAlgHom) = φ.toAlgHom.comp (killOutside K₀ σ) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      change ringPull K₀ (j.comp r) (φ (MvPolynomial.X i)) = φ (killOutside K₀ σ (MvPolynomial.X i))
      rw [hφ, ← ringPull_comp, killOutside, MvPolynomial.aeval_X]
      by_cases hi : i ∈ σ
      · have h : (ContinuousMap.eval i).comp (j.comp r) =
            (ContinuousMap.eval i : C(∀ i, X i, X i)) := ContinuousMap.ext fun y => ite_eq_left hi
        rw [h, ite_eq_left hi, hφ]
      · have h : (ContinuousMap.eval i).comp (j.comp r) = .const _ (b i) :=
          ContinuousMap.ext fun y => ite_eq_right hi
        rw [h, ite_eq_right hi, map_zero, ringPull_const K₀ _ (hd i)]
    exact DFunLike.congr_fun this p
  refine ⟨fun z => ⟨φ.symm (ringPull K₀ r z), ?_⟩, fun p => ?_⟩
  · change ringPull K₀ j (φ (φ.symm _)) = z
    rw [AlgEquiv.apply_symm_apply, h₂]
  · change ringPull K₀ j (φ p) = 0 ↔ _
    rw [forall_mem_singleton, ← killOutside_eq_zero_iff, ← map_eq_zero_iff φ φ.injective, ← h₃,
      ringPull_comp]
    exact ⟨fun h => by rw [h, map_zero], fun h => by rw [← h₂ (ringPull K₀ j (φ p)), h, map_zero]⟩

/-- **The restriction to the open polyhedral products.** -/
theorem restrictsToFaceRing_generatedSet (hW : ∀ i, IsContractionNhd (W i) (b i))
    (φ : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))) {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (x : ∀ i, CohomologyGroup K₀ (TopCat.of (X i)) (d i))
    (hφ : ∀ i, φ (MvPolynomial.X i) = ringPull K₀ (ContinuousMap.eval i) (cohomologyOf (d i) (x i)))
    (n : ℕ) : ∀ T : Finset (Finset ι), T.Nonempty → T.card ≤ n →
      RestrictsToFaceRing φ.toAlgHom (T : Set (Finset ι))
        (ContinuousMap.subtypeVal (generatedSet W (T : Set (Finset ι)))) := by
  induction n with
  | zero => exact fun T hT h => absurd (Finset.card_pos.mpr hT) (by omega)
  | succ n ih =>
    intro T hT hn
    obtain ⟨σ, hσ⟩ := hT
    rcases (T.erase σ).eq_empty_or_nonempty with h₀ | h₀
    · obtain rfl : T = {σ} := by rw [← Finset.insert_erase hσ, h₀]; rfl
      rw [Finset.coe_singleton]
      exact restrictsToFaceRing_singleton hW φ hd x hφ σ
    have hc := Finset.card_erase_of_mem hσ
    have hc' := Finset.card_pos.mpr ⟨σ, hσ⟩
    -- the three sets
    let S := T.erase σ
    have hS' : S.card ≤ n := by change (T.erase σ).card ≤ n; omega
    have hS := ih S h₀ hS'
    have hR := ih (S.image (· ∩ σ)) (h₀.image _) (Finset.card_image_le.trans hS')
    have hV := restrictsToFaceRing_singleton hW φ hd x hφ σ
    let Y := generatedSet W (T : Set (Finset ι))
    let U : Set Y := {y | y.1 ∈ generatedSet W (S : Set (Finset ι))}
    let V : Set Y := {y | y.1 ∈ generatedSet W {σ}}
    have hT' {τ : Finset ι} : τ ∈ T ↔ τ ∈ S ∨ τ = σ := by
      by_cases h : τ = σ
      · simp [S, h, hσ]
      · simp [S, h]
    have sU : generatedSet W (S : Set (Finset ι)) ⊆ Y :=
      fun y ⟨τ, hτ, h⟩ => ⟨τ, hT'.mpr (.inl hτ), h⟩
    have sV : generatedSet W {σ} ⊆ Y := by
      rintro y ⟨τ, rfl, h⟩
      exact ⟨τ, hσ, h⟩
    have sR : generatedSet W (S.image (· ∩ σ) : Finset (Finset ι)) =
        generatedSet W (S : Set (Finset ι)) ∩ generatedSet W {σ} := by
      ext y
      constructor
      · rintro ⟨_, hτ, h⟩
        obtain ⟨τ, hτ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hτ)
        exact ⟨⟨τ, hτ', fun i hi => h i fun h' => hi (Finset.mem_inter.mp h').1⟩,
          ⟨σ, rfl, fun i hi => h i fun h' => hi (Finset.mem_inter.mp h').2⟩⟩
      · rintro ⟨⟨τ, hτ, h⟩, ⟨_, rfl, h'⟩⟩
        refine ⟨τ ∩ _, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hτ), fun i hi => ?_⟩
        by_cases hi' : i ∈ τ
        · exact h' i fun h'' => hi (Finset.mem_inter.mpr ⟨hi', h''⟩)
        · exact h i hi'
    have hU : IsOpen U :=
      (isOpen_generatedSet (fun i => (hW i).1) _).preimage continuous_subtype_val
    have hV' : IsOpen V :=
      (isOpen_generatedSet (fun i => (hW i).1) _).preimage continuous_subtype_val
    have hUV : U ∪ V = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨τ, hτ, h⟩ := y.2
      rcases hT'.mp hτ with h' | rfl
      · exact .inl ⟨τ, h', h⟩
      · exact .inr ⟨τ, rfl, h⟩
    let j : C(Y, ∀ i, X i) := ContinuousMap.subtypeVal _
    -- the restrictions to the members of the cover
    let eU : U ≃ₜ generatedSet W (S : Set (Finset ι)) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, sU y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eV : V ≃ₜ generatedSet W {σ} :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, sV y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eR : ↥(U ∩ V) ≃ₜ generatedSet W (S.image (· ∩ σ) : Finset (Finset ι)) :=
      { toFun := fun y => ⟨y.1.1, sR.ge ⟨y.2.1, y.2.2⟩⟩
        invFun := fun y => ⟨⟨y.1, sU (sR.le y.2).1⟩, (sR.le y.2).1, (sR.le y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have rU : RestrictsToFaceRing φ.toAlgHom S (j.comp (ContinuousMap.subtypeVal U)) :=
      hS.comp eU.toHomotopyEquiv
    have rV : RestrictsToFaceRing φ.toAlgHom {σ} (j.comp (ContinuousMap.subtypeVal V)) :=
      hV.comp eV.toHomotopyEquiv
    have rR : RestrictsToFaceRing φ.toAlgHom (S.image (· ∩ σ) : Finset (Finset ι))
        ((j.comp (ContinuousMap.subtypeVal U)).comp (ContinuousMap.inclusion inter_subset_left)) :=
      hR.comp eR.toHomotopyEquiv
    have hj : (j.comp (ContinuousMap.subtypeVal U)).comp
        (ContinuousMap.inclusion inter_subset_left) =
        (j.comp (ContinuousMap.subtypeVal V)).comp
          (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) := rfl
    have hs : Function.Surjective (ringPull K₀
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))) := fun z => by
      obtain ⟨p, hp⟩ := rR.1 z
      refine ⟨ringPull K₀ (j.comp (ContinuousMap.subtypeVal V)) (φ.toAlgHom p), ?_⟩
      rw [← ringPull_comp, ← hj]
      exact hp
    have key {z : CohomologyRing K₀ (TopCat.of Y)}
        (h₁ : ringPull K₀ (ContinuousMap.subtypeVal U) z = 0)
        (h₂ : ringPull K₀ (ContinuousMap.subtypeVal V) z = 0) : z = 0 :=
      eq_zero_of_ringPull_eq_zero hU hV' hUV hs h₁ h₂
    refine ⟨fun z => ?_, fun p => ⟨fun h τ hτ => ?_, fun h => ?_⟩⟩
    · obtain ⟨p, hp⟩ := rU.1 (ringPull K₀ (ContinuousMap.subtypeVal U) z)
      obtain ⟨q, hq⟩ := rV.1 (ringPull K₀ (ContinuousMap.subtypeVal V) z)
      have e₁ : ringPull K₀ ((j.comp (ContinuousMap.subtypeVal U)).comp
          (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))) (φ.toAlgHom p) = ringPull K₀
            ((ContinuousMap.subtypeVal U).comp
              (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))) z :=
        (ringPull_comp K₀ _ _ _).trans ((congrArg _ hp).trans (ringPull_comp K₀ _ _ _).symm)
      have e₂ : ringPull K₀ ((j.comp (ContinuousMap.subtypeVal V)).comp
          (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))) (φ.toAlgHom q) = ringPull K₀
            ((ContinuousMap.subtypeVal V).comp
              (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))) z :=
        (ringPull_comp K₀ _ _ _).trans ((congrArg _ hq).trans (ringPull_comp K₀ _ _ _).symm)
      have hpq := (rR.2 (p - q)).mp (by
        rw [map_sub, map_sub, sub_eq_zero]
        exact e₁.trans e₂.symm)
      obtain ⟨u, hu₁, hu₂⟩ := exists_sub_of_coeff_eq_zero (T := (S : Set (Finset ι))) (σ := σ)
        (q := p - q) fun τ hτ m hm => hpq _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hτ)) m hm
      have h₁ := (rU.2 u).mpr hu₁
      have h₂ := (rV.2 (p - q - u)).mpr (by rw [forall_mem_singleton]; exact hu₂)
      refine ⟨p - u, sub_eq_zero.mp (key ?_ ?_)⟩
      · rw [map_sub, ← ringPull_comp, map_sub, map_sub, h₁, sub_zero, sub_eq_zero]
        exact hp
      · rw [map_sub, ← ringPull_comp, sub_eq_zero, ← hq, ← sub_eq_zero, ← map_sub, ← map_sub]
        rw [show p - u - q = p - q - u by ring]
        exact h₂
    · rcases hT'.mp hτ with h' | rfl
      · exact (rU.2 p).mp (by rw [ringPull_comp]; exact (congrArg _ h).trans (map_zero _)) τ h'
      · exact (rV.2 p).mp (by rw [ringPull_comp]; exact (congrArg _ h).trans (map_zero _)) _ rfl
    · refine key ?_ ?_
      · rw [← ringPull_comp]
        exact (rU.2 p).mpr fun τ hτ => h τ (hT'.mpr (.inl hτ))
      · rw [← ringPull_comp]
        exact (rV.2 p).mpr (by rw [forall_mem_singleton]; exact h σ hσ)

/-- **The restriction to the polyhedral product `(X, b)^K`** is surjective in cohomology, and the
kernel consists of the polynomials without a monomial that is supported on a face of `K`. -/
theorem restrictsToFaceRing (K : PreAbstractSimplicialComplex ι)
    (hW : ∀ i, IsContractionNhd (W i) (b i))
    (φ : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))) {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (x : ∀ i, CohomologyGroup K₀ (TopCat.of (X i)) (d i))
    (hφ : ∀ i, φ (MvPolynomial.X i) =
      ringPull K₀ (ContinuousMap.eval i) (cohomologyOf (d i) (x i))) :
    RestrictsToFaceRing φ.toAlgHom (augFaces K)
      (ContinuousMap.subtypeVal (polyhedralProduct K fun i => {b i})) := by
  classical
  choose g hg H using fun i => (hW i).2.2
  let T : Finset (Finset ι) := (Set.toFinite (augFaces K)).toFinset
  have hT : (T : Set (Finset ι)) = augFaces K := Set.Finite.coe_toFinset _
  have h := restrictsToFaceRing_generatedSet hW φ hd x hφ T.card T
    ⟨∅, (Set.Finite.mem_toFinset _).mpr (.inl rfl)⟩ le_rfl
  rw [hT] at h
  let e : ContinuousMap.HomotopyEquiv (polyhedralProduct K fun i => {b i})
      (polyhedralProduct K W) :=
    homotopyEquivOfPairs (K := K) (f := fun i => .id (X i)) (g := g)
      (fun i => by rintro _ rfl; exact (hW i).2.1) hg
      (fun i => ⟨⟨(H i).some.toHomotopy, fun t => by
        rintro _ rfl; exact ((H i).some.prop t).2⟩⟩)
      fun i => ⟨⟨(H i).some.toHomotopy, fun t => ((H i).some.prop t).1⟩⟩
  exact h.comp e

/-- **The cohomology ring of `(X, b)^K` is the face ring of `K`.** -/
noncomputable def faceRingEquiv (K : PreAbstractSimplicialComplex ι)
    (hW : ∀ i, IsContractionNhd (W i) (b i))
    (φ : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))) {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (x : ∀ i, CohomologyGroup K₀ (TopCat.of (X i)) (d i))
    (hφ : ∀ i, φ (MvPolynomial.X i) =
      ringPull K₀ (ContinuousMap.eval i) (cohomologyOf (d i) (x i))) :
    K.StanleyReisnerRing K₀ ≃ₐ[K₀]
      CohomologyRing K₀ (TopCat.of (polyhedralProduct K fun i => {b i})) :=
  have h := restrictsToFaceRing K hW φ hd x hφ
  let ψ := (ringPull K₀ (ContinuousMap.subtypeVal
    (polyhedralProduct K fun i => {b i}))).comp φ.toAlgHom
  (Ideal.quotientEquivAlgOfEq K₀
    (I := MvPolynomial.stanleyReisnerIdeal K₀ K.faceIdeal) (J := RingHom.ker ψ) (by
    ext p
    rw [MvPolynomial.mem_stanleyReisnerIdeal_iff, RingHom.mem_ker]
    refine Iff.trans ?_ (h.2 p).symm
    constructor
    · intro h' τ hτ m hm
      by_contra hne
      exact h' m (MvPolynomial.mem_support_iff.mpr hne)
        (coe_mem_faceIdeal_iff.mpr (augFaces_down τ hτ _ hm))
    · exact fun h' m hm hF => MvPolynomial.mem_support_iff.mp hm
        (h' m.support (coe_mem_faceIdeal_iff.mp hF) m subset_rfl))).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := ψ) h.1)

/-- The isomorphism maps the variable `i` to the restriction of the pullback of the class `x i`. -/
theorem faceRingEquiv_X (K : PreAbstractSimplicialComplex ι)
    (hW : ∀ i, IsContractionNhd (W i) (b i))
    (φ : MvPolynomial ι K₀ ≃ₐ[K₀] CohomologyRing K₀ (TopCat.of (∀ i, X i))) {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (x : ∀ i, CohomologyGroup K₀ (TopCat.of (X i)) (d i))
    (hφ : ∀ i, φ (MvPolynomial.X i) =
      ringPull K₀ (ContinuousMap.eval i) (cohomologyOf (d i) (x i))) (i : ι) :
    faceRingEquiv K hW φ hd x hφ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      ringPull K₀ ((ContinuousMap.eval i).comp (ContinuousMap.subtypeVal
        (polyhedralProduct K fun i => {b i}))) (cohomologyOf (d i) (x i)) := by
  rw [ringPull_comp, ← hφ]
  rfl

end Main

end TopComb.PolyhedralProducts
