module

public import TopComb.FaceRingLocalCohomology.Depth
public import TopComb.FaceRingLocalCohomology.LaurentCoefficients
public import Mathlib.Algebra.DirectSum.Module

/-!
# Hochster's formula for the local cohomology of a face ring

Let `K` be a simplicial complex on a finite set `ι` of vertices, `k` a field and `S` the polynomial
ring in the vertices. The Čech complex of the face ring `k[K]` for the variables of `S` computes the
local cohomology of `k[K]` with support in the ideal of the variables. It is graded by `ℤ^ι`, and
M. Hochster determined the parts: the part of degree `-b` for `b ∈ ℕ^ι` is the reduced cohomology of
the link of the support of `b`, in the degree `i - |supp b| - 1`, and the parts of all other degrees
vanish.

* `TopComb.FaceRingLocalCohomology.laurentCochain`: the cochain on the link of the negative support
  of `a ∈ ℤ^ι` that consists of the coefficients of `x^a` in a Čech cochain;
  `TopComb.FaceRingLocalCohomology.laurentCochain_cechDiff`: the differential of the Čech complex
  becomes the simplicial coboundary.
* `TopComb.FaceRingLocalCohomology.cechCohomologyEquiv`: **Hochster's formula**: the Čech cohomology
  in degree `i` is the direct sum over `b ∈ ℕ^ι` with `|supp b| ≤ i` of the dual spaces of the
  reduced homology of `link (supp b)` on the chains with `i - |supp b|` vertices.
* `TopComb.FaceRingLocalCohomology.cechCohomologyEquiv_apply`: the component in `b` depends only on
  the coefficients of the monomial `x^{-b}`.
* `TopComb.FaceRingLocalCohomology.subsingleton_cechCohomology_iff_acyc`: the vanishing in one
  degree.

## References

* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, in: Ring Theory II,
  Dekker, 1977, 171–223; see R. P. Stanley, *Combinatorics and commutative algebra*, chapter II.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing

namespace TopComb.FaceRingLocalCohomology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-! ### Čech cochains in one degree -/

theorem laurentFace_union_iff {a : ι → ℤ} {ρ : Finset ι} (h : Disjoint ρ (negSupport a)) :
    LaurentFace K (negSupport a ∪ ρ) a ↔ ρ ∈ linkFaces K (negSupport a) (posSupport a) := by
  rw [LaurentFace, and_iff_right subset_union_left, union_comm (negSupport a)]
  exact (and_iff_right h).symm

theorem LaurentFace.sdiff_mem {τ : Finset ι} {a : ι → ℤ} (h : LaurentFace K τ a) :
    τ \ negSupport a ∈ linkFaces K (negSupport a) (posSupport a) := by
  rw [← laurentFace_union_iff sdiff_disjoint, union_sdiff_of_subset h.1]
  exact h

/-- The cochain on the link of the negative support `G` of `a` that consists of the coefficients of
the Laurent monomial `x^a` in the Čech cochain `f`: up to a sign, its value at `ρ` is the
coefficient in `f(G ∪ ρ)`. -/
def laurentCochain (f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ)
    (a : ι → ℤ) (ρ : Finset ι) : k :=
  coSign k (negSupport a) ρ * laurentCoeff K (negSupport a ∪ ρ) a (f (negSupport a ∪ ρ))

/-- The differential of the Čech complex is the simplicial coboundary in the part of `x^a`. -/
theorem laurentCochain_cechDiff
    (f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) {a : ι → ℤ}
    {ρ : Finset ι} (hρ : ρ ∈ linkFaces K (negSupport a) (posSupport a)) :
    laurentCochain (cechDiff X _ f) a ρ = cobdry k k k (laurentCochain f a) ρ := by
  have hdis : Disjoint ρ (negSupport a) := hρ.1
  rw [laurentCochain, laurentCoeff_cechDiff f ((laurentFace_union_iff hdis).mpr hρ), cobdry_apply,
    union_sdiff_cancel_left hdis.symm, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h1 : (negSupport a ∪ ρ).erase v = negSupport a ∪ ρ.erase v := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdis hv)]
  have h2 : sgn k (negSupport a ∪ ρ) v = sgn k ρ v * shiftSign k (negSupport a) v := by
    rw [union_comm, sgn_union hdis]
  have h3 : coSign k (negSupport a) ρ =
      shiftSign k (negSupport a) v * coSign k (negSupport a) (ρ.erase v) :=
    (mul_prod_erase ρ _ hv).symm
  rw [laurentCochain, h1, h2, h3, smul_eq_mul]
  linear_combination (coSign k (negSupport a) (ρ.erase v) * sgn k ρ v * laurentCoeff K
    (negSupport a ∪ ρ.erase v) a (f (negSupport a ∪ ρ.erase v))) *
      shiftSign_sq (k := k) (negSupport a) v

theorem laurentCochain_injective
    {f g : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ} {τ : Finset ι}
    (h : ∀ a, LaurentFace K τ a →
      laurentCochain f a (τ \ negSupport a) = laurentCochain g a (τ \ negSupport a)) :
    f τ = g τ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_laurentCoeff fun a ha => ?_
  have h1 := congrArg (coSign k (negSupport a) (τ \ negSupport a) * ·) (h a ha)
  simp only [laurentCochain, ← mul_assoc, coSign_mul_self, one_mul] at h1
  rw [union_sdiff_of_subset ha.1] at h1
  rw [map_sub, h1, sub_self]

theorem finite_laurentCochain_ne_zero
    (f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ) :
    {a | laurentCochain f a ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun τ => finite_support_laurentCoeff (f τ)).subset fun a ha => ?_
  obtain ⟨ρ, hρ⟩ := Function.ne_iff.mp ha
  exact Set.mem_iUnion.mpr ⟨negSupport a ∪ ρ, right_ne_zero_of_mul hρ⟩

/-- Čech cochains with prescribed parts. -/
theorem exists_cechCochain (j : ℕ) (c : (ι → ℤ) → Finset ι → k) (hc : {a | c a ≠ 0}.Finite) :
    ∃ f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ,
      (∀ τ, τ.card ≠ j → f τ = 0) ∧ ∀ a, ∀ ρ ∈ linkFaces K (negSupport a) (posSupport a),
        ρ.card + (negSupport a).card = j → laurentCochain f a ρ = c a ρ := by
  have h : ∀ τ : Finset ι, ∃ y : CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ,
      (τ.card ≠ j → y = 0) ∧ (τ.card = j → ∀ a, LaurentFace K τ a → laurentCoeff K τ a y =
        coSign k (negSupport a) (τ \ negSupport a) * c a (τ \ negSupport a)) := by
    intro τ
    by_cases hτ : τ.card = j
    · obtain ⟨y, hy⟩ := exists_laurentCoeff_eq (K := K) τ (fun a =>
        coSign k (negSupport a) (τ \ negSupport a) * c a (τ \ negSupport a))
        (hc.subset fun a ha h0 => ha (by simp only [h0, Pi.zero_apply, mul_zero]))
      exact ⟨y, fun h => absurd hτ h, fun _ => hy⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hτ⟩
  choose f hf0 hf using h
  refine ⟨f, hf0, fun a ρ hρ hj => ?_⟩
  have hdis : Disjoint ρ (negSupport a) := hρ.1
  rw [laurentCochain, hf _ (by rw [card_union_of_disjoint hdis.symm]; omega) a
    ((laurentFace_union_iff hdis).mpr hρ), union_sdiff_cancel_left hdis.symm, ← mul_assoc,
    coSign_mul_self, one_mul]

/-- A Čech cocycle is a coboundary if its parts are coboundaries. -/
theorem mem_cechCoboundaries_of_forall {i : ℕ}
    {f : ∀ τ, CechModule (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) τ}
    (hf : f ∈ cechCocycles X (K.StanleyReisnerRing k) i)
    (h : ∀ a, (negSupport a).card ≤ i → ∃ b : Finset ι → k,
      ∀ ρ ∈ linkFaces K (negSupport a) (posSupport a), ρ.card = i - (negSupport a).card →
        laurentCochain f a ρ = cobdry k k k b ρ) :
    f ∈ cechCoboundaries X (K.StanleyReisnerRing k) i := by
  have h' : ∀ a, ∃ b : Finset ι → k, (laurentCochain f a = 0 → b = 0) ∧
      ∀ ρ ∈ linkFaces K (negSupport a) (posSupport a), ρ.card + (negSupport a).card = i →
        laurentCochain f a ρ = cobdry k k k b ρ := by
    intro a
    by_cases h0 : laurentCochain f a = 0
    · exact ⟨0, fun _ => rfl, fun ρ _ _ => by rw [h0, map_zero]⟩
    · by_cases ha : (negSupport a).card ≤ i
      · obtain ⟨b, hb⟩ := h a ha
        exact ⟨b, fun h => absurd h h0, fun ρ hρ hc => hb ρ hρ (by omega)⟩
      · exact ⟨0, fun _ => rfl, fun ρ _ hc => by omega⟩
  choose b hb0 hb using h'
  have hbf : {a | b a ≠ 0}.Finite :=
    (finite_laurentCochain_ne_zero f).subset fun a ha h0 => ha (hb0 a h0)
  rcases i with _ | i
  · refine ⟨0, fun _ _ => rfl, funext fun τ => ?_⟩
    by_cases hτ : τ.card = 0
    · refine laurentCochain_injective fun a ha => ?_
      have h1 := card_eq_zero.mp hτ
      have h2 : negSupport a = ∅ := subset_empty.mp (h1 ▸ ha.1)
      rw [hb a _ ha.sdiff_mem (by rw [h1, h2]; simp), map_zero, h1, cobdry_apply]
      simp [laurentCochain]
    · rw [hf.1 τ hτ, map_zero]
      rfl
  obtain ⟨g, hg0, hg⟩ := exists_cechCochain (K := K) i b hbf
  refine ⟨g, fun τ hτ => hg0 τ fun h => hτ (by rw [h]), funext fun τ => ?_⟩
  by_cases hτ : τ.card = i + 1
  · refine laurentCochain_injective fun a ha => ?_
    have h1 := card_sdiff_add_card_eq_card ha.1
    rw [laurentCochain_cechDiff g ha.sdiff_mem, hb a _ ha.sdiff_mem (by omega), cobdry_apply,
      cobdry_apply]
    refine sum_congr rfl fun v hv => ?_
    rw [hg a _ (linkFaces_down _ _ _ ha.sdiff_mem _ (erase_subset v _))
      (by have := card_erase_add_one hv; omega)]
  · rw [hf.1 τ hτ, cechDiff_apply]
    refine sum_eq_zero fun v hv => ?_
    rw [hg0 _ (by have := card_erase_add_one hv; omega), map_zero, smul_zero]

/-- There are Čech cocycles with prescribed parts, for finitely many simplicial cocycles. -/
theorem exists_cechCocycle {i : ℕ} (c : (ι → ℤ) → Finset ι → k) (hc : {a | c a ≠ 0}.Finite)
    (h : ∀ a, ∀ ρ ∈ linkFaces K (negSupport a) (posSupport a),
      ρ.card + (negSupport a).card = i + 1 → cobdry k k k (c a) ρ = 0) :
    ∃ f ∈ cechCocycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i,
      ∀ a, ∀ ρ ∈ linkFaces K (negSupport a) (posSupport a), ρ.card + (negSupport a).card = i →
        laurentCochain f a ρ = c a ρ := by
  obtain ⟨f, hf0, hf⟩ := exists_cechCochain (K := K) i c hc
  refine ⟨f, ⟨hf0, funext fun τ => ?_⟩, hf⟩
  by_cases hτ : τ.card = i + 1
  · refine laurentCochain_injective fun a ha => ?_
    have h1 := card_sdiff_add_card_eq_card ha.1
    have h2 : laurentCochain (0 : ∀ τ, CechModule (X : ι → MvPolynomial ι k)
        (K.StanleyReisnerRing k) τ) a (τ \ negSupport a) = 0 := by
      rw [laurentCochain, Pi.zero_apply, map_zero, mul_zero]
    rw [laurentCochain_cechDiff f ha.sdiff_mem, h2, ← h a _ ha.sdiff_mem (by omega), cobdry_apply,
      cobdry_apply]
    refine sum_congr rfl fun v hv => ?_
    rw [hf a _ (linkFaces_down _ _ _ ha.sdiff_mem _ (erase_subset v _))
      (by have := card_erase_add_one hv; omega)]
  · rw [cechDiff_apply]
    refine sum_eq_zero fun v hv => ?_
    rw [hf0 _ (by have := card_erase_add_one hv; omega), map_zero, smul_zero]

/-! ### The degrees in `-ℕ^ι` -/

/-- The degree `-b`. -/
def negDegree (b : ι →₀ ℕ) (v : ι) : ℤ := -(b v : ℤ)

omit [LinearOrder ι] in
@[simp] theorem negSupport_negDegree (b : ι →₀ ℕ) : negSupport (negDegree b) = b.support := by
  ext v
  rw [mem_negSupport, negDegree, Finsupp.mem_support_iff]
  omega

omit [LinearOrder ι] in
@[simp] theorem posSupport_negDegree (b : ι →₀ ℕ) : posSupport (negDegree b) = ∅ := by
  ext v
  rw [mem_posSupport, negDegree]
  simp only [notMem_empty, iff_false]
  omega

omit [Fintype ι] [LinearOrder ι] in
theorem negDegree_injective : Function.Injective (negDegree : (ι →₀ ℕ) → ι → ℤ) := fun b b' h =>
  Finsupp.ext fun v => by
    have := congrFun h v
    simp only [negDegree] at this
    omega

omit [LinearOrder ι] in
theorem exists_eq_negDegree {a : ι → ℤ} (h : posSupport a = ∅) : ∃ b, a = negDegree b := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun v => (-a v).toNat, funext fun v => ?_⟩
  have h1 : v ∉ posSupport a := h ▸ notMem_empty v
  rw [mem_posSupport] at h1
  simp only [negDegree, Finsupp.coe_equivFunOnFinite_symm]
  omega

omit [Fintype ι] in
theorem linkFaces_empty_eq_link (σ : Finset ι) :
    linkFaces K σ ∅ = Leray.link (augFaces K) σ := by
  ext ρ
  change _ ∧ ∅ ∪ (ρ ∪ σ) ∈ _ ↔ _
  rw [empty_union]
  rfl

/-! ### The formula -/

/-- The indices of the summands in Hochster's formula: the exponents `b ∈ ℕ^ι` whose support has at
most `i` elements. -/
abbrev HochsterIndex (ι : Type*) (i : ℕ) : Type _ := {b : ι →₀ ℕ // b.support.card ≤ i}

variable (k K) in
/-- The part of degree `-b` in Hochster's formula: the dual space of the reduced homology of the
link of the support of `b` on the chains with `i - |supp b|` vertices, that is, the reduced
cohomology of the link in degree `i - |supp b| - 1`. If the support is not a face, this is zero. -/
abbrev linkCohomology (i : ℕ) (b : HochsterIndex ι i) : Type _ :=
  Module.Dual k (homologyOfCard k (Leray.link (augFaces K) b.1.support) (i - b.1.support.card))

/-- The functional on the homology of the link of the support of `b` that is given by the
coefficients of `x^{-b}` in a Čech cocycle. -/
def laurentFunctional {i : ℕ}
    (f : cechCocycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i)
    (b : HochsterIndex ι i) :
    linkCohomology k K i b :=
  ((boundariesOfCard k (Leray.link (augFaces K) b.1.support) (i - b.1.support.card)).liftQ
    (Finsupp.linearCombination k (laurentCochain f.1 (negDegree b.1))) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker, ← linearCombination_cobdry (A := k),
        linearCombination_congr_of_supp (c' := fun _ => 0) (fun ρ hρ _ => ?_) hy]
      · rw [Finsupp.linearCombination_apply]
        simp
      · rw [← laurentCochain_cechDiff f.1 (by
          rwa [negSupport_negDegree, posSupport_negDegree, linkFaces_empty_eq_link]), f.2.2,
          laurentCochain, Pi.zero_apply, map_zero, mul_zero])).comp (Submodule.subtype _)

theorem laurentFunctional_apply {i : ℕ}
    (f : cechCocycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) (b : HochsterIndex ι i)
    (z : cyclesOfCard k (Leray.link (augFaces K) b.1.support) (i - b.1.support.card)) :
    laurentFunctional f b ((boundariesOfCard k (Leray.link (augFaces K) b.1.support)
      (i - b.1.support.card)).mkQ.submoduleMap _ z) =
        Finsupp.linearCombination k (laurentCochain f.1 (negDegree b.1)) z := rfl

variable (k K) in
/-- The functionals of a Čech cocycle in all degrees `-b`. -/
def laurentFunctionals (i : ℕ) :
    cechCocycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i →ₗ[k]
      ((b : HochsterIndex ι i) → linkCohomology k K i b) where
  toFun f b := laurentFunctional f b
  map_add' f g := funext fun b => dual_homologyOfCard_ext fun z => by
    have h1 : laurentCochain (f + g).1 (negDegree b.1) =
        laurentCochain f.1 (negDegree b.1) + laurentCochain g.1 (negDegree b.1) := by
      funext ρ
      change _ * laurentCoeff K _ _ (f.1 _ + g.1 _) = _ * _ + _ * _
      rw [map_add, mul_add]
    rw [Pi.add_apply, LinearMap.add_apply, laurentFunctional_apply, laurentFunctional_apply,
      laurentFunctional_apply, h1, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, ← Finsupp.sum_add]
    simp only [Pi.add_apply, smul_add]
  map_smul' a f := funext fun b => dual_homologyOfCard_ext fun z => by
    have h1 : laurentCochain (a • f).1 (negDegree b.1) =
        a • laurentCochain f.1 (negDegree b.1) := by
      funext ρ
      change _ * laurentCoeff K _ _ (a • f.1 _) = a * (_ * _)
      rw [map_smul, smul_eq_mul, mul_left_comm]
    rw [Pi.smul_apply, LinearMap.smul_apply, laurentFunctional_apply, laurentFunctional_apply, h1,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, RingHom.id_apply,
      Finsupp.smul_sum]
    simp only [Pi.smul_apply, smul_comm a]

theorem ker_laurentFunctionals (i : ℕ) : LinearMap.ker (laurentFunctionals k K i) =
    ((cechCoboundaries (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i).submoduleOf
      (cechCocycles X _ i)).restrictScalars k := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.submoduleOf, Submodule.mem_comap]
  constructor
  · intro h
    refine mem_cechCoboundaries_of_forall f.2 fun a ha => ?_
    by_cases hpos : posSupport a = ∅
    · obtain ⟨b, rfl⟩ := exists_eq_negDegree hpos
      rw [negSupport_negDegree] at ha
      obtain ⟨c, hc⟩ := exists_cobdry_eq_of_forall_cycle
        (S := Leray.link (augFaces K) b.support) (j := i - b.support.card)
        (c := laurentCochain f.1 (negDegree b)) fun z hz =>
          LinearMap.congr_fun (congrFun h ⟨b, ha⟩)
            ((boundariesOfCard k _ (i - b.support.card)).mkQ.submoduleMap _ ⟨z, hz⟩)
      refine ⟨c, fun ρ hρ hj => hc ρ ?_ ?_⟩
      · rwa [negSupport_negDegree, posSupport_negDegree, linkFaces_empty_eq_link] at hρ
      · rwa [negSupport_negDegree] at hj
    · -- The parts in the other degrees are cochains on cones.
      have hac := acyc_linkFaces (R := k) (K := K) (σ := negSupport a) (posSupport a)
        (n := i - (negSupport a).card) (fun hs => absurd (disjoint_self_iff_empty _ |>.mp
          ((disjoint_negSupport_posSupport a).mono_left hs)) hpos)
      obtain ⟨c, hc, -⟩ := exists_primitive (R := k) (linkFaces_down _ _) hac
        (laurentCochain f.1 a) fun ρ hρ _ => by
          rw [← laurentCochain_cechDiff f.1 hρ, f.2.2, laurentCochain, Pi.zero_apply, map_zero,
            mul_zero]
      exact ⟨c, hc⟩
  · rintro ⟨g, -, hg⟩
    refine funext fun b => dual_homologyOfCard_ext fun z => ?_
    refine (laurentFunctional_apply f b z).trans ?_
    have h1 : f.1 = cechDiff (X : ι → MvPolynomial ι k) _ g := hg.symm
    rw [h1, linearCombination_congr_of_supp (fun ρ hρ _ => laurentCochain_cechDiff g (by
      rwa [negSupport_negDegree, posSupport_negDegree, linkFaces_empty_eq_link])) z.2.1,
      linearCombination_cobdry, show bd k z.1 = 0 from z.2.2, map_zero]
    rfl

variable (k K) in
/-- The families of functionals with finitely many nonzero members, as elements of the product. -/
def directSumCoe (i : ℕ) : DirectSum (HochsterIndex ι i) (linkCohomology k K i) →ₗ[k]
    ((b : HochsterIndex ι i) → linkCohomology k K i b) := DirectSum.coeFnLinearMap k

omit [Fintype ι] in
theorem directSumCoe_injective (i : ℕ) : Function.Injective (directSumCoe k K i) :=
  DFunLike.coe_injective

theorem range_laurentFunctionals (i : ℕ) : LinearMap.range (laurentFunctionals k K i) =
    LinearMap.range (directSumCoe k K i) := by
  classical
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have hfin : {b : HochsterIndex ι i | laurentFunctionals k K i f b ≠ 0}.Finite := by
      refine ((finite_laurentCochain_ne_zero f.1).preimage
        (f := fun b : HochsterIndex ι i => negDegree b.1)
          (negDegree_injective.comp Subtype.val_injective).injOn).subset fun b hb h0 => hb ?_
      refine dual_homologyOfCard_ext fun z => ?_
      refine (laurentFunctional_apply f b z).trans ?_
      rw [show laurentCochain f.1 (negDegree b.1) = 0 from h0, Finsupp.linearCombination_zero]
      rfl
    refine ⟨DFinsupp.mk (β := linkCohomology k K i) hfin.toFinset fun b =>
      laurentFunctionals k K i f b.1, funext fun b => ?_⟩
    change DFinsupp.mk (β := linkCohomology k K i) hfin.toFinset
      (fun b => laurentFunctionals k K i f b.1) b = _
    rw [DFinsupp.mk_apply]
    split_ifs with h
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
      exact h.symm
  · rintro _ ⟨φ, rfl⟩
    have h : ∀ b : HochsterIndex ι i, ∃ c : Finset ι → k, (φ b = 0 → c = 0) ∧
        (∀ ρ ∈ Leray.link (augFaces K) b.1.support, ρ.card = i - b.1.support.card + 1 →
          cobdry k k k c ρ = 0) ∧ ∀ z : cyclesOfCard k (Leray.link (augFaces K) b.1.support)
            (i - b.1.support.card), Finsupp.linearCombination k c z =
              φ b ((boundariesOfCard k _ (i - b.1.support.card)).mkQ.submoduleMap _ z) := by
      intro b
      by_cases hb : φ b = 0
      · refine ⟨0, fun _ => rfl, fun ρ _ _ => by rw [map_zero]; rfl, fun z => ?_⟩
        rw [hb, Finsupp.linearCombination_zero]
        rfl
      · obtain ⟨c, h1, h2⟩ := exists_cochain_of_functional (φ b)
        exact ⟨c, fun h => absurd h hb, fun ρ hρ hc => h1 ρ hρ hc fun v _ =>
          Leray.isLowerSet_link (isLowerSet_augFaces K) _ (erase_subset v ρ) hρ, h2⟩
    choose c hc0 hc1 hc2 using h
    let c' : (ι → ℤ) → Finset ι → k := fun a =>
      if h : ∃ b : HochsterIndex ι i, negDegree b.1 = a then c h.choose else 0
    have hc' : ∀ b : HochsterIndex ι i, c' (negDegree b.1) = c b := fun b => by
      have h : ∃ b' : HochsterIndex ι i, negDegree b'.1 = negDegree b.1 := ⟨b, rfl⟩
      have h1 : h.choose = b := Subtype.ext (negDegree_injective h.choose_spec)
      simp only [c']
      rw [dite_eq_left h, h1]
    obtain ⟨f, hf, hfc⟩ := exists_cechCocycle (K := K) (i := i) c' (by
      refine ((DFinsupp.finite_support φ).image fun b => negDegree b.1).subset fun a ha => ?_
      by_cases h : ∃ b : HochsterIndex ι i, negDegree b.1 = a
      · obtain ⟨b, rfl⟩ := h
        refine ⟨b, fun h0 => ha ?_, rfl⟩
        rw [hc', hc0 b h0]
      · exact absurd (dite_eq_right h) ha) (by
      intro a ρ hρ hj
      by_cases h : ∃ b : HochsterIndex ι i, negDegree b.1 = a
      · obtain ⟨b, rfl⟩ := h
        rw [negSupport_negDegree, posSupport_negDegree, linkFaces_empty_eq_link] at hρ
        rw [negSupport_negDegree] at hj
        rw [hc']
        exact hc1 b ρ hρ (by have := b.2; omega)
      · rw [show c' a = 0 from dite_eq_right h, map_zero]
        rfl)
    refine ⟨⟨f, hf⟩, funext fun b => dual_homologyOfCard_ext fun z => ?_⟩
    refine (laurentFunctional_apply _ b z).trans (Eq.trans ?_ (hc2 b z))
    refine linearCombination_congr_of_supp (fun ρ hρ hj => ?_) z.2.1
    rw [hfc (negDegree b.1) ρ (by
      rwa [negSupport_negDegree, posSupport_negDegree, linkFaces_empty_eq_link]) (by
      rw [negSupport_negDegree, hj]; have := b.2; omega), hc']

variable (k K) in
/-- **Hochster's formula for local cohomology** (M. Hochster). Let `K` be a complex on a finite set
of vertices and `k` a field. The cohomology in degree `i` of the Čech complex of the face ring
`k[K]` for the variables, which is the local cohomology `H^i_𝔪(k[K])`, is the direct sum over the
exponents `b ∈ ℕ^ι` with `|supp b| ≤ i` of the reduced cohomology of the link of `supp b` in the
degree `i - |supp b| - 1`. The summand of `b` is the part of degree `-b` for the grading by `ℤ^ι`.
-/
def cechCohomologyEquiv (i : ℕ) :
    cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i ≃ₗ[k]
      DirectSum (HochsterIndex ι i) (linkCohomology k K i) :=
  ((Submodule.Quotient.restrictScalarsEquiv k _).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_laurentFunctionals i).symm)).trans
      ((laurentFunctionals k K i).quotKerEquivRange.trans
        ((LinearEquiv.ofEq _ _ (range_laurentFunctionals i)).trans
          (LinearEquiv.ofInjective _ (directSumCoe_injective i)).symm))

/-- The component in the degree `-b` of the class of a Čech cocycle `f` is the functional on the
homology of the link of `G = supp b` whose value at a cycle `∑ z_ρ ρ` is the sum of `± z_ρ` times
the coefficient of `x^{-b}` in `f(G ∪ ρ)`. -/
theorem cechCohomologyEquiv_apply {i : ℕ}
    (f : cechCocycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i)
    (b : HochsterIndex ι i) :
    cechCohomologyEquiv k K i (Submodule.Quotient.mk f) b = laurentFunctional f b := by
  have h := (LinearEquiv.ofInjective _
    (directSumCoe_injective (k := k) (K := K) i)).apply_symm_apply
    (LinearEquiv.ofEq _ _ (range_laurentFunctionals i)
      ((laurentFunctionals k K i).quotKerEquivRange (Submodule.Quotient.mk f)))
  exact congrFun (congrArg Subtype.val h) b

/-! ### Vanishing -/

/-- The local cohomology of the face ring vanishes in degree `i` if and only if for every face `σ`
with at most `i` vertices, including the empty face, the reduced homology of the link of `σ`
vanishes in the degree `i - |σ| - 1`. -/
theorem subsingleton_cechCohomology_iff_acyc {i : ℕ} :
    Subsingleton (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) ↔
      ∀ σ ∈ augFaces K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card) := by
  rw [(cechCohomologyEquiv k K i).toEquiv.subsingleton_congr]
  constructor
  · intro h σ hσ hi
    let b : HochsterIndex ι i := ⟨faceExp σ, by rwa [support_faceExp]⟩
    have h1 : Subsingleton (linkCohomology k K i b) :=
      (DirectSum.of_injective (β := linkCohomology k K i) b).subsingleton
    have h2 := MonomialIdeals.subsingleton_homologyOfCard_iff.mp
      ((Module.subsingleton_dual_iff k).mp h1)
    simp only [b, support_faceExp] at h2
    rwa [augFaces_link hσ]
  · intro h
    refine subsingleton_of_forall_eq 0 fun φ => DFinsupp.ext fun b => ?_
    have h1 : Subsingleton (linkCohomology k K i b) := by
      refine (Module.subsingleton_dual_iff k).mpr
        (MonomialIdeals.subsingleton_homologyOfCard_iff.mpr ?_)
      by_cases hb : b.1.support ∈ augFaces K
      · rw [← augFaces_link hb]
        exact h _ hb b.2
      · rw [Leray.link_eq_empty (isLowerSet_augFaces K) hb]
        exact acyc_empty _
    exact Subsingleton.elim _ _

end TopComb.FaceRingLocalCohomology
