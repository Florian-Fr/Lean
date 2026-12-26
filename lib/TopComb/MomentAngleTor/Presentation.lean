module

public import TopComb.MomentAngleTor.StrandProduct
public import TopComb.MomentAngleTor.TorComparison

/-!
# Generators, relations and graded commutativity

The Koszul algebra of the face ring `R[K]` has the exterior generators `u i` with `d (u i) = v i`.
It is graded commutative, and the products respect the degree. The algebra `R*(K)` is its quotient
by the ideal that the elements `v i ^ 2` and `u i * v i` generate.

## Main definitions and statements

* `TopComb.MomentAngleTor.extSingle α b`: the element `b • ∏ u i` over `i ∈ α`.
* `TopComb.MomentAngleTor.koszulU`, `TopComb.MomentAngleTor.koszulV`: the generators;
  `TopComb.MomentAngleTor.faceKoszulDG_d_koszulU`: `d (u i) = v i`.
* `TopComb.MomentAngleTor.ext_mul_comm`: graded commutativity.
* `TopComb.MomentAngleTor.mul_mem_koszulPart`: products of parts.
* `TopComb.MomentAngleTor.ker_faceReduction`: **the relations of `R*(K)`**.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### The exterior algebra -/

section Exterior

variable {ι : Type*} [LinearOrder ι] {B : Type*} [CommRing B]

/-- The element `b • ∏ u i` over `i ∈ α` of the exterior algebra. -/
def extSingle (α : Finset ι) (b : B) : ExtAlgebra ι B := fun β => if β = α then b else 0

theorem extSingle_apply (α β : Finset ι) (b : B) :
    extSingle α b β = if β = α then b else 0 := rfl

/-- The products of the monomials for disjoint sets. -/
theorem extSingle_mul_extSingle {α β : Finset ι} (h : Disjoint α β) (b c : B) :
    extSingle α b * extSingle β c = extSingle (α ∪ β) (swapSign B α β * (b * c)) := by
  refine TwistedAlgebra.ext fun J => ?_
  rw [ext_mul_apply, extSingle_apply]
  split_ifs with hJ
  · subst hJ
    have h₁ : (α ∪ β) \ α = β := union_sdiff_cancel_left h
    rw [sum_eq_single α]
    · rw [h₁, extSingle_apply, extSingle_apply, ite_eq_left rfl, ite_eq_left rfl]
    · intro I _ hI
      rw [extSingle_apply, ite_eq_right hI]
      ring
    · exact fun h => absurd (mem_powerset.mpr subset_union_left) h
  · refine sum_eq_zero fun I hI => ?_
    rw [extSingle_apply, extSingle_apply]
    by_cases h₁ : I = α
    · have h₂ : J \ I ≠ β := fun h₂ => hJ (by
        rw [← h₂, ← h₁, union_sdiff_of_subset (mem_powerset.mp hI)])
      rw [ite_eq_right h₂]
      ring
    · rw [ite_eq_right h₁]
      ring

/-- **Graded commutativity**: for elements `f` and `g` with `p` and `q` exterior generators,
`f * g = (-1)^(p * q) • g * f`. The generators `v i` have even degree and do not contribute. -/
theorem ext_mul_comm {f g : ExtAlgebra ι B} {p q : ℕ} (hf : ∀ α, #α ≠ p → f α = 0)
    (hg : ∀ α, #α ≠ q → g α = 0) : f * g = ((-1 : ℤ) ^ (p * q)) • (g * f) := by
  refine TwistedAlgebra.ext fun J => ?_
  have h₀ : (((-1 : ℤ) ^ (p * q)) • (g * f)) J = (-1 : B) ^ (p * q) * (g * f) J := by
    refine Eq.trans (b := ((-1 : ℤ) ^ (p * q)) • (g * f) J) rfl ?_
    rw [zsmul_eq_mul]
    push_cast
    rfl
  rw [h₀, ext_mul_apply, ext_mul_apply, Finset.mul_sum]
  refine Finset.sum_bij' (fun I _ => J \ I) (fun I _ => J \ I) (fun I _ => mem_powerset.mpr
    sdiff_subset) (fun I _ => mem_powerset.mpr sdiff_subset) (fun I hI =>
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)) (fun I hI =>
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)) fun I hI => ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)]
  by_cases hp : #I = p
  · by_cases hq : #(J \ I) = q
    · have h₁ := swapSign_mul_swapSign_comm B (disjoint_sdiff (s := I) (t := J))
      have h₂ := swapSign_mul_self B (J \ I) I
      rw [hp, hq, mul_comm q p] at h₁
      rw [← h₁]
      linear_combination -(swapSign B I (J \ I) * f I * g (J \ I)) * h₂
    · rw [hg _ hq]
      ring
  · rw [hf _ hp]
    ring

end Exterior

/-! ### The generators of the Koszul algebra -/

section Generators

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R]
  (K : PreAbstractSimplicialComplex ι)

/-- The exterior generator `u i` of the Koszul algebra of the face ring. -/
def koszulU (i : ι) : FaceKoszul R K := extSingle {i} 1

/-- The generator `v i` of the face ring in the Koszul algebra. -/
def koszulV (i : ι) : FaceKoszul R K :=
  extSingle ∅ (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.X i))

/-- **The differential of the generators** is `d (u i) = v i`. -/
theorem faceKoszulDG_d_koszulU [Fintype ι] (i : ι) :
    (faceKoszulDG R K).d (koszulU R K i) = koszulV R K i := by
  refine TwistedAlgebra.ext fun J => ?_
  refine (koszulD_apply _ _ _).trans ?_
  rw [koszulV, extSingle_apply]
  split_ifs with hJ
  · subst hJ
    rw [sum_eq_single i, low_empty, one_mul, koszulU, extSingle_apply, ite_eq_left (by simp),
      mul_one]
    · intro j _ hj
      rw [koszulU, extSingle_apply, ite_eq_right (by simpa using hj), mul_zero, mul_zero]
    · exact fun h => absurd (mem_compl.mpr (notMem_empty i)) h
  · refine sum_eq_zero fun j hj => ?_
    rw [koszulU, extSingle_apply, ite_eq_right, mul_zero, mul_zero]
    intro h
    refine hJ (card_eq_zero.mp ?_)
    have := congrArg card h
    rw [card_insert_of_notMem (mem_compl.mp hj), card_singleton] at this
    omega

/-- The ideal of the relations `v i ^ 2 = 0` and `u i * v i = 0`. -/
def relationIdeal : Ideal (FaceKoszul R K) :=
  Ideal.span (Set.range (fun i => koszulV R K i ^ 2) ∪
    Set.range fun i => koszulU R K i * koszulV R K i)

variable {R K}

theorem koszulV_sq (i : ι) : koszulV R K i ^ 2 = extSingle ∅
    (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.X i ^ 2)) := by
  rw [pow_two, koszulV, extSingle_mul_extSingle (disjoint_empty_left _), swapSign, prod_empty,
    one_mul, union_empty, map_pow, pow_two]

theorem koszulU_mul_koszulV (i : ι) : koszulU R K i * koszulV R K i = extSingle {i}
    (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.X i)) := by
  rw [koszulV, koszulU, extSingle_mul_extSingle (disjoint_empty_right _), swapSign, prod_singleton,
    low_empty, one_mul, one_mul, union_empty]

/-- The monomials that are not products of different generators lie in the ideal of the
relations. -/
theorem extSingle_mem_relationIdeal {α : Finset ι} {m : ι →₀ ℕ} {i : ι}
    (h : IsFirstDouble (fullExp α m) i) (r : R) : extSingle α
      (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.monomial m r)) ∈
        relationIdeal R K := by
  have hm := Finsupp.mem_support_iff.mp h.mem_support
  by_cases hα : i ∈ α
  · have h₁ : MvPolynomial.monomial m r =
        MvPolynomial.monomial (m - Finsupp.single i 1) r * MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm))]
    have hd : Disjoint (α.erase i) {i} := disjoint_singleton_right.mpr (notMem_erase i α)
    have h₂ : extSingle α
        (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.monomial m r)) =
        extSingle (α.erase i) (swapSign _ (α.erase i) {i} *
          MvPolynomial.stanleyReisnerMk R K.faceIdeal
            (MvPolynomial.monomial (m - Finsupp.single i 1) r)) *
              (koszulU R K i * koszulV R K i) := by
      rw [koszulU_mul_koszulV, extSingle_mul_extSingle hd, h₁, map_mul, ← mul_assoc, ← mul_assoc,
        swapSign_mul_self, one_mul, union_comm, ← insert_eq, insert_erase hα]
    rw [h₂]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · have h2 : 2 ≤ m i := by
      have := h.1
      rwa [fullExp, Finsupp.add_apply, faceExp_apply, ite_eq_right hα, zero_add] at this
    have h₁ : MvPolynomial.monomial m r =
        MvPolynomial.monomial (m - Finsupp.single i 2) r * MvPolynomial.X i ^ 2 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)]
    have h₂ : extSingle α
        (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.monomial m r)) =
        extSingle α (MvPolynomial.stanleyReisnerMk R K.faceIdeal
          (MvPolynomial.monomial (m - Finsupp.single i 2) r)) * koszulV R K i ^ 2 := by
      have hs : swapSign (K.StanleyReisnerRing R) α ∅ = 1 := prod_eq_one fun j _ => low_empty _ j
      rw [koszulV_sq, extSingle_mul_extSingle (disjoint_empty_right _), h₁, map_mul, union_empty,
        hs, one_mul]
    rw [h₂]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem faceReduction_extSingle {α : Finset ι} {m : ι →₀ ℕ} {i : ι}
    (h : 2 ≤ fullExp α m i) (r : R) : faceReduction R K (extSingle α
      (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.monomial m r))) = 0 := by
  have h₁ : extSingle α (MvPolynomial.stanleyReisnerMk R K.faceIdeal (MvPolynomial.monomial m r)) =
      polyToFace R K (extSingle α (MvPolynomial.monomial m r)) := by
    refine TwistedAlgebra.ext fun β => ?_
    change (if β = α then _ else _) =
      MvPolynomial.stanleyReisnerMk R K.faceIdeal (if _ then _ else _)
    split_ifs
    · rfl
    · exact (map_zero _).symm
  rw [h₁, faceReduction_polyToFace, polyToModel_eq_zero_iff]
  intro β ρ _ hd
  change (if β = α then MvPolynomial.monomial m r else 0 : MvPolynomial ι R).coeff (faceExp ρ) = 0
  split_ifs with hβ
  · subst hβ
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right fun hm => ?_
    subst hm
    obtain ⟨j, hj⟩ := exists_isFirstDouble h
    exact not_isFirstDouble hd j hj
  · rfl

variable (R K) in
/-- **The relations of `R*(K)`**: the kernel of the quotient map from the Koszul algebra of the face
ring to `R*(K)` is the ideal that the elements `v i ^ 2` and `u i * v i` generate. -/
theorem ker_faceReduction [Fintype ι] :
    RingHom.ker (faceReduction R K) = relationIdeal R K := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := polyToFace_surjective R K y
    have hx := polyToModel_eq_zero_iff.mp ((faceReduction_polyToFace R K x).symm.trans hy)
    have h₁ : polyToFace R K x = ∑ α, ∑ m ∈ (x α).support, extSingle α
        (MvPolynomial.stanleyReisnerMk R K.faceIdeal
          (MvPolynomial.monomial m ((x α).coeff m))) := by
      refine TwistedAlgebra.ext fun β => ?_
      rw [TwistedAlgebra.sum_apply, sum_eq_single β, TwistedAlgebra.sum_apply]
      · simp only [extSingle_apply, ite_true]
        rw [← map_sum, ← MvPolynomial.as_sum]
        rfl
      · intro α _ hα
        rw [TwistedAlgebra.sum_apply]
        exact sum_eq_zero fun m _ => ite_eq_right hα.symm
      · exact fun h => absurd (mem_univ β) h
    rw [h₁]
    refine Ideal.sum_mem _ fun α _ => Ideal.sum_mem _ fun m _ => ?_
    by_cases h : ∃ i, IsFirstDouble (fullExp α m) i
    · obtain ⟨i, hi⟩ := h
      exact extSingle_mem_relationIdeal hi _
    · obtain ⟨h₂, h₃⟩ := exists_eq_faceExp (not_exists.mp h)
      have h₄ : MvPolynomial.stanleyReisnerMk R K.faceIdeal
          (MvPolynomial.monomial m ((x α).coeff m)) = 0 := by
        refine mk_eq_zero_iff_coeff.mpr fun m' hm' => ?_
        rw [MvPolynomial.coeff_monomial]
        refine ite_eq_right_iff.mpr fun h => ?_
        subst h
        have := hx α m.support hm' h₃
        rwa [← h₂] at this
      rw [h₄]
      have h₅ : extSingle α (0 : K.StanleyReisnerRing R) = 0 :=
        TwistedAlgebra.ext fun β => ite_self _
      rw [h₅]
      exact Ideal.zero_mem _
  · refine Ideal.span_le.mpr ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change faceReduction R K (koszulV R K i ^ 2) = 0
      rw [koszulV_sq, MvPolynomial.X_pow_eq_monomial]
      refine faceReduction_extSingle (i := i) ?_ 1
      simp [fullExp]
    · change faceReduction R K (koszulU R K i * koszulV R K i) = 0
      rw [koszulU_mul_koszulV, MvPolynomial.X]
      refine faceReduction_extSingle (i := i) ?_ 1
      simp [fullExp, faceExp_apply]

/-! ### Products of parts -/

/-- The products respect every weight that is additive on the monomials, for example the degree
`monomialDegree`, the multidegree `fullExp` and `exteriorDegree`. -/
theorem mul_mem_koszulPart [Fintype ι] {κ : Type*} [Add κ] {w : Finset ι → (ι →₀ ℕ) → κ}
    (hw : ∀ α β m n, Disjoint α β → w (α ∪ β) (m + n) = w α m + w β n) {a b : κ}
    {c d : (faceKoszulDG R K).Cohomology} (hc : c ∈ koszulPart R K w a)
    (hd : d ∈ koszulPart R K w b) : c * d ∈ koszulPart R K w (a + b) := by
  obtain ⟨x, hx, h, rfl⟩ := mem_koszulPart.mp hc
  obtain ⟨y, hy, h', rfl⟩ := mem_koszulPart.mp hd
  refine mem_koszulPart.mpr ⟨x * y, fun J m hJ => ?_, ?_, ?_⟩
  · classical
    have h₁ : coefs R (x * y) J m = (∑ I ∈ J.powerset, swapSign (MvPolynomial ι R) I (J \ I) *
        (x I * y (J \ I))).coeff m := by
      refine congrArg (fun p : MvPolynomial ι R => p.coeff m) ((ext_mul_apply x y J).trans ?_)
      exact sum_congr rfl fun I _ => by ring
    rw [h₁, MvPolynomial.coeff_sum]
    refine sum_eq_zero fun I hI => ?_
    have hs : swapSign (MvPolynomial ι R) I (J \ I) = MvPolynomial.C (swapSign R I (J \ I)) := by
      simp [swapSign, low]
    rw [hs, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun n hn => ?_)
    rw [mem_antidiagonal] at hn
    by_cases h₂ : w I n.1 = a
    · have h₃ : w (J \ I) n.2 ≠ b := fun h₃ => hJ (by
        rw [← h₂, ← h₃, ← hw _ _ _ _ disjoint_sdiff, hn, union_sdiff_of_subset
          (mem_powerset.mp hI)])
      exact mul_eq_zero_of_right _ (hy _ _ h₃)
    · exact mul_eq_zero_of_left (hx _ _ h₂) _
  · rw [map_mul]
    exact Subalgebra.mul_mem _ h h'
  · exact congrArg (faceKoszulDG R K).cls (Subtype.ext (map_mul (polyToFace R K) x y))

end Generators

end TopComb.MomentAngleTor
