module

public import TopComb.MomentAngleTor.FaceModel
public import TopComb.FaceRing.Koszul

/-!
# The Koszul algebra of the face ring and its finite quotient

Let `R[K]` be the face ring of a simplicial complex `K` on the finite linearly ordered set `ι`. The
Koszul algebra `Λ[u i] ⊗ R[K]` with `d (u i) = v i` has the finite quotient `R*(K)` by the elements
`v i ^ 2` and `u i * v i`. The quotient map is a quasi-isomorphism: in a multidegree with an entry
`a i ≥ 2`, `i` the first such index, the map `v i ^ (a i) * m ↦ u i * v i ^ (a i - 1) * m` is a
contraction.

## Main definitions and statements

* `TopComb.MomentAngleTor.coefD_coefH_add`: the contraction, on the coefficients.
* `TopComb.MomentAngleTor.faceKoszulDG R K`: the Koszul algebra of the face ring.
* `TopComb.MomentAngleTor.faceReduction R K`: the quotient map onto `R*(K)`.
* `TopComb.MomentAngleTor.faceReductionEquiv R K`: it induces an isomorphism of cohomology rings.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapters 3 and 4.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### The contraction on coefficients -/

section Coefficients

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The index `i` is the first one with an entry at least two. -/
def IsFirstDouble (a : ι →₀ ℕ) (i : ι) : Prop := 2 ≤ a i ∧ ∀ j < i, a j < 2

theorem IsFirstDouble.unique {a : ι →₀ ℕ} {i j : ι} (hi : IsFirstDouble a i)
    (hj : IsFirstDouble a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (not_le.mpr (hj.2 i h))
  · exact h
  · exact absurd hj.1 (not_le.mpr (hi.2 j h))

theorem exists_isFirstDouble {a : ι →₀ ℕ} {i : ι} (h : 2 ≤ a i) : ∃ j, IsFirstDouble a j := by
  have hne : {j ∈ a.support | 2 ≤ a j}.Nonempty :=
    ⟨i, mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h⟩⟩
  refine ⟨_, (mem_filter.mp (min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra h'
  have h₂ : 2 ≤ a j := not_lt.mp h'
  exact absurd (min'_le _ j (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h₂⟩))
    (not_le.mpr hj)

/-- The exponent of the monomial `u α * v ^ m`. -/
def fullExp (α : Finset ι) (m : ι →₀ ℕ) : ι →₀ ℕ := faceExp α + m

theorem fullExp_insert {α : Finset ι} {m : ι →₀ ℕ} {j : ι} (hj : j ∉ α) (hm : j ∈ m.support) :
    fullExp (insert j α) (m - Finsupp.single j 1) = fullExp α m := by
  ext k
  rw [Finsupp.mem_support_iff] at hm
  simp only [fullExp, Finsupp.add_apply, faceExp_apply, Finsupp.tsub_apply, mem_insert,
    Finsupp.single_apply]
  by_cases hk : j = k
  · subst hk
    simp only [true_or, ite_true, hj, ite_false]
    omega
  · simp [hk, Ne.symm hk]

open scoped Classical in
/-- The contraction on coefficients. -/
def coefH (c : Finset ι → (ι →₀ ℕ) → R) (α : Finset ι) (m : ι →₀ ℕ) : R :=
  ∑ i ∈ α, if IsFirstDouble (fullExp α m) i then
    low R i (α.erase i) * c (α.erase i) (m + Finsupp.single i 1) else 0

theorem coefH_eq {c : Finset ι → (ι →₀ ℕ) → R} {α : Finset ι} {m : ι →₀ ℕ} {i : ι}
    (h : IsFirstDouble (fullExp α m) i) : coefH c α m = if i ∈ α then
      low R i (α.erase i) * c (α.erase i) (m + Finsupp.single i 1) else 0 := by
  classical
  rw [coefH, ← sum_ite_eq α i fun j => low R j (α.erase j) * c (α.erase j)
    (m + Finsupp.single j 1)]
  exact sum_congr rfl fun j _ => if_congr ⟨fun hj => h.unique hj, fun hj => hj ▸ h⟩ rfl rfl

theorem coefH_eq_zero {c : Finset ι → (ι →₀ ℕ) → R} {α : Finset ι} {m : ι →₀ ℕ}
    (h : ∀ i, ¬ IsFirstDouble (fullExp α m) i) : coefH c α m = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (h i)

/-- The indices of the contraction occur in the exponent of the polynomial part. -/
theorem IsFirstDouble.mem_support {α : Finset ι} {m : ι →₀ ℕ} {i : ι}
    (h : IsFirstDouble (fullExp α m) i) : i ∈ m.support := by
  have := h.1
  rw [Finsupp.mem_support_iff]
  rw [fullExp, Finsupp.add_apply, faceExp_apply] at this
  split_ifs at this <;> omega

theorem support_add_single {m : ι →₀ ℕ} {i : ι} (h : i ∈ m.support) :
    (m + Finsupp.single i 1).support = m.support := by
  ext j
  rw [Finsupp.mem_support_iff] at h
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hj
  · subst hj
    omega
  · rw [add_zero]

variable [Fintype ι]

/-- The Koszul differential on coefficients. -/
def coefD (c : Finset ι → (ι →₀ ℕ) → R) (α : Finset ι) (m : ι →₀ ℕ) : R :=
  ∑ j ∈ αᶜ, if j ∈ m.support then low R j α * c (insert j α) (m - Finsupp.single j 1) else 0

/-- **The contraction** in the multidegrees with an entry at least two. -/
theorem coefD_coefH_add {c : Finset ι → (ι →₀ ℕ) → R} {α : Finset ι} {m : ι →₀ ℕ} {i : ι}
    (h : IsFirstDouble (fullExp α m) i) :
    coefD (coefH c) α m + coefH (coefD c) α m = c α m := by
  have him := h.mem_support
  have hterm (j : ι) (hj : j ∉ α) (hm : j ∈ m.support) :
      coefH c (insert j α) (m - Finsupp.single j 1) = if i ∈ insert j α then
        low R i ((insert j α).erase i) * c ((insert j α).erase i)
          (m - Finsupp.single j 1 + Finsupp.single i 1) else 0 :=
    coefH_eq (by rwa [fullExp_insert hj hm])
  rw [coefH_eq h]
  by_cases hi : i ∈ α
  · have him' := support_add_single him
    have hic : i ∈ (α.erase i)ᶜ := mem_compl.mpr (notMem_erase i α)
    rw [ite_eq_left hi, coefD, coefD, ← add_sum_erase _ _ hic, him', ite_eq_left him,
      insert_erase hi, add_tsub_cancel_right, mul_add, ← mul_assoc, low_mul_self, one_mul]
    have hset : (α.erase i)ᶜ.erase i = αᶜ := by
      ext j
      simp only [mem_erase, mem_compl]
      constructor
      · tauto
      · intro h'
        exact ⟨fun e => h' (e ▸ hi), fun h => h' h.2⟩
    rw [hset, add_left_comm, Finset.mul_sum, ← sum_add_distrib]
    refine add_eq_left.mpr (sum_eq_zero fun j hj => ?_)
    have hj' := mem_compl.mp hj
    have hij : j ≠ i := fun e => hj' (e ▸ hi)
    by_cases hm : j ∈ m.support
    · rw [ite_eq_left hm, ite_eq_left hm, hterm j hj' hm, ite_eq_left (mem_insert_of_mem hi),
        erase_insert_of_ne hij]
      have hs := low_mul_low R hij (S := α.erase i) (fun h => hj' (mem_of_mem_erase h))
        (notMem_erase i α)
      rw [insert_erase hi] at hs
      have he : m - Finsupp.single j 1 + Finsupp.single i 1 =
          m + Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k
        rw [Finsupp.mem_support_iff] at hm
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h₁ h₂
        · exact absurd (h₁.trans h₂.symm) hij
        · subst h₁
          omega
        all_goals omega
      rw [he]
      generalize c (insert j (α.erase i)) (m + Finsupp.single i 1 - Finsupp.single j 1) = c'
      linear_combination
        c' * low R i (α.erase i) * low R i (insert j (α.erase i)) * hs -
        c' * low R j α * low R i (insert j (α.erase i)) * low_mul_self R i (α.erase i) -
        c' * low R i (α.erase i) * low R j (α.erase i) * low_mul_self R i (insert j (α.erase i))
    · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, add_zero]
  · rw [ite_eq_right hi, add_zero, coefD, sum_eq_single i]
    · rw [ite_eq_left him, hterm i hi him, ite_eq_left (mem_insert_self i α), erase_insert hi,
        ← mul_assoc, low_mul_self, one_mul]
      congr 1
      refine tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ?_)
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp him)
    · intro j hj hji
      by_cases hm : j ∈ m.support
      · rw [ite_eq_left hm, hterm j (mem_compl.mp hj) hm, ite_eq_right, mul_zero]
        simp only [mem_insert, not_or]
        exact ⟨hji.symm, hi⟩
      · exact ite_eq_right hm
    · exact fun h' => absurd (mem_compl.mpr hi) h'

theorem coefD_coefH_eq_zero {c : Finset ι → (ι →₀ ℕ) → R} {α : Finset ι} {m : ι →₀ ℕ}
    (h : ∀ i, ¬ IsFirstDouble (fullExp α m) i) : coefD (coefH c) α m = 0 := by
  refine sum_eq_zero fun j hj => ?_
  split_ifs with hm
  · rw [coefH_eq_zero fun i => ?_, mul_zero]
    rw [fullExp_insert (mem_compl.mp hj) hm]
    exact h i
  · rfl

omit [Fintype ι] in
/-- A multidegree without entries at least two belongs to a squarefree monomial `u α * v ρ`. -/
theorem exists_eq_faceExp {α : Finset ι} {m : ι →₀ ℕ}
    (h : ∀ i, ¬ IsFirstDouble (fullExp α m) i) :
    m = faceExp m.support ∧ Disjoint α m.support := by
  have h' (i : ι) : (if i ∈ α then 1 else 0) + m i < 2 := by
    by_contra h₁
    obtain ⟨j, hj⟩ := exists_isFirstDouble (a := fullExp α m) (i := i) (by
      rw [fullExp, Finsupp.add_apply, faceExp_apply]
      exact not_lt.mp h₁)
    exact h j hj
  constructor
  · ext i
    have := h' i
    rw [faceExp_apply]
    split_ifs with h₁ <;> rw [Finsupp.mem_support_iff] at h₁ <;> omega
  · refine Finset.disjoint_left.mpr fun i hi hm => ?_
    have := h' i
    rw [ite_eq_left hi] at this
    rw [Finsupp.mem_support_iff] at hm
    omega

omit [Fintype ι] in
theorem not_isFirstDouble {α ρ : Finset ι} (h : Disjoint α ρ) (i : ι) :
    ¬ IsFirstDouble (fullExp α (faceExp ρ)) i := by
  intro hi
  have h₁ := hi.1
  rw [fullExp, Finsupp.add_apply, faceExp_apply, faceExp_apply] at h₁
  have h₂ : i ∈ α → i ∉ ρ := fun h' => Finset.disjoint_left.mp h h'
  split_ifs at h₁ with h₃ h₄ <;> first | omega | exact h₂ h₃ h₄

end Coefficients

/-! ### Maps of twisted algebras -/

section Maps

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R] {B C : Type*} [CommRing B]
  [CommRing C] [Algebra R B] [Algebra R C]

/-- The map of exterior algebras that a map of algebras induces. -/
def extMap (e : B →ₐ[R] C) : ExtAlgebra ι B →ₐ[R] ExtAlgebra ι C :=
  AlgHom.mk' (TwistedAlgebra.map (extSigns ι) e.toRingHom) fun r f =>
    TwistedAlgebra.ext fun J => map_smul e r (f J)

theorem extMap_apply (e : B →ₐ[R] C) (f : ExtAlgebra ι B) (J : Finset ι) :
    extMap R e f J = e (f J) := rfl

theorem extMap_surjective {e : B →ₐ[R] C} (he : Function.Surjective e) :
    Function.Surjective (extMap (ι := ι) R e) := fun g =>
  ⟨fun J => (he (g J)).choose, TwistedAlgebra.ext fun J => (he (g J)).choose_spec⟩

theorem extMap_koszulD [Fintype ι] (e : B →ₐ[R] C) (v : ι → B) (f : ExtAlgebra ι B) :
    extMap R e (koszulD v f) = koszulD (fun i => e (v i)) (extMap R e f) := by
  refine TwistedAlgebra.ext fun J => ?_
  rw [extMap_apply, koszulD_apply, koszulD_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, extMap_apply, low, map_pow, map_neg, map_one, low]

/-- A map of algebras descends along a surjection. -/
def descend {A : Type*} [Ring A] [Algebra R A] {B' C' : Type*} [Ring B'] [Ring C'] [Algebra R B']
    [Algebra R C'] (f : A →ₐ[R] B') (hf : Function.Surjective f) (g : A →ₐ[R] C')
    (h : ∀ a, f a = 0 → g a = 0) : B' →ₐ[R] C' :=
  (Ideal.Quotient.liftₐ (RingHom.ker f) g h).comp
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom

theorem descend_apply {A : Type*} [Ring A] [Algebra R A] {B' C' : Type*} [Ring B'] [Ring C']
    [Algebra R B'] [Algebra R C'] (f : A →ₐ[R] B') (hf : Function.Surjective f) (g : A →ₐ[R] C')
    (h : ∀ a, f a = 0 → g a = 0) (a : A) : descend R f hf g h (f a) = g a := by
  have : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a) = Ideal.Quotient.mk _ a := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  exact (congrArg (Ideal.Quotient.liftₐ (RingHom.ker f) g h) this).trans rfl

end Maps

/-! ### Polynomials and squarefree polynomials -/

section Polynomials

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R]

variable (ι) in
/-- The map from the polynomial ring to the polynomials modulo the squares of the variables. -/
def squarefreePart : MvPolynomial ι R →ₐ[R] SquarefreeAlgebra ι R :=
  aeval (SquarefreeAlgebra.gen R)

theorem faceExp_tsub_single (ρ : Finset ι) (i : ι) :
    faceExp ρ - Finsupp.single i 1 = faceExp (ρ.erase i) := by
  ext j
  rw [Finsupp.tsub_apply, faceExp_apply, faceExp_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [notMem_erase, ite_true, ite_false]
    split_ifs <;> rfl
  · simp [h, mem_erase, Ne.symm h]

/-- The values of the squarefree part are the coefficients of the squarefree monomials. -/
theorem squarefreePart_apply (p : MvPolynomial ι R) (ρ : Finset ι) :
    squarefreePart ι R p ρ = p.coeff (faceExp ρ) := by
  induction p using MvPolynomial.induction_on generalizing ρ with
  | C a =>
    have h : squarefreePart ι R (C a) = a • 1 :=
      (aeval_C _ a).trans (Algebra.algebraMap_eq_smul_one a)
    have h' : (0 = faceExp ρ) ↔ ρ = ∅ := by
      rw [eq_comm, ← Finsupp.support_eq_empty, support_faceExp]
    rw [h, coeff_C, if_congr h' rfl rfl]
    change a • (if ρ = ∅ then (1 : R) else 0) = _
    rw [smul_ite, smul_eq_mul, mul_one, smul_zero]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hp, ← hq]
    rfl
  | mul_X p i hp =>
    have h : squarefreePart ι R (p * MvPolynomial.X i) =
        SquarefreeAlgebra.gen R i * squarefreePart ι R p := by
      rw [map_mul, mul_comm]
      congr 1
      exact aeval_X _ i
    rw [h, SquarefreeAlgebra.gen_mul_apply, coeff_mul_X', support_faceExp, faceExp_tsub_single, hp]

theorem squarefreePart_surjective [Fintype ι] : Function.Surjective (squarefreePart ι R) := by
  intro g
  refine ⟨∑ ρ, monomial (faceExp ρ) (g ρ), TwistedAlgebra.ext fun ρ => ?_⟩
  have h (τ : Finset ι) : faceExp τ = faceExp ρ ↔ τ = ρ :=
    ⟨fun h => by rw [← support_faceExp τ, h, support_faceExp], congrArg _⟩
  rw [squarefreePart_apply, coeff_sum]
  simp only [coeff_monomial, h]
  exact (sum_ite_eq' univ ρ g).trans (ite_eq_left (mem_univ ρ))

end Polynomials

/-! ### The reduction -/

section Reduction

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (R : Type*) [CommRing R]
  (K : PreAbstractSimplicialComplex ι)

/-- The coefficients of an element of the Koszul algebra of the polynomial ring. -/
def coefs (x : ExtAlgebra ι (MvPolynomial ι R)) (α : Finset ι) (m : ι →₀ ℕ) : R := (x α).coeff m

variable {R} in
theorem coefs_koszulD (x : ExtAlgebra ι (MvPolynomial ι R)) :
    coefs R (koszulD MvPolynomial.X x) = coefD (coefs R x) := by
  funext α m
  rw [coefs, koszulD_apply, coeff_sum, coefD]
  refine sum_congr rfl fun i _ => ?_
  have h : low (MvPolynomial ι R) i α = C (low R i α) := by
    rw [low, low, map_pow, map_neg, map_one]
  rw [h, coeff_C_mul, coeff_X_mul', mul_ite, mul_zero]
  rfl

omit [Fintype ι] in
variable {R} in
/-- The contraction is defined on polynomials. -/
theorem exists_coefs_eq_coefH (x : ExtAlgebra ι (MvPolynomial ι R)) :
    ∃ y : ExtAlgebra ι (MvPolynomial ι R), coefs R y = coefH (coefs R x) := by
  classical
  refine ⟨fun α => ∑ m ∈ α.biUnion fun i => (x (α.erase i)).support.image
    fun n => n - Finsupp.single i 1, monomial m (coefH (coefs R x) α m), ?_⟩
  funext α m
  refine (coeff_sum _ _ _).trans ?_
  simp only [coeff_monomial, sum_ite_eq']
  refine ite_eq_left_iff.mpr fun h => Eq.symm (sum_eq_zero fun i hi => ?_)
  split_ifs
  · have h₁ : coefs R x (α.erase i) (m + Finsupp.single i 1) = 0 :=
      notMem_support_iff.mp fun h' => h
        (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, h', add_tsub_cancel_right _ _⟩⟩)
    rw [h₁, mul_zero]
  · rfl

/-- **The Koszul algebra of the face ring** `R[K]`: the exterior algebra on `u i` over `R[K]` with
the differential `d (u i) = v i`. -/
abbrev FaceKoszul : Type _ := ExtAlgebra ι (K.StanleyReisnerRing R)

/-- The differential of the Koszul algebra of the face ring. -/
def faceKoszulDG : DGData R (FaceKoszul R K) :=
  koszulDG R fun i => stanleyReisnerMk R K.faceIdeal (MvPolynomial.X i)

/-- The map from the Koszul algebra of the polynomial ring to that of the face ring. -/
def polyToFace : ExtAlgebra ι (MvPolynomial ι R) →ₐ[R] FaceKoszul R K :=
  extMap R (stanleyReisnerMk R K.faceIdeal)

omit [Fintype ι] in
theorem polyToFace_surjective : Function.Surjective (polyToFace R K) :=
  extMap_surjective R (stanleyReisnerMk_surjective R K.faceIdeal)

/-- The map from the Koszul algebra of the polynomial ring to `R*(K)`. -/
def polyToModel : ExtAlgebra ι (MvPolynomial ι R) →ₐ[R] FaceModel R K :=
  (Ideal.Quotient.mkₐ R (faceModelIdeal R K)).comp (extMap R (squarefreePart ι R))

variable {R K}

omit [Fintype ι] in
theorem polyToFace_eq_zero_iff {x : ExtAlgebra ι (MvPolynomial ι R)} :
    polyToFace R K x = 0 ↔ ∀ α, ∀ m : ι →₀ ℕ, m.support ∈ augFaces K → coefs R x α m = 0 := by
  refine ⟨fun h α m hm => mk_eq_zero_iff_coeff.mp (congrFun h α) m hm, fun h => ?_⟩
  exact TwistedAlgebra.ext fun α => mk_eq_zero_iff_coeff.mpr fun m hm => h α m hm

omit [Fintype ι] in
theorem polyToModel_eq_zero_iff {x : ExtAlgebra ι (MvPolynomial ι R)} :
    polyToModel R K x = 0 ↔
      ∀ α, ∀ ρ ∈ augFaces K, Disjoint α ρ → coefs R x α (faceExp ρ) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  refine forall_congr' fun α => forall_congr' fun ρ => imp_congr_right fun _ => imp_congr_right
    fun _ => ?_
  exact Eq.congr_left (squarefreePart_apply R (x α) ρ)

theorem polyToFace_koszulD (x : ExtAlgebra ι (MvPolynomial ι R)) :
    polyToFace R K (koszulD MvPolynomial.X x) = (faceKoszulDG R K).d (polyToFace R K x) :=
  extMap_koszulD R _ _ _

theorem polyToModel_koszulD (x : ExtAlgebra ι (MvPolynomial ι R)) :
    polyToModel R K (koszulD MvPolynomial.X x) = (faceModelDG R K).d (polyToModel R K x) := by
  refine congrArg (Ideal.Quotient.mk (faceModelIdeal R K))
    ((extMap_koszulD R (squarefreePart ι R) MvPolynomial.X x).trans ?_)
  have : (fun i => squarefreePart ι R (MvPolynomial.X i)) = SquarefreeAlgebra.gen R :=
    funext fun i => aeval_X _ i
  rw [this]
  rfl

variable (R K)

omit [Fintype ι] in
theorem polyToModel_eq_zero_of {x : ExtAlgebra ι (MvPolynomial ι R)}
    (h : polyToFace R K x = 0) : polyToModel R K x = 0 :=
  polyToModel_eq_zero_iff.mpr fun α ρ hρ _ =>
    polyToFace_eq_zero_iff.mp h α (faceExp ρ) (by rwa [support_faceExp])

/-- **The quotient map** from the Koszul algebra of the face ring to `R*(K)`. -/
def faceReduction : FaceKoszul R K →ₐ[R] FaceModel R K :=
  descend R (polyToFace R K) (polyToFace_surjective R K) (polyToModel R K)
    fun _ h => polyToModel_eq_zero_of R K h

omit [Fintype ι] in
theorem faceReduction_polyToFace (x : ExtAlgebra ι (MvPolynomial ι R)) :
    faceReduction R K (polyToFace R K x) = polyToModel R K x := descend_apply _ _ _ _ _ _

theorem faceReduction_d (y : FaceKoszul R K) : faceReduction R K ((faceKoszulDG R K).d y) =
    (faceModelDG R K).d (faceReduction R K y) := by
  obtain ⟨x, rfl⟩ := polyToFace_surjective R K y
  rw [← polyToFace_koszulD, faceReduction_polyToFace, faceReduction_polyToFace, polyToModel_koszulD]

theorem faceReduction_surjective : Function.Surjective (faceReduction R K) := fun z => by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := extMap_surjective R (squarefreePart_surjective R) z
  exact ⟨polyToFace R K x, faceReduction_polyToFace R K x⟩

/-- **The kernel of the quotient map is acyclic.** -/
theorem exists_of_faceReduction_eq_zero (y : FaceKoszul R K) (hy : faceReduction R K y = 0)
    (hd : (faceKoszulDG R K).d y = 0) :
    ∃ z, faceReduction R K z = 0 ∧ (faceKoszulDG R K).d z = y := by
  obtain ⟨x, rfl⟩ := polyToFace_surjective R K y
  rw [faceReduction_polyToFace, polyToModel_eq_zero_iff] at hy
  rw [← polyToFace_koszulD, polyToFace_eq_zero_iff, coefs_koszulD] at hd
  obtain ⟨z, hz⟩ := exists_coefs_eq_coefH x
  refine ⟨polyToFace R K z, ?_, ?_⟩
  · rw [faceReduction_polyToFace, polyToModel_eq_zero_iff, hz]
    exact fun α ρ _ hd' => coefH_eq_zero (not_isFirstDouble hd')
  · rw [← polyToFace_koszulD, ← sub_eq_zero, ← map_sub, polyToFace_eq_zero_iff]
    intro α m hm
    have h₁ : coefs R (koszulD MvPolynomial.X z - x) α m =
        coefD (coefH (coefs R x)) α m - coefs R x α m := by
      rw [← hz, ← coefs_koszulD]
      exact MvPolynomial.coeff_sub ι m (koszulD MvPolynomial.X z α) (x α)
    rw [h₁, sub_eq_zero]
    clear h₁
    by_cases h : ∃ i, IsFirstDouble (fullExp α m) i
    · obtain ⟨i, hi⟩ := h
      rw [← coefD_coefH_add (c := coefs R x) hi, left_eq_add, coefH_eq hi, hd, mul_zero, ite_self]
      rwa [support_add_single hi.mem_support]
    · have h' := not_exists.mp h
      obtain ⟨h₂, h₃⟩ := exists_eq_faceExp h'
      rw [coefD_coefH_eq_zero h', h₂]
      exact (hy α _ hm h₃).symm

/-- **The quotient map is a quasi-isomorphism**: the cohomology ring of the Koszul algebra of the
face ring is that of the finite algebra `R*(K)`. -/
def faceReductionEquiv : (faceKoszulDG R K).Cohomology ≃ₐ[R] (faceModelDG R K).Cohomology :=
  (faceKoszulDG R K).cohomologyEquiv (faceModelDG R K) (faceReduction R K) (faceReduction_d R K)
    (faceReduction_surjective R K) (exists_of_faceReduction_eq_zero R K)

end Reduction

end TopComb.MomentAngleTor
