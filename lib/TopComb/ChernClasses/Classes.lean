module

public import TopComb.ChernClasses.EvenCohomology
public import TopComb.ChernClasses.MonicPolynomials
public import TopComb.ChernClasses.ProjectiveFrames

/-!
# The Chern classes of a complex vector bundle

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, given as a family of
projections, and `K` a commutative ring. By the Leray–Hirsch theorem there is exactly one polynomial
`C_E(T) = T^r + c_1 T^{r-1} + ⋯ + c_r` over the even cohomology of `X` with `C_E(x) = 0`, where
`x ∈ H²(P(E); K)` is the first Chern class of the dual of the tautological line bundle. Its
coefficients are the Chern classes `c_i(E) ∈ H^{2i}(X; K)`.

* `HasRank.chernPoly`: the polynomial `C_E(T)`, with `HasRank.eval_chernPoly : C_E(x) = 0` and the
  uniqueness `HasRank.eq_chernPoly`;
* `HasRank.chernClass`: the Chern classes, with `chernClass_zero`, `chernClass_of_lt` and
  `HasRank.chernPoly_eq`: `C_E(T) = ∑ c_i(E) T^{r-i}`;
* `HasRank.totalChern`: the total class `c(E) = C_E(1)`;
* `FiberMap.chernPoly_eq`, `FiberMap.chernClass_eq`: naturality for fibrewise isomorphisms;
* `chernPoly_trivial`, `chernClass_trivial`: trivial bundles;
* `HasRank.chernClass_one_of_line`: for a line bundle `L` the class `c_1(L)` is the negative of the
  class of the circle space `S(L)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Polynomial

namespace TopComb

/-- The variable of the polynomials. -/
local notation "𝐓" => Polynomial.X

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ} (K : Type) [CommRing K]

/-! ### The class `x` in the even cohomology -/

variable (E) in
/-- The class `x ∈ H²(P(E); K)` in the even cohomology. -/
def evenTaut : EvenCohomology K (TopCat.of E.Projective) := evenClass even_two (E.taut K)

variable (E) in
/-- The pullback `π^*` to the projective bundle. -/
def evenBase : EvenCohomology K (TopCat.of X) →+* EvenCohomology K (TopCat.of E.Projective) :=
  (evenMap (TopCat.ofHom E.toBase)).toRingHom

/-- The value of a polynomial of degree `< r` at `x`. -/
theorem val_eval₂_evenTaut {p : (EvenCohomology K (TopCat.of X))[X]}
    (hp : p.degree < (r : WithBot ℕ)) : (p.eval₂ (E.evenBase K) (E.evenTaut K)).val =
      ∑ i : Fin r, cohomologyRingMap (TopCat.ofHom E.toBase) (p.coeff i).val *
        cohomologyOf 2 (E.taut K) ^ i.1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : p = 0 := degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hp)
    rw [eval₂_zero, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  have hn : p.natDegree < r := by
    rcases eq_or_ne p 0 with rfl | h0
    · rwa [natDegree_zero]
    · exact (natDegree_lt_iff_degree_lt h0).2 hp
  have h := eval₂_eq_sum_range' (E.evenBase K) hn (E.evenTaut K)
  rw [h, map_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ EvenCohomology.val
    (E.evenBase K (p.coeff i) * E.evenTaut K ^ i)) r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow]
  rfl

variable {K}

/-- **Uniqueness.** A polynomial of degree less than `r` with the zero `x` vanishes. -/
theorem HasRank.eq_zero_of_eval (hr : E.HasRank r) {p : (EvenCohomology K (TopCat.of X))[X]}
    (hp : p.degree < (r : WithBot ℕ)) (h : p.eval₂ (E.evenBase K) (E.evenTaut K) = 0) : p = 0 := by
  have h₁ := (val_eval₂_evenTaut (E := E) K hp).symm.trans (congrArg EvenCohomology.val h)
  have h₂ := (hr.bijective_sum_taut K).1 (a₁ := fun i ↦ (p.coeff i).val) (a₂ := 0)
    (h₁.trans (by simp only [map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]))
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun i ↦ ?_)
  by_cases hi : i < r
  · exact EvenCohomology.val_injective (congrFun h₂ ⟨i, hi⟩)
  · exact coeff_eq_zero_of_degree_lt (hp.trans_le (Nat.cast_le.2 (not_lt.1 hi)))

variable (K)

/-- **Existence of the Chern classes.** -/
theorem HasRank.exists_relation (hr : E.HasRank r) :
    ∃ c : ∀ i : Fin r, CohomologyGroup K (TopCat.of X) (2 * (r - i.1)),
      (𝐓 ^ r + ∑ i : Fin r, C (evenClass (even_two_mul _) (c i)) * 𝐓 ^ i.1 :
        (EvenCohomology K (TopCat.of X))[X]).eval₂ (E.evenBase K) (E.evenTaut K) = 0 := by
  obtain ⟨a, ha⟩ := (hr.bijective_sum_taut K).2 (-(cohomologyOf 2 (E.taut K) ^ r))
  refine ⟨fun i ↦ a i (2 * (r - i.1)), EvenCohomology.val_injective ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, map_add, map_sum, map_zero, map_pow]
  change cohomologyOf 2 (E.taut K) ^ r + _ = 0
  rw [← neg_eq_zero, neg_add, ← ha, ← sub_eq_add_neg, sub_eq_zero]
  refine cohomologyRing_ext fun n ↦ ?_
  by_cases hn : n = 2 * r
  · subst hn
    rw [DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
    change _ = (cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf (2 * (r - i.1))
      (a i (2 * (r - i.1)))) * cohomologyOf 2 (E.taut K) ^ i.1 : CohomologyRing K _) (2 * r)
    rw [← cohomologyOf_degreePow, mul_homogeneous_apply (p := 2 * (r - i.1)) (by omega),
      mul_homogeneous_apply (p := 2 * (r - i.1)) (by omega), cohomologyRingMap_apply,
      cohomologyRingMap_apply, cohomologyOf_apply_same]
  · refine (congrArg (fun y : CohomologyRing K _ ↦ y n) ha).trans ?_
    rw [← cohomologyOf_degreePow, ← map_neg, cohomologyOf_apply_of_ne hn, DFinsupp.finsetSum_apply]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
    change (cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf (2 * (r - i.1))
      (a i (2 * (r - i.1)))) * cohomologyOf 2 (E.taut K) ^ i.1 : CohomologyRing K _) n = 0
    rw [← cohomologyOf_degreePow, cohomologyRingMap_of, cohomologyOf_mul (n := 2 * r) (by omega),
      cohomologyOf_apply_of_ne hn]

/-- **The Chern polynomial** `C_E(T) = T^r + c_1(E) T^{r-1} + ⋯ + c_r(E)`: the polynomial of rank
`r` over the even cohomology of the base with `C_E(x) = 0`. -/
def HasRank.chernPoly (hr : E.HasRank r) : (EvenCohomology K (TopCat.of X))[X] :=
  𝐓 ^ r + ∑ i : Fin r, C (evenClass (even_two_mul _) ((hr.exists_relation K).choose i)) * 𝐓 ^ i.1

variable (hr : E.HasRank r)

theorem HasRank.isMonicOfRank_chernPoly : IsMonicOfRank r (hr.chernPoly K) :=
  isMonicOfRank_add_sum _ _

/-- **The relation** `C_E(x) = 0` in the cohomology of the projective bundle. -/
theorem HasRank.eval_chernPoly :
    (hr.chernPoly K).eval₂ (E.evenBase K) (E.evenTaut K) = 0 :=
  (hr.exists_relation K).choose_spec

variable {K}

/-- **Uniqueness of the Chern polynomial.** -/
theorem HasRank.eq_chernPoly {p : (EvenCohomology K (TopCat.of X))[X]} (hp : IsMonicOfRank r p)
    (h : p.eval₂ (E.evenBase K) (E.evenTaut K) = 0) : p = hr.chernPoly K := by
  refine sub_eq_zero.1 (hr.eq_zero_of_eval (hp.sub (hr.isMonicOfRank_chernPoly K)) ?_)
  rw [eval₂_sub, h, hr.eval_chernPoly K, sub_zero]

variable (K)

/-! ### The classes -/

/-- **The total Chern class** `c(E) = 1 + c_1(E) + ⋯ + c_r(E)`, the value `C_E(1)`. -/
def HasRank.totalChern : EvenCohomology K (TopCat.of X) := (hr.chernPoly K).eval 1

/-- **The Chern classes** `c_i(E) ∈ H^{2i}(X; K)`, the homogeneous parts of the total class. -/
def HasRank.chernClass (i : ℕ) : CohomologyGroup K (TopCat.of X) (2 * i) :=
  (hr.totalChern K).val (2 * i)

theorem HasRank.totalChern_eq_sum : hr.totalChern K =
    1 + ∑ i : Fin r, evenClass (even_two_mul _) ((hr.exists_relation K).choose i) := by
  rw [totalChern, chernPoly, eval_add, eval_pow, eval_X, one_pow, eval_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

theorem HasRank.chernClass_sub (i : Fin r) :
    hr.chernClass K (r - i.1) = (hr.exists_relation K).choose i := by
  rw [chernClass, totalChern_eq_sum, map_add, DirectSum.add_apply, map_sum,
    DFinsupp.finsetSum_apply, Finset.sum_eq_single i, val_evenClass, cohomologyOf_apply_same,
    map_one, ← cohomologyOf_one, cohomologyOf_apply_of_ne (by omega), zero_add]
  · intro j _ hj
    rw [val_evenClass, cohomologyOf_apply_of_ne]
    have := Fin.val_ne_of_ne hj
    omega
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- The class `c_0(E)` is the unit. -/
@[simp] theorem HasRank.chernClass_zero : hr.chernClass K 0 = cohomologyOne := by
  rw [chernClass, totalChern_eq_sum, map_add, DirectSum.add_apply, map_sum,
    DFinsupp.finsetSum_apply, Finset.sum_eq_zero, add_zero, map_one, ← cohomologyOf_one]
  · exact cohomologyOf_apply_same _ _
  · intro j _
    rw [val_evenClass, cohomologyOf_apply_of_ne]
    omega

/-- The classes `c_i(E)` vanish for `i > r`. -/
theorem HasRank.chernClass_of_lt {i : ℕ} (hi : r < i) : hr.chernClass K i = 0 := by
  rw [chernClass, totalChern_eq_sum, map_add, DirectSum.add_apply, map_sum,
    DFinsupp.finsetSum_apply, Finset.sum_eq_zero, add_zero, map_one, ← cohomologyOf_one,
    cohomologyOf_apply_of_ne (by omega)]
  intro j _
  rw [val_evenClass, cohomologyOf_apply_of_ne]
  omega

/-- The Chern class `c_i(E)` in the even cohomology. -/
def HasRank.evenChern (i : ℕ) : EvenCohomology K (TopCat.of X) :=
  evenClass (even_two_mul i) (hr.chernClass K i)

@[simp] theorem HasRank.evenChern_zero : hr.evenChern K 0 = 1 :=
  (congrArg (evenClass _) (hr.chernClass_zero K)).trans evenClass_one

theorem HasRank.evenChern_of_lt {i : ℕ} (hi : r < i) : hr.evenChern K i = 0 := by
  rw [evenChern, chernClass_of_lt K hr hi, map_zero]

/-- The coefficients of the Chern polynomial are the Chern classes. -/
theorem HasRank.coeff_chernPoly {i : ℕ} (hi : i ≤ r) :
    (hr.chernPoly K).coeff (r - i) = hr.evenChern K i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [Nat.sub_zero, (hr.isMonicOfRank_chernPoly K).coeff_self, evenChern_zero]
  · obtain ⟨j, rfl⟩ : ∃ j : Fin r, i = r - j.1 := ⟨⟨r - i, by omega⟩, by simp only; omega⟩
    rw [evenChern, hr.chernClass_sub K j, chernPoly, coeff_add, coeff_X_pow, finsetSum_coeff,
      Finset.sum_eq_single j, coeff_C_mul_X_pow, ite_eq_right (by omega),
      ite_eq_left (by omega), zero_add]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right]
      have := Fin.val_ne_of_ne hk
      omega
    · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- **The Chern polynomial in terms of the classes**: `C_E(T) = ∑_{i ≤ r} c_i(E) T^{r-i}`. -/
theorem HasRank.chernPoly_eq : hr.chernPoly K =
    ∑ i ∈ Finset.range (r + 1), C (hr.evenChern K i) * 𝐓 ^ (r - i) := by
  rw [as_sum_range_C_mul_X_pow' (p := hr.chernPoly K) (n := r + 1), ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show r + 1 - 1 - i = r - i by omega, hr.coeff_chernPoly K hi']
  · exact Nat.lt_succ_iff.2 (natDegree_le_of_degree_le (hr.isMonicOfRank_chernPoly K).degree_le)

/-- The total class is the sum of the Chern classes. -/
theorem HasRank.totalChern_eq :
    hr.totalChern K = ∑ i ∈ Finset.range (r + 1), hr.evenChern K i := by
  rw [totalChern, chernPoly_eq, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]

/-- **Grothendieck's relation** `∑_{i ≤ r} π^*c_i(E) x^{r-i} = 0`. -/
theorem HasRank.sum_chernClass_eq_zero : ∑ i ∈ Finset.range (r + 1),
    cohomologyRingMap (TopCat.ofHom E.toBase) (cohomologyOf (2 * i) (hr.chernClass K i)) *
      cohomologyOf 2 (E.taut K) ^ (r - i) = 0 := by
  have h := congrArg EvenCohomology.val (hr.eval_chernPoly K)
  rw [chernPoly_eq, eval₂_finsetSum, map_sum, map_zero] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
  rfl

/-! ### Naturality -/

section Naturality

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')
  (hr' : E'.HasRank r)

include φ

theorem FiberMap.evenMap_evenTaut :
    evenMap (TopCat.ofHom φ.projMap) (E'.evenTaut K) = E.evenTaut K := by
  rw [evenTaut, evenMap_evenClass, φ.cohomologyMap_projMap]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem FiberMap.evenMap_evenBase (a : EvenCohomology K (TopCat.of Y)) :
    evenMap (TopCat.ofHom φ.projMap) (E'.evenBase K a) =
      E.evenBase K (evenMap (TopCat.ofHom g) a) := by
  change evenMap _ (evenMap _ a) = evenMap _ (evenMap _ a)
  rw [← evenMap_comp, ← evenMap_comp]
  exact congrArg (fun f ↦ evenMap (TopCat.ofHom f) a) φ.toBase_projMap

/-- **Naturality of the Chern polynomial.** -/
theorem FiberMap.chernPoly_eq :
    hr.chernPoly K = (hr'.chernPoly K).map (evenMap (TopCat.ofHom g)).toRingHom := by
  refine (hr.eq_chernPoly ((hr'.isMonicOfRank_chernPoly K).map _) ?_).symm
  have h := congrArg (evenMap (TopCat.ofHom φ.projMap)).toRingHom (hr'.eval_chernPoly K)
  rw [hom_eval₂, map_zero] at h
  rw [eval₂_map, ← h]
  refine congrArg₂ (fun f x ↦ eval₂ f x (hr'.chernPoly K)) (RingHom.ext fun a ↦ ?_)
    (φ.evenMap_evenTaut K).symm
  exact (φ.evenMap_evenBase K a).symm

theorem FiberMap.totalChern_eq :
    hr.totalChern K = evenMap (TopCat.ofHom g) (hr'.totalChern K) := by
  rw [HasRank.totalChern, φ.chernPoly_eq K hr hr', eval_map, HasRank.totalChern, eval]
  refine Eq.trans ?_ (hom_eval₂ _ _ (evenMap (TopCat.ofHom g)).toRingHom _).symm
  rw [RingHom.comp_id, map_one]

/-- **Naturality of the Chern classes** for a map of bundles that is an isomorphism on the
fibres. -/
theorem FiberMap.chernClass_eq (i : ℕ) :
    hr.chernClass K i = cohomologyMap (TopCat.ofHom g) (2 * i) (hr'.chernClass K i) := by
  rw [HasRank.chernClass, φ.totalChern_eq K hr hr', val_evenMap, cohomologyRingMap_apply]
  rfl

end Naturality

/-- The Chern classes of the pullback of a bundle. -/
theorem HasRank.chernClass_pullback {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) (i : ℕ) :
    (hr.pullback g).chernClass K i = cohomologyMap (TopCat.ofHom g) (2 * i) (hr.chernClass K i) :=
  (FiberMap.ofPullback E g).chernClass_eq K (hr.pullback g) hr i

/-! ### Trivial bundles and line bundles -/

/-- The positive Chern classes of a bundle that is trivialized vanish. -/
theorem HasRank.chernClass_of_trivialization {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (φ : FiberMap (.id X) E (trivial X W))
    (hW : finrank ℂ W = r) {i : ℕ} (hi : i ≠ 0) : hr.chernClass K i = 0 := by
  let ψ : FiberMap (.const X ()) (trivial X W) (trivial Unit W) :=
    ⟨.const X (.id ℂ W), fun _ _ _ ↦ (mem_fiber _).2 rfl, fun _ _ _ h ↦ h⟩
  have h : (trivial Unit W).HasRank r := hW ▸ hasRank_trivial
  rw [(ψ.comp φ).chernClass_eq K hr h i]
  have : Subsingleton (CohomologyGroup K (TopCat.of Unit) (2 * i)) :=
    subsingleton_cohomologyGroup_of_contractible K (TopCat.of Unit) (by omega)
  rw [Subsingleton.elim (h.chernClass K i) 0, map_zero]

/-- **The Chern classes of a trivial bundle.** -/
theorem chernClass_trivial {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (h : (trivial X W).HasRank r) (hW : finrank ℂ W = r) {i : ℕ}
    (hi : i ≠ 0) : h.chernClass K i = 0 :=
  h.chernClass_of_trivialization K (.id _) hW hi

/-- **The Chern polynomial of a trivial bundle** is `T^r`. -/
theorem chernPoly_trivial {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (h : (trivial X W).HasRank r) (hW : finrank ℂ W = r) :
    h.chernPoly K = 𝐓 ^ r := by
  rw [h.chernPoly_eq K, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, h.evenChern_zero K,
    C_1, one_mul, Nat.sub_zero]
  intro i _
  rw [HasRank.evenChern, chernClass_trivial K h hW (Nat.succ_ne_zero i), map_zero, C_0, zero_mul]

/-- **The first Chern class of a line bundle** is the negative of the class of the circle space
`S(L)`. -/
theorem HasRank.chernClass_one_of_line (h : E.HasRank 1) :
    h.chernClass K 1 = -h.sphClass K := by
  have h₁ : 𝐓 ^ 1 + C (evenClass (even_two_mul 1) (-h.sphClass K)) = h.chernPoly K := by
    refine h.eq_chernPoly ?_ ?_
    · rw [IsMonicOfRank, add_sub_cancel_left]
      exact degree_C_lt
    · rw [eval₂_add, eval₂_X_pow, eval₂_C, pow_one, evenTaut, h.taut_eq K]
      change _ + evenMap _ (evenClass _ (-h.sphClass K)) = 0
      rw [evenMap_evenClass, map_neg, map_neg]
      exact add_neg_cancel _
  have h₂ := h.coeff_chernPoly K le_rfl
  rw [← h₁, Nat.sub_self, coeff_add, coeff_C_zero, coeff_X_pow, ite_eq_right (by omega),
    zero_add] at h₂
  exact (evenClass_injective _ h₂).symm

end ComplexProjectionBundle

end TopComb
