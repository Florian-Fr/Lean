module

public import TopComb.StiefelWhitney.Classes
public import TopComb.Index.Products.Spheres

/-!
# Stiefel–Whitney classes of a map with a Leray–Hirsch class

Let `π : E → X` be a map and `t ∈ H¹(E; 𝔽₂)` a class such that every class of `E` is uniquely a sum
`∑_{i < r} π*(aᵢ) tⁱ` with classes `aᵢ` of `X` (`ProjectiveFibration E X r`). The projective bundle
of a vector bundle of rank `r` is an example. The classes `w_i ∈ Hⁱ(X; 𝔽₂)` are defined by the
relation `t^r + w₁ t^{r-1} + ⋯ + w_r = 0`. No vector bundle is needed, in particular no
embedding into a trivial bundle of finite rank, so the definition applies over classifying spaces.

* `ProjectiveFibration.sw`: the classes, with `w₀ = 1` and `w_i = 0` for `i > r`;
* `ProjectiveFibration.eq_poly`: the polynomial `∑ w_i T^{r-i}` is the only monic polynomial of
  degree `r` that vanishes at `t`;
* `ProjectiveFibration.pull_sw`: naturality;
* `ProjectiveFibration.sw_ofHasRank`: for the projective bundle of a vector bundle these are the
  Stiefel–Whitney classes of the bundle;
* `ProjectiveFibration.sw_eq_zero_of_section`: if there is a map `X × ℝP^j → E` over `X` that pulls
  `t` back to the generator of `H¹(ℝP^j; 𝔽₂)`, for example for a bundle with `j + 1` linearly
  independent sections, then `w_i = 0` for `i ≥ r - j`.

This is Grothendieck's definition; see A. Hatcher, *Vector Bundles and K-Theory*, Section 3.1.
-/

@[expose] public section

noncomputable section

open Module Polynomial
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

/-- The sum `∑_{i < r, i ≤ n} π*(aᵢ) tⁱ` in degree `n`. -/
def projectivePowerSum (π : C(E, X)) (t : H E 1) (r n : ℕ) :
    (∀ i : {i : Fin r // (i : ℕ) ≤ n}, H X (n - i.1)) →ₗ[F] H E n :=
  ∑ i : {i : Fin r // (i : ℕ) ≤ n},
    (cup (Nat.sub_add_cancel i.2)).flip (mono t i.1) ∘ₗ (pull π R (n - i.1)).hom ∘ₗ
      LinearMap.proj i

theorem projectivePowerSum_apply (π : C(E, X)) (t : H E 1) (r n : ℕ)
    (a : ∀ i : {i : Fin r // (i : ℕ) ≤ n}, H X (n - i.1)) :
    projectivePowerSum π t r n a = ∑ i : {i : Fin r // (i : ℕ) ≤ n},
      cup (Nat.sub_add_cancel i.2) (pull π R (n - i.1) (a i)) (mono t i.1) := by
  rw [projectivePowerSum, LinearMap.sum_apply]
  rfl

theorem projectivePowerSum_single (π : C(E, X)) (t : H E 1) (r n : ℕ)
    (i : {i : Fin r // (i : ℕ) ≤ n})
    (a : H X (n - i.1)) : projectivePowerSum π t r n (Pi.single i a) =
      cup (Nat.sub_add_cancel i.2) (pull π R (n - i.1) a) (mono t i.1) := by
  rw [projectivePowerSum_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, map_zero, LinearMap.zero_apply]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- The component of degree `n` of a sum `∑ π*(cᵢ) tⁱ`. -/
theorem sum_pullRing_mul_pow_apply (π : C(E, X)) (t : H E 1) {r : ℕ} (c : Fin r → HRing X) (n : ℕ) :
    (∑ i : Fin r, pullRing π (c i) * cls 1 t ^ (i : ℕ)) n =
      projectivePowerSum π t r n fun i ↦ c i.1 (n - i.1) := by
  rw [DFinsupp.finsetSum_apply, projectivePowerSum_apply]
  have h (i : Fin r) : (pullRing π (c i) * cls 1 t ^ (i : ℕ)) n =
      if h : (i : ℕ) ≤ n then cup (Nat.sub_add_cancel h)
        (pull π R (n - i) (c i (n - i))) (mono t i) else 0 := by
    rw [← cls_mono, mul_cls_apply]
    split_ifs
    · rw [pullRing_apply]
    · rfl
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij' (fun i _ ↦ ⟨i.1, (Finset.mem_filter.1 i.2).2⟩)
    (fun i _ ↦ ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (E X) in
/-- **A map `π : E → X` with a class `t ∈ H¹(E; 𝔽₂)`** whose powers `1, t, …, t^{r-1}` are a basis
of the cohomology of `E` over the cohomology of `X`. -/
structure ProjectiveFibration (r : ℕ) where
  /-- The map to the base. -/
  proj : C(E, X)
  /-- The class of degree one. -/
  taut : H E 1
  /-- The Leray–Hirsch isomorphism. -/
  bijective_sum : ∀ n, Function.Bijective (projectivePowerSum proj taut r n)

namespace ProjectiveFibration

/-- The Leray–Hirsch theorem for `ℝP^d` gives an example of rank `d + 1`. -/
def ofLerayHirsch {d : ℕ} (π : C(E, X)) (t : H E 1)
    (h : ∀ n, Function.Bijective (Bundle.lh π d t n)) : ProjectiveFibration E X (d + 1) where
  proj := π
  taut := t
  bijective_sum n := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ funext fun i ↦ ?_
      let j (i : {i : Fin (d + 1) // (i : ℕ) ≤ n}) : Bundle.Index d i.1 :=
        ⟨(), Nat.le_of_lt_succ i.1.2⟩
      let s : Bundle.Source X d n := ∑ i : {i : Fin (d + 1) // (i : ℕ) ≤ n},
        Bundle.single (Nat.add_sub_cancel' i.2) (j i) (a i)
      have hs : Bundle.lh π d t n s = 0 := by
        rw [← ha, projectivePowerSum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Bundle.lh_single _ _ _ _ _
      have h0 : s = 0 := (h n).1 (hs.trans (map_zero _).symm)
      have h1 : s ⟨⟨(i.1, n - i.1), Nat.add_sub_cancel' i.2⟩, j i⟩ = a i := by
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
        · exact Bundle.single_self _ _ _
        · intro k _ hk
          refine DirectSum.of_eq_of_ne _ _ _ fun h ↦ hk ?_
          have h2 : (i.1 : ℕ) = k.1 := congrArg (fun z : Bundle.J d n ↦ z.1.1.1) h
          exact Subtype.ext (Fin.ext h2.symm)
        · exact fun h ↦ (h (Finset.mem_univ i)).elim
      rw [← h1, h0]
      rfl
    · intro y
      obtain ⟨s, rfl⟩ := (h n).2 y
      induction s using Bundle.source_induction with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add s t hs ht =>
        obtain ⟨a, ha⟩ := hs
        obtain ⟨b, hb⟩ := ht
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | of_single p q h i a =>
        obtain rfl : q = n - p := by omega
        refine ⟨Pi.single ⟨⟨p, Nat.lt_succ_of_le i.2⟩, by simp only; omega⟩ a, ?_⟩
        rw [projectivePowerSum_single, Bundle.lh_single]

/-- The projective bundle of a vector bundle. -/
def ofHasRank {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {B : ProjectionBundle X V} {r : ℕ} (hr : B.HasRank r) :
    ProjectiveFibration B.Projective X r where
  proj := B.toBase
  taut := B.taut
  bijective_sum := hr.bijective_lhSum

variable {r : ℕ} (P : ProjectiveFibration E X r)

/-- The class `t` as an element of the cohomology ring. -/
def tautRing : HRing E := cls 1 P.taut

/-- The coefficients of a sum `∑_{i < r} π*(cᵢ) tⁱ` are determined by its value. -/
theorem coeff_unique {c c' : Fin r → HRing X}
    (h : ∑ i : Fin r, pullRing P.proj (c i) * P.tautRing ^ (i : ℕ) =
      ∑ i : Fin r, pullRing P.proj (c' i) * P.tautRing ^ (i : ℕ)) : c = c' := by
  refine funext fun i ↦ DFinsupp.ext fun q ↦ ?_
  have h1 := congrArg (fun z : HRing E ↦ z (q + i)) h
  simp only [tautRing, sum_pullRing_mul_pow_apply] at h1
  have h2 := congrFun ((P.bijective_sum (q + i)).1 h1) ⟨i, Nat.le_add_left _ _⟩
  have h3 : ∀ m, m = q → c i m = c' i m → c i q = c' i q := by
    rintro _ rfl h
    exact h
  exact h3 _ (Nat.add_sub_cancel q i) h2

/-- A class of degree `r` of `E` is a sum `∑_{i < r} π*(aᵢ) tⁱ` with classes `aᵢ` of degree
`r - i`. -/
theorem exists_coeff (y : H E r) : ∃ a : ∀ i : Fin r, H X (r - i),
    cls r y = ∑ i : Fin r, pullRing P.proj (cls (r - i) (a i)) * P.tautRing ^ (i : ℕ) := by
  obtain ⟨a, rfl⟩ := (P.bijective_sum r).2 y
  refine ⟨fun i ↦ a ⟨i, i.2.le⟩, ?_⟩
  rw [projectivePowerSum_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun i : Fin r ↦ i.2.le) _ _ fun i ↦ ?_
  rw [pullRing_cls, tautRing, ← cls_mono]
  exact (cls_mul (Nat.sub_add_cancel i.2) _ _).symm

/-! ### The classes -/

/-- The classes `aᵢ ∈ H^{r-i}(X; 𝔽₂)` with `t^r = ∑_{i < r} π*(aᵢ) tⁱ`. -/
def relationCoeff (i : Fin r) : H X (r - i) := (P.exists_coeff (mono P.taut r)).choose i

theorem taut_pow_eq : P.tautRing ^ r =
    ∑ i : Fin r, pullRing P.proj (cls (r - i) (P.relationCoeff i)) * P.tautRing ^ (i : ℕ) := by
  rw [tautRing, ← cls_mono]
  exact (P.exists_coeff (mono P.taut r)).choose_spec

/-- **The Stiefel–Whitney classes** `w_i ∈ Hⁱ(X; 𝔽₂)`: the coefficients of the relation
`t^r = ∑_{i ≥ 1} π*(w_i) t^{r-i}`, with `w₀ = 1` and `w_i = 0` for `i > r`. -/
def sw : (i : ℕ) → H X i
  | 0 => one X
  | i + 1 => if h : i + 1 ≤ r then
      (cls _ (P.relationCoeff ⟨r - (i + 1), by omega⟩) : HRing X) (i + 1) else 0

@[simp] theorem sw_zero : P.sw 0 = one X := rfl

theorem sw_eq_zero {i : ℕ} (hi : r < i) : P.sw i = 0 := by
  cases i with
  | zero => omega
  | succ i => exact dite_eq_right (by omega)

theorem cls_sw (i : Fin r) : cls (r - i) (P.sw (r - i)) = cls (r - i) (P.relationCoeff i) := by
  obtain ⟨j, hj⟩ : ∃ j, r - i = j + 1 := ⟨r - i - 1, by omega⟩
  have h : (⟨r - (j + 1), by omega⟩ : Fin r) = i := Fin.ext (by simp only; omega)
  have h1 : cls (j + 1) (P.sw (j + 1)) =
      cls (r - i) (P.relationCoeff i) := by
    rw [sw, dite_eq_left (by omega), h, ← cls_congr hj, cls_apply_same]
  rw [← h1, hj]

/-- The polynomial `∑_{i ≤ r} w_i T^{r-i}` with coefficients in the cohomology ring. -/
def poly : (HRing X)[X] :=
  ∑ i ∈ Finset.range (r + 1), C (cls i (P.sw i)) * Polynomial.X ^ (r - i)

theorem coeff_poly {k : ℕ} (hk : k ≤ r) : P.poly.coeff k = cls (r - k) (P.sw (r - k)) := by
  rw [poly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (r - k)]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
  · intro j hj hne
    have := Finset.mem_range.1 hj
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem natDegree_poly_le : P.poly.natDegree ≤ r :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem coeff_poly_rank : P.poly.coeff r = 1 := by
  rw [P.coeff_poly le_rfl, Nat.sub_self, sw_zero, cls_one]

/-- **The defining relation** `t^r + w₁ t^{r-1} + ⋯ + w_r = 0`. -/
theorem eval₂_poly : P.poly.eval₂ (pullRing P.proj) P.tautRing = 0 := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le P.natDegree_poly_le),
    Finset.sum_range_succ, P.coeff_poly_rank, map_one, one_mul, Finset.sum_range]
  have h : ∑ i : Fin r, pullRing P.proj (P.poly.coeff i) * P.tautRing ^ (i : ℕ) =
      P.tautRing ^ r := by
    rw [P.taut_pow_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [P.coeff_poly i.2.le, P.cls_sw]
  rw [h, hRing_add_self]

/-- A polynomial of degree less than `r` that vanishes at `t` is zero. -/
theorem eq_zero_of_eval₂ {q : (HRing X)[X]} (hq : ∀ i, r ≤ i → q.coeff i = 0)
    (h : q.eval₂ (pullRing P.proj) P.tautRing = 0) : q = 0 := by
  have hd : ∀ n ∈ q.support, n < r := fun n hn ↦ by
    by_contra h1
    exact Polynomial.mem_support_iff.1 hn (hq n (not_lt.1 h1))
  have h1 : (fun i : Fin r ↦ q.coeff i) = 0 := P.coeff_unique (by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.sum_subset (fun n hn ↦ Finset.mem_range.2 (hd n hn)) (fun n _ hn ↦ by
        rw [Polynomial.notMem_support_iff.1 hn, map_zero, zero_mul]), Finset.sum_range] at h
    simpa using h)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  by_cases hi : i < r
  · exact congrFun h1 ⟨i, hi⟩
  · exact hq i (not_lt.1 hi)

/-- **Uniqueness.** The polynomial of the classes `w_i` is the only polynomial of degree `r` with
leading coefficient one that vanishes at `t`. -/
theorem eq_poly {q : (HRing X)[X]} (hq : q.natDegree ≤ r) (h1 : q.coeff r = 1)
    (h : q.eval₂ (pullRing P.proj) P.tautRing = 0) : q = P.poly := by
  refine sub_eq_zero.1 (P.eq_zero_of_eval₂ (fun i hi ↦ ?_) ?_)
  · rw [Polynomial.coeff_sub]
    rcases hi.eq_or_lt with rfl | hi
    · rw [h1, P.coeff_poly_rank, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt (P.natDegree_poly_le.trans_lt hi), sub_self]
  · rw [Polynomial.eval₂_sub, h, P.eval₂_poly, sub_self]

/-- **Naturality.** Let `κ : E → E'` be a map over `g : X → X'` that pulls the class `t'` back to
`t`. Then `g*(w'_i) = w_i`. -/
theorem pull_sw {E' X' : Type} [TopologicalSpace E'] [TopologicalSpace X']
    {r' : ℕ} (P' : ProjectiveFibration E' X' r') (hr : r = r') (g : C(X, X')) (κ : C(E, E'))
    (hκ : P'.proj.comp κ = g.comp P.proj) (ht : pull κ R 1 P'.taut = P.taut) (i : ℕ) :
    pull g R i (P'.sw i) = P.sw i := by
  subst hr
  have h0 : P'.poly.map (pullRing g) = P.poly := by
    refine P.eq_poly (Polynomial.natDegree_map_le.trans P'.natDegree_poly_le) ?_ ?_
    · rw [Polynomial.coeff_map, P'.coeff_poly_rank, map_one]
    · have h : (pullRing κ).comp (pullRing P'.proj) = (pullRing P.proj).comp (pullRing g) :=
        RingHom.ext fun z ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← pullRing_comp, ← pullRing_comp, hκ]
      have h1 := congrArg (pullRing κ) P'.eval₂_poly
      rwa [Polynomial.hom_eval₂, h, tautRing, pullRing_cls, ht, map_zero,
        ← Polynomial.eval₂_map] at h1
  by_cases hi : i ≤ r
  · have h1 := congrArg (fun q ↦ q.coeff (r - i)) h0
    simp only [Polynomial.coeff_map, P.coeff_poly (Nat.sub_le r i),
      P'.coeff_poly (Nat.sub_le r i), pullRing_cls] at h1
    rw [Nat.sub_sub_self hi] at h1
    exact cls_injective i h1
  · rw [P.sw_eq_zero (not_le.1 hi), P'.sw_eq_zero (not_le.1 hi), map_zero]

/-- **Comparison with vector bundles.** The classes of the projective bundle of a vector bundle are
the Stiefel–Whitney classes of the bundle. -/
theorem sw_ofHasRank {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {B : ProjectionBundle X V} (hr : B.HasRank r) (i : ℕ) :
    (ofHasRank hr).sw i = hr.sw i := by
  have h : hr.swPoly = (ofHasRank hr).poly := (ofHasRank hr).eq_poly hr.natDegree_swPoly_le
    hr.coeff_swPoly_rank hr.eval₂_swPoly
  by_cases hi : i ≤ r
  · have h1 := congrArg (fun q ↦ q.coeff (r - i)) h
    simp only [hr.coeff_swPoly (Nat.sub_le r i),
      (ofHasRank hr).coeff_poly (Nat.sub_le r i)] at h1
    rw [Nat.sub_sub_self hi] at h1
    exact (cls_injective i h1).symm
  · rw [hr.sw_eq_zero (not_le.1 hi), sw_eq_zero _ (not_le.1 hi)]

/-! ### Trivial summands -/

/-- The projection `X × ℝP^j → X` with the generator of `H¹(ℝP^j; 𝔽₂)`. -/
def ofProd (X : Type) [TopologicalSpace X] (j : ℕ) : ProjectiveFibration (X × RP j) X (j + 1) :=
  .ofLerayHirsch .fst (pull .snd R 1 (antipodalClass j)) (Bundle.bijective_lh _ _ _ fun b ↦ by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,
      { toFun := fun z ↦ ⟨(z.1.1, z.2), Set.mem_univ _⟩
        invFun := fun z ↦ (⟨z.1.1, Set.mem_univ _⟩, z.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ ↦ rfl, fun x ↦ ?_⟩
    rw [← pull_comp]
    exact pull_id _)

/-- **Vanishing.** Let `σ : X × ℝP^j → E` be a map over `X` that pulls `t` back to the generator of
`H¹(ℝP^j; 𝔽₂)`. Then `w_i = 0` for `i ≥ r - j`. -/
theorem sw_eq_zero_of_section {j : ℕ} (σ : C(X × RP j, E)) (hσ : P.proj.comp σ = .fst)
    (ht : pull σ R 1 P.taut = pull .snd R 1 (antipodalClass j)) {i : ℕ} (hi : r ≤ i + j) :
    P.sw i = 0 := by
  by_cases hir : i ≤ r
  swap
  · exact P.sw_eq_zero (not_le.1 hir)
  let Q := ofProd X j
  have hpow (n : ℕ) (hn : j < n) : Q.tautRing ^ n = 0 := by
    have h : Q.tautRing ^ (j + 1) = 0 := by
      change cls 1 (pull .snd R 1 (antipodalClass j)) ^ (j + 1) = 0
      rw [← cls_mono, ← pull_mono, Products.mono_antipodalClass_succ, map_zero, map_zero]
    rw [← Nat.add_sub_of_le (Nat.succ_le_of_lt hn), pow_add, h, zero_mul]
  have h1 := congrArg (pullRing σ) P.eval₂_poly
  have h2 : (pullRing σ).comp (pullRing P.proj) = pullRing Q.proj := RingHom.ext fun z ↦ by
    rw [RingHom.comp_apply, ← pullRing_comp, hσ]
    rfl
  rw [Polynomial.hom_eval₂, h2, tautRing, pullRing_cls, ht, map_zero,
    Polynomial.eval₂_eq_sum_range' (n := r + (j + 1)) _ (by have := P.natDegree_poly_le; omega),
    ← Finset.sum_subset (Finset.range_mono (Nat.le_add_left (j + 1) r)) fun n _ hn ↦ by
      change _ * Q.tautRing ^ n = 0
      rw [hpow n (by simpa using hn), mul_zero], Finset.sum_range] at h1
  have h3 : (fun k : Fin (j + 1) ↦ P.poly.coeff k) = 0 := Q.coeff_unique (h1.trans (by simp))
  have h4 := congrFun h3 ⟨r - i, by omega⟩
  simp only [P.coeff_poly (Nat.sub_le r i), Pi.zero_apply] at h4
  rw [Nat.sub_sub_self hir] at h4
  exact cls_injective i (h4.trans (map_zero _).symm)

end ProjectiveFibration

end TopComb
