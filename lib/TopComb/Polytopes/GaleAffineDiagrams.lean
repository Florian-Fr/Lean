module

public import TopComb.Polytopes.GaleDiagrams
import TopComb.Configuration.Flats
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Affine Gale diagrams

A vector `g ≠ 0` of a Gale diagram in `ℝ × A` whose first coordinate is not zero is a positive or
negative multiple of a vector `(1, a)`. So, up to positive factors, a Gale diagram can be given by
points `a i` of the space `A` with signs `ε i`, where the sign `0` stands for the zero vector. This
is an *affine Gale diagram*; its dimension is smaller by one. The points with sign `0` are the
*special* points.

## Main definitions

* `signedLift ε a`: the vectors `ε i • (1, a i)` in `ℝ × A`.
* `IsAffineGaleDiagram x ε a`: these vectors are a Gale diagram of the points `x i`.

## Main results

* `IsGaleDiagram.exists_isAffineGaleDiagram`: every spanning Gale diagram in a space of dimension
  `m + 1` gives an affine Gale diagram in dimension `m`.
* `IsAffineGaleDiagram.isFaceSet_iff`: **the face criterion**: the points `x i`, `i ∈ J`, are the
  points on a face if and only if the relative interiors of the convex hulls of the positive and of
  the negative points `a i`, `i ∉ J`, intersect, or all points `a i`, `i ∉ J`, are special.
* `exists_isAffineGaleDiagram_iff`: **the characterization of the affine Gale diagrams of
  polytopes** by the oriented hyperplanes that are spanned by points of the diagram;
  `exists_isAffineGaleDiagram_iff_forall` is the version for all open halfspaces, and
  `exists_isAffineGaleDiagram_iff_of_subsingleton` is the version for diagrams of dimension zero.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.4.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

variable {ι : Type*}

/-! ### The vectors of a signed point configuration -/

section Lift

variable {A : Type*} [AddCommGroup A] [Module ℝ A] {ε : ι → SignType} {a : ι → A} {X : ι → SignType}

/-- The vectors `ε i • (1, a i)` for points `a i` with signs `ε i`. -/
def signedLift (ε : ι → SignType) (a : ι → A) (i : ι) : ℝ × A := (ε i : ℝ) • ((1 : ℝ), a i)

theorem signedLift_eq_zero_iff {i : ι} : signedLift ε a i = 0 ↔ ε i = 0 := by
  have h : ((1 : ℝ), a i) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  rw [signedLift, smul_eq_zero, or_iff_left h]
  cases ε i <;> simp

private theorem sign_cast (s : SignType) : SignType.sign (s : ℝ) = s := by cases s <;> simp

/-- The covectors of the vectors `ε i • (1, a i)` are the products of the signs `ε i` with the signs
of the values of the affine functions at the points `a i`. -/
theorem mem_covectors_signedLift [Finite ι] : X ∈ (ofVectors ℝ (signedLift ε a)).covectors ↔
    ∃ f : A →ᵃ[ℝ] ℝ, ∀ i, ε i * SignType.sign (f (a i)) = X i := by
  rw [mem_covectors_ofVectors]
  simp only [signedLift, map_smul, smul_eq_mul, sign_mul, sign_cast]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf⟩ := mem_values_one_prod.1
      (apply_mem_values (fun i => ((1 : ℝ), a i)) g)
    exact ⟨f, fun i => by rw [hf, hg]⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := mem_values.1 (mem_values_one_prod.2 ⟨f, fun i => (rfl : f (a i) = _)⟩)
    exact ⟨g, fun i => by rw [hg, hf]⟩

theorem mem_span_one_prod_iff {S : Set ι} {p : A} :
    ((1 : ℝ), p) ∈ Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' S) ↔
      p ∈ affineSpan ℝ (a '' S) := by
  have h := Configuration.homogenize_mem_span_iff (K := ℝ) (0 : A) (a '' S) p
  simpa only [Configuration.homogenize, vsub_eq_sub, sub_zero, image_image] using h

theorem span_signedLift : Submodule.span ℝ (range (signedLift ε a)) =
    Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' {i | ε i ≠ 0}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    by_cases hi : ε i = 0
    · rw [signedLift_eq_zero_iff.2 hi]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    have h1 : (ε i : ℝ) • signedLift ε a i = ((1 : ℝ), a i) := by
      have h2 : ((ε i : ℝ) * (ε i : ℝ)) = 1 := by
        have : ε i ≠ 0 := hi
        revert this
        cases ε i <;> simp
      rw [signedLift, smul_smul, h2, one_smul]
    dsimp only
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If the points that are not special span the affine space `A`, then the vectors span `ℝ × A`. -/
theorem span_signedLift_eq_top (h : affineSpan ℝ (a '' {i | ε i ≠ 0}) = ⊤) :
    Submodule.span ℝ (range (signedLift ε a)) = ⊤ := by
  rw [span_signedLift, eq_top_iff]
  have h1 : ∀ p : A, ((1 : ℝ), p) ∈
      Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' {i | ε i ≠ 0}) := fun p =>
    mem_span_one_prod_iff.2 (h ▸ AffineSubspace.mem_top ℝ A p)
  rintro ⟨t, p⟩ -
  have h2 := add_mem (Submodule.smul_mem _ (t - 1) (h1 0)) (h1 p)
  simpa using h2

end Lift

/-! ### Affine Gale diagrams -/

variable [Fintype ι]

section Algebra

variable {A E W : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup W] [Module ℝ W] {ε : ι → SignType} {a : ι → A} {x : ι → E} {g : ι → W}

/-- **Affine Gale diagrams** (G. M. Ziegler, *Lectures on Polytopes*, Definition 6.17): points `a i`
with signs `ε i` are an affine Gale diagram of the points `x i` if the vectors `ε i • (1, a i)` are
a Gale diagram. The points with sign `0` are the special points; they represent zero vectors. -/
def IsAffineGaleDiagram (x : ι → E) (ε : ι → SignType) (a : ι → A) : Prop :=
  IsGaleDiagram x (signedLift ε a)

/-- **From linear to affine Gale diagrams**: let `L` be a linear isomorphism of `W` with `ℝ × A`
such that the first coordinates of `L (g i)` are not zero unless `g i = 0`. Then the signs and the
quotients of the coordinates are an affine Gale diagram. -/
theorem isAffineGaleDiagram_iff_of_linearEquiv (L : W ≃ₗ[ℝ] ℝ × A)
    (hL : ∀ i, (L (g i)).1 = 0 → g i = 0) :
    IsAffineGaleDiagram x (fun i => SignType.sign (L (g i)).1)
      (fun i => ((L (g i)).1)⁻¹ • (L (g i)).2) ↔ IsGaleDiagram x g := by
  let c : ι → ℝ := fun i => if (L (g i)).1 = 0 then 1 else |(L (g i)).1|⁻¹
  have hc : ∀ i, 0 < c i := fun i => by
    dsimp only [c]
    split_ifs with h
    · exact one_pos
    · exact inv_pos.2 (abs_pos.2 h)
  rw [IsAffineGaleDiagram, ← isGaleDiagram_comp_iff (g := g) L.injective (L := L.toLinearMap),
    ← isGaleDiagram_smul_iff (g := L.toLinearMap ∘ g) hc]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  change _ = c i • L (g i)
  by_cases h : (L (g i)).1 = 0
  · rw [hL i h, map_zero, smul_zero, signedLift_eq_zero_iff, hL i h, map_zero]
    exact sign_zero
  · have h0 : (L (g i)).1 ≠ 0 := h
    have h1 : c i = |(L (g i)).1|⁻¹ := ite_eq_right h
    have h2 : ((SignType.sign (L (g i)).1 : SignType) : ℝ) = |(L (g i)).1|⁻¹ * (L (g i)).1 := by
      rcases h0.lt_or_gt with h3 | h3
      · rw [sign_neg h3, abs_of_neg h3, inv_neg, neg_mul, inv_mul_cancel₀ h]
        simp
      · rw [sign_pos h3, abs_of_pos h3, inv_mul_cancel₀ h]
        simp
    rw [signedLift, h1, h2]
    ext
    · simp
    · simp [smul_smul, mul_assoc, mul_inv_cancel₀ h]

/-- **Existence of affine Gale diagrams**: if `g` is a Gale diagram in a space of dimension `m + 1`,
then there is an affine Gale diagram in dimension `m`, whose special points are the zero vectors of
`g`. -/
theorem IsGaleDiagram.exists_isAffineGaleDiagram [FiniteDimensional ℝ W] {m : ℕ}
    (hg : IsGaleDiagram x g) (hm : finrank ℝ W = m + 1) :
    ∃ (ε : ι → SignType) (a : ι → EuclideanSpace ℝ (Fin m)), (∀ i, ε i = 0 ↔ g i = 0) ∧
      IsAffineGaleDiagram x ε a := by
  -- a functional that is not zero on the nonzero vectors
  obtain ⟨y, hy0, hy⟩ : ∃ y : W →ₗ[ℝ] ℝ, y ≠ 0 ∧ ∀ i, y (g i) = 0 → g i = 0 := by
    have : Nontrivial W := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    let v : Option {i // g i ≠ 0} → W := fun o => o.elim w fun i => g i
    have hv : ∀ o, v o ≠ 0 := by
      rintro (_ | i)
      exacts [hw, i.2]
    obtain ⟨y, hy⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv
    refine ⟨y, fun h => hy none (by rw [h]; rfl), fun i hi => ?_⟩
    by_contra h
    exact hy (some ⟨i, h⟩) hi
  have hker : finrank ℝ (LinearMap.ker y) = m := by
    have h2 := y.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hy0), finrank_top, finrank_self, hm] at h2
    omega
  obtain ⟨w, hw⟩ := LinearMap.surjective hy0 1
  let K : LinearMap.ker y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_euclideanSpace_fin])
  let q : W →ₗ[ℝ] LinearMap.ker y := LinearMap.codRestrict _ (LinearMap.id - y.smulRight w)
    fun v => by simp [hw]
  let L' : W →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin m) := y.prod (K.toLinearMap ∘ₗ q)
  have hL' : Function.Injective L' := by
    refine LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun v hv => ?_)
    have h1 : y v = 0 := congrArg Prod.fst hv
    have h2 : q v = 0 := K.injective ((congrArg Prod.snd hv).trans (map_zero K).symm)
    have h3 := congrArg Subtype.val h2
    change v - y v • w = 0 at h3
    rwa [h1, zero_smul, sub_zero] at h3
  let L : W ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin m) := LinearEquiv.ofInjectiveOfFinrankEq L' hL'
    (by rw [hm, finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm])
  have hL : ∀ v, (L v).1 = y v := fun v => rfl
  refine ⟨_, _, fun i => ?_, (isAffineGaleDiagram_iff_of_linearEquiv L fun i hi => ?_).2 hg⟩
  · rw [sign_eq_zero_iff, hL]
    exact ⟨hy i, fun h => by rw [h, map_zero]⟩
  · exact hy i hi

end Algebra

section Normed

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ι → SignType} {a : ι → A} {x : ι → E}

/-- **The face criterion for affine Gale diagrams** (G. M. Ziegler, *Lectures on Polytopes*,
Section 6.4): the points `x i`, `i ∈ J`, are the points on a face of the convex hull if and only if
the relative interiors of the convex hulls of the positive points `a i`, `i ∉ J`, and of the
negative points `a i`, `i ∉ J`, intersect, or all points `a i`, `i ∉ J`, are special. -/
theorem IsAffineGaleDiagram.isFaceSet_iff [FiniteDimensional ℝ A] (h : IsAffineGaleDiagram x ε a)
    {J : Set ι} : (pointMatroid x).IsFaceSet J ↔ (∀ i ∉ J, ε i = 0) ∨
      (intrinsicInterior ℝ (convexHull ℝ (a '' {i | i ∉ J ∧ ε i = 1})) ∩
        intrinsicInterior ℝ (convexHull ℝ (a '' {i | i ∉ J ∧ ε i = -1}))).Nonempty := by
  classical
  have key : ∀ (s : SignType) (p : A),
      p ∈ intrinsicInterior ℝ (convexHull ℝ (a '' {i | i ∉ J ∧ ε i = s})) ↔
        ∃ w, Subdivisions.IsRep a w p ∧ ∀ i, w i ≠ 0 ↔ i ∉ J ∧ ε i = s := fun s p => by
    have h1 := Subdivisions.mem_intrinsicInterior_convexHull_iff (a := a) (x := p)
      (C := {i | i ∉ J ∧ ε i = s}.toFinset)
    rw [coe_toFinset] at h1
    simpa only [mem_toFinset, mem_ofPred_eq] using h1
  have hsum : ∀ c : ι → ℝ, ∑ i, c i • signedLift ε a i = 0 ↔
      ∑ i, c i * (ε i : ℝ) = 0 ∧ ∑ i, (c i * (ε i : ℝ)) • a i = 0 := fun c => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    simp [signedLift, smul_smul]
  rw [h.isFaceSet_iff_exists_pos]
  simp only [hsum]
  constructor
  · rintro ⟨c, hJ, hJ', h1, h2⟩
    refine or_iff_not_imp_left.2 fun hne => ?_
    push Not at hne
    obtain ⟨j, hj, hεj⟩ := hne
    -- the positive and the negative parts of the coefficients
    let w : SignType → ι → ℝ := fun s i => if ε i = s then c i else 0
    have hsplit : ∀ i, c i * (ε i : ℝ) = w 1 i - w (-1) i := fun i => by
      dsimp only [w]
      cases ε i <;> simp
    have hnn : ∀ s i, 0 ≤ w s i := fun s i => by
      dsimp only [w]
      split_ifs with h
      · by_cases hi : i ∈ J
        · exact (hJ i hi).ge
        · exact (hJ' i hi).le
      · exact le_rfl
    have hpos : ∀ s, s ≠ 0 → ∀ i, w s i ≠ 0 ↔ i ∉ J ∧ ε i = s := fun s _ i => by
      dsimp only [w]
      by_cases hi : ε i = s
      · rw [ite_eq_left hi, and_iff_left hi]
        exact ⟨fun h hiJ => h (hJ i hiJ), fun hiJ => (hJ' i hiJ).ne'⟩
      · simp [hi]
    simp only [hsplit, Finset.sum_sub_distrib, sub_smul, sub_eq_zero] at h1 h2
    have hjw : 0 < ∑ i, w (ε j) i := Finset.sum_pos' (fun i _ => hnn _ i)
      ⟨j, Finset.mem_univ j, (hnn _ j).lt_of_ne ((hpos _ hεj j).2 ⟨hj, rfl⟩).symm⟩
    have hΛ : 0 < ∑ i, w 1 i := by
      revert hεj hjw
      cases ε j with
      | zero => exact fun h => absurd rfl h
      | pos => exact fun _ h => h
      | neg => exact fun _ h => h1 ▸ h
    refine ⟨(∑ i, w 1 i)⁻¹ • ∑ i, w 1 i • a i, (key _ _).2 ?_, (key _ _).2 ?_⟩
    · refine ⟨fun i => (∑ i, w 1 i)⁻¹ * w 1 i,
        ⟨fun i => mul_nonneg (inv_nonneg.2 hΛ.le) (hnn 1 i), ?_, ?_⟩, fun i => ?_⟩
      · rw [← Finset.mul_sum, inv_mul_cancel₀ hΛ.ne']
      · simp only [mul_smul, Finset.smul_sum]
      · rw [mul_ne_zero_iff, and_iff_right (inv_pos.2 hΛ).ne', hpos 1 (by decide)]
    · refine ⟨fun i => (∑ i, w 1 i)⁻¹ * w (-1) i,
        ⟨fun i => mul_nonneg (inv_nonneg.2 hΛ.le) (hnn (-1) i), ?_, ?_⟩, fun i => ?_⟩
      · rw [← Finset.mul_sum, ← h1, inv_mul_cancel₀ hΛ.ne']
      · rw [h2]
        simp only [mul_smul, Finset.smul_sum]
      · rw [mul_ne_zero_iff, and_iff_right (inv_pos.2 hΛ).ne', hpos (-1) (by decide)]
  · rintro (h0 | ⟨p, hp, hp'⟩)
    · refine ⟨fun i => if i ∈ J then 0 else 1, fun i hi => ite_eq_left hi,
        fun i hi => one_pos.trans_eq (ite_eq_right hi).symm, ?_⟩
      have h1 : ∀ i, (if i ∈ J then 0 else 1 : ℝ) * (ε i : ℝ) = 0 := fun i => by
        by_cases hi : i ∈ J
        · rw [ite_eq_left hi, zero_mul]
        · simp [h0 i hi]
      simp [h1]
    · obtain ⟨w, hw, hwJ⟩ := (key _ _).1 hp
      obtain ⟨w', hw', hwJ'⟩ := (key _ _).1 hp'
      let c : ι → ℝ := fun i => if i ∈ J then 0 else if ε i = 0 then 1 else w i + w' i
      have hc : ∀ i, c i * (ε i : ℝ) = w i - w' i := fun i => by
        have h1 := not_iff_not.2 (hwJ i)
        have h2 := not_iff_not.2 (hwJ' i)
        rw [not_not] at h1 h2
        dsimp only [c]
        by_cases hi : i ∈ J
        · rw [ite_eq_left hi, zero_mul, h1.2 fun h => h.1 hi, h2.2 fun h => h.1 hi, sub_zero]
        · rw [ite_eq_right hi]
          revert h1 h2
          cases ε i with
          | zero => exact fun h1 h2 => by simp [h1.2 (by simp), h2.2 (by simp)]
          | pos => exact fun h1 h2 => by simp [h2.2 (by simp)]
          | neg => exact fun h1 h2 => by simp [h1.2 (by simp)]
      refine ⟨c, fun i hi => ite_eq_left hi, fun i hi => ?_, ?_, ?_⟩
      · dsimp only [c]
        rw [ite_eq_right hi]
        split_ifs with h0
        · exact one_pos
        · rcases SignType.trichotomy (ε i) with h1 | h1 | h1
          · exact add_pos_of_nonneg_of_pos (hw.nonneg i)
              ((hw'.nonneg i).lt_of_ne ((hwJ' i).2 ⟨hi, h1⟩).symm)
          · exact absurd h1 h0
          · exact add_pos_of_pos_of_nonneg
              ((hw.nonneg i).lt_of_ne ((hwJ i).2 ⟨hi, h1⟩).symm) (hw'.nonneg i)
      · simp only [hc, Finset.sum_sub_distrib, hw.sum_eq, hw'.sum_eq, sub_self]
      · simp only [hc, sub_smul, Finset.sum_sub_distrib, hw.sum_smul, hw'.sum_smul, sub_self]

/-! ### Affine Gale diagrams of polytopes -/

omit [Fintype ι] in
/-- The kernel of the linear functional that belongs to a nonconstant affine function is spanned by
points of a configuration if and only if the zero set of the function is. -/
theorem span_eq_ker_iff {A : Type*} [AddCommGroup A] [Module ℝ A] {a : ι → A} {S : Set ι}
    {φ : ℝ × A →ₗ[ℝ] ℝ} {f : A →ᵃ[ℝ] ℝ} (hf : ∀ p, φ (1, p) = f p) (hz : ∃ p, f p = 0) :
    Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' S) = LinearMap.ker φ ↔
      (affineSpan ℝ (a '' S) : Set A) = {p | f p = 0} := by
  constructor
  · intro h
    ext p
    rw [SetLike.mem_coe, ← mem_span_one_prod_iff, h, LinearMap.mem_ker, hf, mem_ofPred_eq]
  · intro h
    have key : ∀ p, ((1 : ℝ), p) ∈ Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' S) ↔
        φ (1, p) = 0 := fun p => by
      rw [mem_span_one_prod_iff, hf, ← SetLike.mem_coe, h, mem_ofPred_eq]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact (key _).1 (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rintro ⟨t, p⟩ htp
      rw [LinearMap.mem_ker] at htp
      obtain ⟨z, hz⟩ := hz
      rw [← hf] at hz
      have h1 : (t, p) = ((1 : ℝ), p + (1 - t) • z) + (t - 1) • ((1 : ℝ), z) := by
        ext
        · simp
        · change p = p + (1 - t) • z + (t - 1) • z
          rw [add_assoc, ← add_smul, sub_add_sub_cancel', sub_self, zero_smul, add_zero]
      have h2 : ((1 : ℝ), p + (1 - t) • z) ∈
          Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' S) := by
        rw [key]
        have h3 := congrArg φ h1
        rwa [htp, map_add, map_smul, hz, smul_zero, add_zero, eq_comm] at h3
      rw [h1]
      exact add_mem h2 (Submodule.smul_mem _ _ ((key z).2 hz))

variable {d : ℕ}

/-- **The characterization of affine Gale diagrams of polytopes by halfspaces.** Suppose that the
nonspecial points among the `n` points `a i` span an affine space of dimension `m = n - d - 2`. The
signed points are an affine Gale diagram of a `d`-dimensional polytope with `n` vertices if and only
if for every affine function that is not zero at some nonspecial point there are at least two
indices `i` such that `ε i` is the sign of the function at `a i`. -/
theorem exists_isAffineGaleDiagram_iff_forall [FiniteDimensional ℝ A]
    (ha : affineSpan ℝ (a '' {i | ε i ≠ 0}) = ⊤) (hd : finrank ℝ A + d + 2 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsAffineGaleDiagram x ε a) ↔ ∀ f : A →ᵃ[ℝ] ℝ, (∃ i, ε i ≠ 0 ∧ f (a i) ≠ 0) →
        2 ≤ {i | ε i * SignType.sign (f (a i)) = 1}.ncard := by
  have hd' : finrank ℝ (Submodule.span ℝ (range (signedLift ε a))) + d + 1 = Fintype.card ι := by
    rw [span_signedLift_eq_top ha, finrank_top, finrank_prod, finrank_self]
    omega
  refine (exists_isGaleDiagram_iff hd').trans ⟨fun h f hf => ?_, fun h C hC => ?_⟩
  · obtain ⟨i, hi, hfi⟩ := hf
    have h1 : (fun i => ε i * SignType.sign (f (a i))) ∈
        (ofVectors ℝ (signedLift ε a)).covectors := mem_covectors_signedLift.2 ⟨f, fun _ => rfl⟩
    obtain ⟨C, hC, hCX, -⟩ := exists_cocircuit_conforms (e := i) h1
      (mul_ne_zero hi (by rwa [Ne, sign_eq_zero_iff]))
    refine (h C hC).trans (ncard_le_ncard (fun j hj => ?_) (toFinite _))
    have h2 : C j = 1 := hj
    exact (hCX j (by rw [h2]; decide)).symm.trans h2
  · obtain ⟨f, hf⟩ := mem_covectors_signedLift.1 hC.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hC.2.1
    rw [← hf, Pi.zero_apply] at hi
    have h1 := h f ⟨i, left_ne_zero_of_mul hi,
      fun h => right_ne_zero_of_mul hi (by rw [h, sign_zero])⟩
    simpa only [hf] using h1

/-- **The characterization of affine Gale diagrams of polytopes by spanned hyperplanes** (G. M.
Ziegler, *Lectures on Polytopes*, Corollary 6.20). Suppose that the nonspecial points among the `n`
points `a i` span an affine space of dimension `m = n - d - 2 ≥ 1`. The signed points are an affine
Gale diagram of a `d`-dimensional polytope with `n` vertices if and only if for every oriented
hyperplane spanned by nonspecial points the number of the positive points on the positive side and
of the negative points on the negative side is at least two. An oriented hyperplane is given by a
nonconstant affine function `f` that vanishes on it. -/
theorem exists_isAffineGaleDiagram_iff [FiniteDimensional ℝ A] [Nontrivial A]
    (ha : affineSpan ℝ (a '' {i | ε i ≠ 0}) = ⊤) (hd : finrank ℝ A + d + 2 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsAffineGaleDiagram x ε a) ↔ ∀ f : A →ᵃ[ℝ] ℝ, f.linear ≠ 0 →
        (affineSpan ℝ (a '' {i | ε i ≠ 0 ∧ f (a i) = 0}) : Set A) = {p | f p = 0} →
        2 ≤ {i | 0 < f (a i) ∧ ε i = 1}.ncard + {i | f (a i) < 0 ∧ ε i = -1}.ncard := by
  have hcard : ∀ f : A →ᵃ[ℝ] ℝ, {i | ε i * SignType.sign (f (a i)) = 1}.ncard =
      {i | 0 < f (a i) ∧ ε i = 1}.ncard + {i | f (a i) < 0 ∧ ε i = -1}.ncard := fun f => by
    have hdis : Disjoint {i | 0 < f (a i) ∧ ε i = 1} {i | f (a i) < 0 ∧ ε i = -1} :=
      disjoint_left.2 fun i hi hi' => lt_asymm hi.1 hi'.1
    rw [← ncard_union_eq hdis (toFinite _) (toFinite _)]
    congr 1
    ext i
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, ← sign_eq_one_iff,
      ← sign_eq_neg_one_iff]
    generalize SignType.sign (f (a i)) = s
    generalize ε i = t
    revert s t
    decide
  have hspan := span_signedLift_eq_top ha
  rw [exists_isAffineGaleDiagram_iff_forall ha hd]
  simp only [← hcard]
  constructor
  · intro h f hf hz
    refine h f ?_
    by_contra! hcon
    -- otherwise the function is zero on the affine span
    have h1 : {i | ε i ≠ 0 ∧ f (a i) = 0} = {i | ε i ≠ 0} :=
      Set.ext fun i => ⟨fun h => h.1, fun h => ⟨h, hcon i h⟩⟩
    rw [h1, ha, AffineSubspace.top_coe] at hz
    have h2 : ∀ p, f p = 0 := fun p => hz.le (mem_univ p)
    refine hf (LinearMap.ext fun p => ?_)
    have h3 := f.map_vadd 0 p
    rw [h2, h2] at h3
    simpa using h3.symm
  · intro h f ⟨i, hi, hfi⟩
    -- take a cocircuit that conforms to the covector of `f`
    have h1 : (fun i => ε i * SignType.sign (f (a i))) ∈
        (ofVectors ℝ (signedLift ε a)).covectors := mem_covectors_signedLift.2 ⟨f, fun _ => rfl⟩
    obtain ⟨C, hC, hCX, -⟩ := exists_cocircuit_conforms (e := i) h1
      (mul_ne_zero hi (by rwa [Ne, sign_eq_zero_iff]))
    obtain ⟨φ, hφ0, hφ, hφC⟩ := (mem_cocircuits_ofVectors_iff hspan).1 hC
    obtain ⟨f', hf'⟩ : ∃ f' : A →ᵃ[ℝ] ℝ, ∀ p, φ (1, p) = f' p :=
      ⟨(φ ∘ₗ LinearMap.inr ℝ ℝ A).toAffineMap + AffineMap.const ℝ A (φ (1, 0)), fun p => by
        have : ((1 : ℝ), p) = (0, p) + (1, 0) := by simp
        rw [this, map_add]
        rfl⟩
    have hset : ∀ j, φ (signedLift ε a j) = (ε j : ℝ) * f' (a j) := fun j => by
      rw [signedLift, map_smul, hf', smul_eq_mul]
    have hsign : ∀ j, ε j * SignType.sign (f' (a j)) = C j := fun j => by
      rw [← hφC, hset, sign_mul, sign_cast]
    have hφ' : Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' {i | ε i ≠ 0 ∧ f' (a i) = 0}) =
        LinearMap.ker φ := by
      refine le_antisymm (Submodule.span_le.2 ?_) (hφ ▸ Submodule.span_le.2 ?_)
      · rintro _ ⟨j, hj, rfl⟩
        exact (hf' _).trans hj.2
      · rintro _ ⟨j, hj, rfl⟩
        by_cases hj0 : ε j = 0
        · rw [signedLift_eq_zero_iff.2 hj0]
          exact Submodule.zero_mem _
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ⟨hj0, ?_⟩, rfl⟩)
          have h2 : φ (signedLift ε a j) = 0 := hj
          rw [hset] at h2
          refine (mul_eq_zero.1 h2).resolve_left ?_
          revert hj0
          cases ε j <;> simp
    -- the function is not constant, because the kernel is not in the hyperplane at infinity
    have hlin : f'.linear ≠ 0 := by
      intro h0
      have hconst : ∀ p, f' p = f' 0 := fun p => by
        have := f'.map_vadd 0 p
        simpa [h0] using this
      obtain ⟨p, hp⟩ := exists_ne (0 : A)
      by_cases hc : f' 0 = 0
      · refine hφ0 (LinearMap.ext_on hspan ?_)
        rintro _ ⟨j, rfl⟩
        rw [hset, hconst, hc, mul_zero, LinearMap.zero_apply]
      · have h2 : {i | ε i ≠ 0 ∧ f' (a i) = 0} = ∅ :=
          eq_empty_iff_forall_notMem.2 fun j hj => hc ((hconst _).symm.trans hj.2)
        rw [h2, image_empty, Submodule.span_empty] at hφ'
        have h3 : ((0 : ℝ), p) ∈ LinearMap.ker φ := by
          have h4 : ((0 : ℝ), p) = (1, p) - (1, 0) := by simp
          rw [LinearMap.mem_ker, h4, map_sub, hf', hf', hconst p, sub_self]
        rw [← hφ', Submodule.mem_bot] at h3
        exact hp (congrArg Prod.snd h3)
    have hz : ∃ p, f' p = 0 := by
      obtain ⟨q, hq⟩ : ∃ q, f'.linear q ≠ 0 := by
        by_contra! hcon
        exact hlin (LinearMap.ext hcon)
      refine ⟨(-(f' 0) / f'.linear q) • q, ?_⟩
      have := f'.map_vadd 0 ((-(f' 0) / f'.linear q) • q)
      simp only [vadd_eq_add, add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hq] at this
      rw [this, neg_add_cancel]
    refine (h f' hlin ((span_eq_ker_iff hf' hz).1 hφ')).trans
      (ncard_le_ncard (fun j hj => ?_) (toFinite _))
    have h2 : C j = 1 := (hsign j).symm.trans hj
    exact (hCX j (by rw [h2]; decide)).symm.trans h2

/-- **Affine Gale diagrams of dimension zero** belong to `d`-dimensional polytopes with `d + 2`
vertices: signs are such a diagram if and only if at least two of them are positive and at least two
of them are negative. -/
theorem exists_isAffineGaleDiagram_iff_of_subsingleton [Subsingleton A]
    (hd : d + 2 = Fintype.card ι) :
    (∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsAffineGaleDiagram x ε a) ↔ 2 ≤ {i | ε i = 1}.ncard ∧ 2 ≤ {i | ε i = -1}.ncard := by
  have h0 : finrank ℝ A = 0 := finrank_zero_of_subsingleton
  by_cases hne : ∃ i, ε i ≠ 0
  · obtain ⟨i, hi⟩ := hne
    have ha : affineSpan ℝ (a '' {i | ε i ≠ 0}) = ⊤ := by
      refine eq_top_iff.2 fun p _ => ?_
      rw [Subsingleton.elim p (a i)]
      exact subset_affineSpan ℝ _ ⟨i, hi, rfl⟩
    rw [exists_isAffineGaleDiagram_iff_forall ha (by rw [h0, zero_add, hd])]
    constructor
    · intro h
      constructor
      · simpa using h (AffineMap.const ℝ A 1) ⟨i, hi, one_ne_zero⟩
      · have h1 := h (AffineMap.const ℝ A (-1)) ⟨i, hi, by simp⟩
        have h2 : ∀ s : SignType, s * -1 = 1 ↔ s = -1 := by decide
        have h3 : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
        simpa only [AffineMap.const_apply, h3, h2] using h1
    · rintro ⟨h1, h2⟩ f ⟨j, -, hj⟩
      have hf : ∀ k, f (a k) = f (a j) := fun k => by rw [Subsingleton.elim (a k) (a j)]
      simp only [hf]
      rcases hj.lt_or_gt with h | h
      · have h3 : ∀ s : SignType, s * -1 = 1 ↔ s = -1 := by decide
        simpa only [sign_neg h, h3] using h2
      · simpa only [sign_pos h, mul_one] using h1
  · push Not at hne
    refine iff_of_false ?_ ?_
    · rintro ⟨x, -, hx, hg⟩
      have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      have h1 := hg.finrank_span_add
      have h2 : range (signedLift ε a) ⊆ {0} := by
        rintro _ ⟨i, rfl⟩
        exact signedLift_eq_zero_iff.2 (hne i)
      rw [Submodule.span_eq_bot.2 h2, finrank_bot, affineDim_eq_finrank_direction_affineSpan,
        affineSpan_convexHull, hx, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin] at h1
      omega
    · simp [hne]

end Normed

end TopComb.Polytopes
