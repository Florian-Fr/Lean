module

public import Mathlib.Analysis.Complex.Basic
public import TopComb.Arrangement.Salvetti.LeadingSigns
public import TopComb.Examples.SubspaceArrangement

/-!
# The Salvetti complex

Let `f i : V →ᵃ[ℝ] ℝ` be a finite family of affine forms on a real vector space `V`. The
complexified arrangement in `V ⊕ i V` consists of the hyperplanes
`{x + i y | f i x = 0 and l i y = 0}`, where `l i` is the linear part of `f i`. The Salvetti poset
consists of the pairs `(A, C)` of a face `A` of the real arrangement and a region `C` that has `A`
in its closure, and `(A, C) ≤ (A', C')` if `A ≤ A'` and `C' = A' ∘ C`; that is, `C'` is the region
that one reaches from `A'` by a small step in the direction of `C`.

## Main definitions

* `AffineArrangement.SalvettiPoset f`: the poset of the pairs `(A, C)`;
* `AffineArrangement.complexComplement f`: the complement of the complexified arrangement in
  `V × V`, where the pair `(x, y)` stands for `x + i y`.

## Main results

* `AffineArrangement.nonempty_homotopyEquiv_salvettiPoset`: **Salvetti's theorem**: the order
  complex of the Salvetti poset is homotopy equivalent to the complement of the complexified
  arrangement.
* `AffineArrangement.nonempty_homotopyEquiv_salvettiPoset_complexify`: the version for linear
  forms on `ℝ ^ κ` and the complement of the complexified hyperplanes in `ℂ ^ κ`.
* `AffineArrangement.SalvettiPoset.iciOrderIso`: the pairs above `(A, C)` correspond to the faces
  above `A`. So the pair `(A, C)` stands for a cell whose dimension is the codimension of `A`, the
  dual cell of `A`.

The order is dual to the inclusion of the cells of the Salvetti complex; a poset and its dual have
the same order complex.

## References

* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992.
* A. Björner, G. M. Ziegler, *Combinatorial stratification of complex arrangements*, J. Amer. Math.
  Soc. 5 (1992), 105–149.
-/

@[expose] public section

open Module Set TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap TopComb.SignVector

namespace TopComb.AffineArrangement

section Poset

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **The Salvetti poset** of a real affine arrangement: the pairs `(A, C)` of a face `A` and a
region `C` with `A ≤ C`. -/
structure SalvettiPoset (f : ι → V →ᵃ[K] K) where
  /-- The face. -/
  face : Face f
  /-- The region. -/
  region : Face f
  /-- No form vanishes on the region. -/
  region_ne_zero : ∀ i, region.signs i ≠ 0
  /-- The face lies in the closure of the region. -/
  face_le_region : face ≤ region

namespace SalvettiPoset

variable {f : ι → V →ᵃ[K] K}

@[ext] theorem ext {p q : SalvettiPoset f} (h : p.face = q.face) (h' : p.region = q.region) :
    p = q := by
  cases p
  cases q
  congr

/-- `(A, C) ≤ (A', C')` if `A ≤ A'` and `C' = A' ∘ C`. -/
instance : PartialOrder (SalvettiPoset f) where
  le p q := p.face ≤ q.face ∧ q.region.signs = q.face.signs ∘ₛ p.region.signs
  le_refl p := ⟨le_refl _, (SignVector.conforms_iff_comp_eq.1 p.face_le_region).symm⟩
  le_trans p q r h h' := ⟨h.1.trans h'.1, by
    rw [h'.2, h.2, ← SignVector.comp_assoc]
    congr 1
    funext i
    by_cases hi : r.face.signs i = 0
    · rw [SignVector.comp_of_eq_zero hi, hi]
      by_contra h0
      exact h0 ((h'.1 i h0).trans hi)
    · rw [SignVector.comp_of_ne_zero hi]⟩
  le_antisymm p q h h' := by
    have h1 : p.face = q.face := le_antisymm h.1 h'.1
    refine ext h1 (Face.ext ?_)
    rw [h.2, ← h1]
    exact (SignVector.conforms_iff_comp_eq.1 p.face_le_region).symm

theorem le_iff {p q : SalvettiPoset f} :
    p ≤ q ↔ p.face ≤ q.face ∧ q.region.signs = q.face.signs ∘ₛ p.region.signs := Iff.rfl

instance [Finite ι] : Finite (SalvettiPoset f) :=
  Finite.of_injective (fun p => (p.face, p.region)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end SalvettiPoset

variable [IsStrictOrderedRing K]

/-- The faces are closed under composition: from a point `x`, a small step in the direction `v`
leads to the face with the signs of the forms at `x`, and of their linear parts at `v` where the
form vanishes at `x`. -/
theorem exists_signVector_eq_comp [Finite ι] (f : ι → V →ᵃ[K] K) (x v : V) :
    ∃ y, signVector f y = signVector f x ∘ₛ fun i => SignType.sign ((f i).linear v) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, h⟩ := exists_pos_signsOn (f := f)
    (s := Finset.univ.filter fun i => f i x ≠ 0) (x := x) (by simp) v
  refine ⟨x + ε • v, funext fun i => ?_⟩
  by_cases hi : f i x = 0
  · have hs : signVector f x i = 0 := sign_eq_zero_iff.2 hi
    rw [SignVector.comp_of_eq_zero hs, signVector, map_add_smul, hi, zero_add,
      sign_mul, sign_pos hε, one_mul]
  · have hs : signVector f x i ≠ 0 := fun h => hi (sign_eq_zero_iff.1 h)
    rw [SignVector.comp_of_ne_zero hs]
    exact signsOn_eq_iff.1 (h ε (abs_of_pos hε).le) i (by simp [hi])

theorem comp_mem_faces [Finite ι] {f : ι → V →ᵃ[K] K} {σ τ : ι → SignType} (hσ : σ ∈ faces f)
    (hτ : τ ∈ faces f) : σ ∘ₛ τ ∈ faces f := by
  obtain ⟨x, rfl⟩ := hσ
  obtain ⟨y, rfl⟩ := hτ
  obtain ⟨z, hz⟩ := exists_signVector_eq_comp f x (y - x)
  refine ⟨z, hz.trans (funext fun i => ?_)⟩
  by_cases hi : f i x = 0
  · have h : signVector f x i = 0 := sign_eq_zero_iff.2 hi
    rw [SignVector.comp_of_eq_zero h, SignVector.comp_of_eq_zero h, linear_sub, hi, sub_zero]
    rfl
  · have h : signVector f x i ≠ 0 := fun h => hi (sign_eq_zero_iff.1 h)
    rw [SignVector.comp_of_ne_zero h, SignVector.comp_of_ne_zero h]

/-- **The pairs above `(A, C)` in the Salvetti poset correspond to the faces above `A`.** -/
def SalvettiPoset.iciOrderIso [Finite ι] {f : ι → V →ᵃ[K] K} (p : SalvettiPoset f) :
    Set.Ici p ≃o Set.Ici p.face where
  toFun q := ⟨q.1.face, q.2.1⟩
  invFun σ := ⟨⟨σ.1, ⟨σ.1.signs ∘ₛ p.region.signs, comp_mem_faces σ.1.mem p.region.mem⟩,
    fun i h => p.region_ne_zero i (SignVector.comp_eq_zero_iff.1 h).2,
    SignVector.conforms_comp _ _⟩, σ.2, rfl⟩
  left_inv q := Subtype.ext (SalvettiPoset.ext rfl (Face.ext q.2.2.symm))
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨q, hq⟩ ⟨r, hr⟩
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have h' : q.face ≤ r.face := h
    rw [hr.2, hq.2, ← SignVector.comp_assoc]
    congr 1
    funext i
    by_cases hi : r.face.signs i = 0
    · rw [SignVector.comp_of_eq_zero hi, hi]
      by_contra h0
      exact h0 (((h' i) (Ne.symm h0)).trans hi).symm
    · rw [SignVector.comp_of_ne_zero hi]

end Poset

section Theorem

variable {ι V : Type*}

/-- The complement of the complexification of the hyperplanes of a real affine arrangement, in
`V × V`; the pair `(x, y)` stands for the point `x + i y`, where the complexification of the affine
form `f i` with the linear part `l i` has the value `f i x + i (l i y)`. -/
def complexComplement {K : Type*} [Field K] [AddCommGroup V] [Module K V] (f : ι → V →ᵃ[K] K) :
    Set (V × V) := {z | ∀ i, f i z.1 ≠ 0 ∨ (f i).linear z.2 ≠ 0}

/-- The real parts and the imaginary parts of the complexified forms, as forms on `V × V`. -/
def reImForms {K : Type*} [Field K] [AddCommGroup V] [Module K V] (f : ι → V →ᵃ[K] K) :
    Fin 2 → ι → (V × V) →ᵃ[K] K :=
  ![fun i => (f i).comp (LinearMap.fst K V V).toAffineMap,
    fun i => ((f i).linear.comp (LinearMap.snd K V V)).toAffineMap]

/-- Over a set with two elements the leading term of two signs is the first one, or the second one
if the first one is zero. -/
theorem leading_fin_two (s : Fin 2 → SignType) :
    leading s = ![s 0, if s 0 = 0 then s 1 else 0] := by
  funext k
  fin_cases k
  · exact leading_of_forall fun j hj => absurd hj (Fin.not_lt_zero j)
  · by_cases h : s 0 = 0
    · simpa [h] using leading_of_forall (s := s) (k := 1) fun j hj => by
        obtain rfl : j = 0 := by omega
        exact h
    · simp only [leading, Fin.mk_one]
      rw [ite_eq_left ⟨0, by decide, h⟩]
      simp [h]

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Finite ι]

/-- **The Salvetti poset is the poset of the strata by leading signs** for the real and imaginary
parts of the complexified forms: the stratum of `(A, C)` consists of the points `x + i y` with
`x ∈ A` such that a small step from `x` in the direction `y` leads to the region `C`. -/
theorem nonempty_salvettiPoset_orderIso (f : ι → V →ᵃ[K] K) :
    Nonempty (SalvettiPoset f ≃o LeadingStratum (reImForms f)) := by
  have hval : ∀ (z : V × V) (i : ι), leadingSigns (reImForms f) z i =
      ![signVector f z.1 i,
        if signVector f z.1 i = 0 then SignType.sign ((f i).linear z.2) else 0] :=
    fun z i => leading_fin_two _
  let g : SalvettiPoset f → LeadingStratum (reImForms f) := fun p =>
    ⟨fun i => ![p.face.signs i, if p.face.signs i = 0 then p.region.signs i else 0], by
      obtain ⟨x, hx⟩ := p.face.mem
      obtain ⟨c, hc⟩ := p.region.mem
      have h1 : ∀ i, f i x = 0 → SignType.sign ((f i).linear (c - x)) = p.region.signs i :=
        fun i hi => by
          rw [linear_sub, hi, sub_zero, ← hc]
          rfl
      refine ⟨(x, c - x), fun i => ?_, funext fun i => ?_⟩
      · by_cases hi : f i x = 0
        · refine ⟨1, fun h => p.region_ne_zero i ?_⟩
          rw [← h1 i hi]
          exact sign_eq_zero_iff.2 h
        · exact ⟨0, hi⟩
      · rw [hval, hx]
        split_ifs with hi
        · rw [h1 i (sign_eq_zero_iff.1 ((congrFun hx i).trans hi))]
        · rfl⟩
  have key : ∀ a c a' c' : SignType, c ≠ 0 → c' ≠ 0 → (a ≠ 0 → a = c) → (a' ≠ 0 → a' = c') →
      ((∀ k : Fin 2, ![a, if a = 0 then c else 0] k ≠ 0 →
        ![a', if a' = 0 then c' else 0] k = ![a, if a = 0 then c else 0] k ∨
          ∃ j < k, ![a', if a' = 0 then c' else 0] j ≠ 0) ↔
        (a ≠ 0 → a = a') ∧ c' = if a' = 0 then c else a') := by
    decide
  have hg : ∀ p q, g p ≤ g q ↔ p ≤ q := by
    intro p q
    rw [SalvettiPoset.le_iff, Face.le_iff, SignVector.Conforms, funext_iff, ← forall_and]
    exact forall_congr' fun i => key _ _ _ _ (p.region_ne_zero i) (q.region_ne_zero i)
      (p.face_le_region i) (q.face_le_region i)
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  obtain ⟨y, hy⟩ := exists_signVector_eq_comp f z.1 z.2
  refine ⟨⟨faceOf f z.1, faceOf f y, fun i h => ?_, ?_⟩, LeadingStratum.ext (funext fun i => ?_)⟩
  · rw [signs_faceOf, hy, SignVector.comp_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := hz i
    have h1 := sign_eq_zero_iff.1 h.1
    have h2 := sign_eq_zero_iff.1 h.2
    fin_cases k
    exacts [hk h1, hk h2]
  · rw [Face.le_iff, signs_faceOf, signs_faceOf, hy]
    exact SignVector.conforms_comp _ _
  · refine Eq.trans ?_ (hval z i).symm
    change ![signVector f z.1 i, if signVector f z.1 i = 0 then signVector f y i else 0] = _
    rw [hy]
    split_ifs with h
    · rw [SignVector.comp_of_eq_zero h]
    · rfl

end

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι]

/-- **Salvetti's theorem** (M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*,
1987). The complement of the complexification of a finite arrangement of affine hyperplanes in a
real vector space is homotopy equivalent to the order complex of the poset of the pairs `(A, C)` of
a face `A` and a region `C` above `A`. -/
theorem nonempty_homotopyEquiv_salvettiPoset (f : ι → V →ᵃ[ℝ] ℝ) :
    Nonempty ((orderComplex (SalvettiPoset f)).Realization ≃ₕ complexComplement f) := by
  classical
  obtain ⟨i⟩ := nonempty_salvettiPoset_orderIso f
  obtain ⟨e⟩ := nonempty_homotopyEquiv_leadingStratum (reImForms f)
  have h : subspaceComplement (reImForms f) = complexComplement f := by
    ext z
    refine forall_congr' fun i => ?_
    rw [Fin.exists_fin_two]
    rfl
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso i).toHomotopyEquiv.trans
    (e.trans (Homeomorph.setCongr h).toHomotopyEquiv)⟩

omit [Finite ι] in
/-- The complement of the complexifications of linear hyperplanes in `ℂ ^ κ`, with the real and the
imaginary parts as coordinates. -/
theorem nonempty_homeomorph_complexComplement {κ : Type*}
    (l : ι → (κ → ℝ) →ₗ[ℝ] ℝ) :
    Nonempty (arrangementComplement (fun i => complexify (LinearMap.ker (l i))) ≃ₜ
      complexComplement fun i => (l i).toAffineMap) := by
  let e : (κ → ℂ) ≃ₜ (κ → ℝ) × (κ → ℝ) :=
    { toFun := fun z => (fun k => (z k).re, fun k => (z k).im)
      invFun := fun p k => ⟨p.1 k, p.2 k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine continuous_pi fun k => ?_
        have h : (fun p : (κ → ℝ) × (κ → ℝ) => (⟨p.1 k, p.2 k⟩ : ℂ)) =
            fun p => (p.1 k : ℂ) + (p.2 k : ℂ) * Complex.I := by
          funext p
          exact Complex.mk_eq_add_mul_I _ _
        rw [h]
        fun_prop }
  refine ⟨e.subtype fun z => ?_⟩
  rw [mem_arrangementComplement]
  refine forall_congr' fun i => ?_
  rw [mem_complexify, LinearMap.mem_ker, LinearMap.mem_ker, not_and_or]
  rfl

/-- **Salvetti's theorem in `ℂ ^ κ`**: for linear forms `l i` on `ℝ ^ κ`, the complement of the
complexifications of the hyperplanes `ker (l i)` is homotopy equivalent to the order complex of the
Salvetti poset. -/
theorem nonempty_homotopyEquiv_salvettiPoset_complexify {κ : Type*} [Finite κ]
    (l : ι → (κ → ℝ) →ₗ[ℝ] ℝ) :
    Nonempty ((orderComplex (SalvettiPoset fun i => (l i).toAffineMap)).Realization ≃ₕ
      arrangementComplement fun i => complexify (LinearMap.ker (l i))) := by
  have := Fintype.ofFinite κ
  obtain ⟨e⟩ := nonempty_homotopyEquiv_salvettiPoset fun i => (l i).toAffineMap
  obtain ⟨h⟩ := nonempty_homeomorph_complexComplement l
  exact ⟨e.trans h.symm.toHomotopyEquiv⟩

end Theorem

end TopComb.AffineArrangement
