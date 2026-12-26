module

public import TopComb.Arrangement.Salvetti.PosetCover
public import TopComb.Arrangement.Zaslavsky.Topology
public import TopComb.OrientedMatroid.SignVector

/-!
# The poset of the faces of a real affine arrangement

The faces of an arrangement of affine hyperplanes in a real vector space are partially ordered: a
face `σ` is below a face `τ` if it is contained in the closure of `τ`. In terms of sign vectors this
is the conformal order of `TopComb.SignVector`: every nonzero sign of `σ` is the sign of `τ`.

## Main definitions

* `AffineArrangement.Face f`: the poset of the faces;
* `AffineArrangement.faceOf f x`: the face that contains the point `x`;
* `AffineArrangement.openStar f σ`: the union of the faces above `σ`, an open convex set.

## Main results

* `AffineArrangement.closure_faceSet`: the closure of a face is the union of the faces below it.
* `AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet`: **the order complex of an upper set of
  faces is homotopy equivalent to the union of these faces.**
* `AffineArrangement.contractibleSpace_orderComplex_face`: the order complex of the poset of all
  faces is contractible.

## References

* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992.
* A. Björner, G. M. Ziegler, *Combinatorial stratification of complex arrangements*, J. Amer. Math.
  Soc. 5 (1992), 105–149.
-/

@[expose] public section

open Module Set TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap TopComb.SignVector

namespace TopComb.AffineArrangement

section Order

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **The poset of the faces** of an affine arrangement, given by their sign vectors, with the
conformal order. -/
structure Face (f : ι → V →ᵃ[K] K) where
  /-- The sign vector of the face. -/
  signs : ι → SignType
  /-- The face is not empty. -/
  mem : signs ∈ faces f

variable {f : ι → V →ᵃ[K] K}

@[ext] theorem Face.ext {σ τ : Face f} (h : σ.signs = τ.signs) : σ = τ := by
  cases σ
  cases τ
  congr

instance : PartialOrder (Face f) where
  le σ τ := σ.signs ≤ₛ τ.signs
  le_refl σ := SignVector.Conforms.refl σ.signs
  le_trans _ _ _ h h' := SignVector.Conforms.trans h h'
  le_antisymm _ _ h h' := Face.ext (SignVector.Conforms.antisymm h h')

theorem Face.le_iff {σ τ : Face f} : σ ≤ τ ↔ σ.signs ≤ₛ τ.signs := Iff.rfl

instance [Finite ι] : Finite (Face f) := Finite.of_injective Face.signs fun _ _ => Face.ext

/-- The face that contains a point. -/
def faceOf (f : ι → V →ᵃ[K] K) (x : V) : Face f := ⟨signVector f x, x, rfl⟩

@[simp] theorem signs_faceOf {x : V} : (faceOf f x).signs = signVector f x := rfl

theorem exists_faceOf_eq (σ : Face f) : ∃ x, faceOf f x = σ :=
  let ⟨x, hx⟩ := σ.mem
  ⟨x, Face.ext hx⟩

/-- **The open star** of a face: the union of the faces above it. -/
def openStar (f : ι → V →ᵃ[K] K) (σ : Face f) : Set V := {x | σ ≤ faceOf f x}

theorem mem_openStar {σ : Face f} {x : V} :
    x ∈ openStar f σ ↔ ∀ i, σ.signs i ≠ 0 → σ.signs i = SignType.sign (f i x) := Iff.rfl

theorem self_mem_openStar (x : V) : x ∈ openStar f (faceOf f x) := SignVector.Conforms.refl _

theorem openStar_anti {σ τ : Face f} (h : σ ≤ τ) : openStar f τ ⊆ openStar f σ := fun _ hx =>
  SignVector.Conforms.trans h hx

end Order

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → V →ᵃ[ℝ] ℝ}

theorem openStar_eq_iInter (σ : Face f) :
    openStar f σ = ⋂ i, ⋂ _ : σ.signs i ≠ 0, f i ⁻¹' {t | SignType.sign t = σ.signs i} := by
  ext x
  simp [mem_openStar, eq_comm]

theorem convex_openStar (σ : Face f) : Convex ℝ (openStar f σ) := by
  intro x hx y hy a b ha hb hab i hi
  have h := sign_add_mul_sub ((hx i hi).symm.trans (hy i hi)) hb (by linarith : b ≤ 1)
  rw [hx i hi, signs_faceOf, signVector]
  rw [← h, ← linear_sub, ← map_add_smul]
  congr 2
  rw [eq_sub_of_add_eq hab]
  module

variable [Finite ι] [FiniteDimensional ℝ V]

theorem isOpen_openStar (σ : Face f) : IsOpen (openStar f σ) := by
  rw [openStar_eq_iInter]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun hi =>
    IsOpen.preimage (f i).continuous_of_finiteDimensional ?_
  rcases SignType.trichotomy (σ.signs i) with h | h | h
  · simpa only [h, sign_eq_neg_one_iff] using! isOpen_Iio (a := (0 : ℝ))
  · exact absurd h hi
  · simpa only [h, sign_eq_one_iff] using! isOpen_Ioi (a := (0 : ℝ))

/-- **The closure of a face is the union of the faces below it.** -/
theorem closure_faceSet (σ : Face f) : closure (faceSet f σ.signs) = {x | faceOf f x ≤ σ} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := mem_closure_iff.1 hx _ (isOpen_openStar (faceOf f x))
      (self_mem_openStar x)
    have h1 : faceOf f y = σ := Face.ext h
    exact h1 ▸ hy
  · intro hx
    obtain ⟨y, hy⟩ := exists_faceOf_eq σ
    have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 → x + t • (y - x) ∈ faceSet f σ.signs := by
      intro t h0 h1
      rw [← hy]
      funext i
      rw [signVector, map_add_smul, linear_sub]
      by_cases hi : f i x = 0
      · rw [hi, zero_add, sub_zero, sign_mul, sign_pos h0, one_mul]
        rfl
      · have h2 : SignType.sign (f i x) = σ.signs i := hx i fun h => hi (sign_eq_zero_iff.1 h)
        have h3 : signVector f y i = σ.signs i := congrFun (congrArg Face.signs hy) i
        rw [sign_add_mul_sub (h2.trans h3.symm) h0.le h1, h2, signs_faceOf, h3]
    have h2 : Filter.Tendsto (fun t : ℝ => x + t • (y - x)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact h1 t ht.1 ht.2.le

/-- **The order complex of an upper set of faces is homotopy equivalent to the union of these
faces.** The open stars of the faces are convex, and they form a cover that is closed under
intersections in the sense of `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset_convex`. -/
theorem nonempty_homotopyEquiv_of_isUpperSet {T : Set (Face f)} (hT : IsUpperSet T) :
    Nonempty ((orderComplex T).Realization ≃ₕ {x : V // faceOf f x ∈ T}) := by
  obtain ⟨e⟩ := Nerve.nonempty_homotopyEquiv_iUnion_of_poset_convex (P := T)
    (U := fun σ => openStar f σ.1) (fun σ => isOpen_openStar σ.1)
    (fun σ => by
      obtain ⟨x, hx⟩ := exists_faceOf_eq σ.1
      exact ⟨x, hx.ge⟩)
    (fun σ => convex_openStar σ.1) (fun _ _ h => openStar_anti h)
    fun p q x hp hq => ⟨⟨faceOf f x, hT hp p.2⟩, hp, hq, self_mem_openStar x⟩
  have h : ⋃ σ : T, openStar f σ.1 = {x | faceOf f x ∈ T} := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨σ, hσ⟩ => hT hσ σ.2, fun hx => ⟨⟨_, hx⟩, self_mem_openStar x⟩⟩
  exact ⟨e.trans (Homeomorph.setCongr h).toHomotopyEquiv⟩

/-- The order complex of an upper set of faces is contractible if the union of these faces is
contractible. -/
theorem contractibleSpace_orderComplex_of_isUpperSet {T : Set (Face f)} (hT : IsUpperSet T)
    (hc : ContractibleSpace {x : V // faceOf f x ∈ T}) :
    ContractibleSpace (orderComplex T).Realization :=
  let ⟨e⟩ := nonempty_homotopyEquiv_of_isUpperSet hT
  e.contractibleSpace

/-- **The order complex of the poset of the faces of an affine arrangement is contractible.** -/
theorem contractibleSpace_orderComplex_face :
    ContractibleSpace (orderComplex (Face f)).Realization := by
  classical
  have h := contractibleSpace_orderComplex_of_isUpperSet (f := f) (T := Set.univ) isUpperSet_univ
    (((convex_univ (𝕜 := ℝ) (E := V)).contractibleSpace univ_nonempty))
  exact (Nerve.orderComplexHomeomorphOfOrderIso
    (OrderIso.Set.univ (α := Face f))).symm.contractibleSpace

end TopComb.AffineArrangement
