module

public import TopComb.FaceRing.LinearForms
public import TopComb.FaceRing.Shellable
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Restriction of the face ring to faces, and its Krull dimension

* `TopComb.FaceRing.faceProj K hσ`: the restriction of the face ring to a face `σ`, onto the
  polynomial ring on the vertices of `σ`.
* `TopComb.FaceRing.eq_zero_of_forall_faceProj`: an element of the face ring is zero if all its
  restrictions to faces are zero.
* `TopComb.FaceRing.ringKrullDim_stanleyReisnerRing`: **the Krull dimension of the face ring** of a
  finite complex over a Noetherian ring `R` is `dim R + d`, where `d` is the largest number of
  vertices of a face. Over a field it is `d = dim K + 1`.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex

namespace TopComb.FaceRing

variable {ι R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι}

/-! ### Restriction to faces -/

section Restriction

variable [DecidableEq ι]

theorem toFace_eq_zero_of_mem {σ : Finset ι} (hσ : σ = ∅ ∨ σ ∈ K) {p : MvPolynomial ι R}
    (hp : p ∈ stanleyReisnerIdeal R K.faceIdeal) : toFace R σ p = 0 := by
  rw [toFace_eq_zero_iff]
  intro s hs hsσ
  exact (MvPolynomial.mem_stanleyReisnerIdeal_iff R).mp hp s hs
    (K.faceIdeal.lower (Finset.coe_subset.mpr hsσ) (coe_mem_faceIdeal_iff.mpr hσ))

variable (R) in
/-- The restriction of the face ring to a face `σ` (or to the empty set): the homomorphism onto the
polynomial ring on `σ` that sends the variables of the vertices outside `σ` to zero. -/
noncomputable def faceProj {σ : Finset ι} (hσ : σ = ∅ ∨ σ ∈ K) :
    K.StanleyReisnerRing R →ₐ[R] MvPolynomial σ R :=
  Ideal.Quotient.liftₐ _ (toFace R σ) fun _ hp => toFace_eq_zero_of_mem hσ hp

theorem faceProj_mk {σ : Finset ι} (hσ : σ = ∅ ∨ σ ∈ K) (p : MvPolynomial ι R) :
    faceProj R hσ (stanleyReisnerMk R K.faceIdeal p) = toFace R σ p := by
  rw [stanleyReisnerMk_def]
  rfl

theorem faceProj_surjective {σ : Finset ι} (hσ : σ = ∅ ∨ σ ∈ K) :
    Function.Surjective (faceProj R hσ) := fun p =>
  let ⟨q, hq⟩ := toFace_surjective σ p
  ⟨stanleyReisnerMk R K.faceIdeal q, (faceProj_mk hσ q).trans hq⟩

/-- **The face ring embeds into the product of the polynomial rings of the faces.** -/
theorem eq_zero_of_forall_faceProj {x : K.StanleyReisnerRing R}
    (h : ∀ (σ : Finset ι) (hσ : σ = ∅ ∨ σ ∈ K), faceProj R hσ x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R K.faceIdeal x
  refine (stanleyReisnerMk_eq_zero_iff R).mpr
    ((MvPolynomial.mem_stanleyReisnerIdeal_iff R).mpr fun m hm hmK => ?_)
  have h1 := h m.support (coe_mem_faceIdeal_iff.mp hmK)
  rw [faceProj_mk, toFace_eq_zero_iff] at h1
  exact h1 m hm subset_rfl

/-! ### The Krull dimension -/

/-- Every prime ideal of the face ring of a finite complex contains the kernel of the restriction to
some face. -/
theorem exists_ker_faceProj_le (hK : K.faces.Finite) (P : Ideal (K.StanleyReisnerRing R))
    (hP : P.IsPrime) :
    ∃ (σ : Finset ι) (hσ : σ = ∅ ∨ σ ∈ K), RingHom.ker (faceProj R hσ) ≤ P := by
  have : Finite {σ : Finset ι // σ = ∅ ∨ σ ∈ K} :=
    (Set.Finite.subset (hK.insert ∅) fun σ hσ => hσ : {σ | σ = ∅ ∨ σ ∈ K}.Finite)
  have := Fintype.ofFinite {σ : Finset ι // σ = ∅ ∨ σ ∈ K}
  obtain ⟨σ, -, h⟩ := (Ideal.IsPrime.inf_le' (s := Finset.univ)
    (f := fun σ : {σ : Finset ι // σ = ∅ ∨ σ ∈ K} => RingHom.ker (faceProj R σ.2)) hP).mp (by
      intro x hx
      have : x = 0 := eq_zero_of_forall_faceProj fun σ hσ =>
        (Submodule.mem_finsetInf.mp hx) ⟨σ, hσ⟩ (Finset.mem_univ _)
      exact this ▸ zero_mem P)
  exact ⟨σ.1, σ.2, h⟩

end Restriction

/-- **The Krull dimension of the face ring.** Let `K` be a finite complex whose faces have at most
`d` vertices, with `d` attained. Over a Noetherian ring `R` the face ring has Krull dimension
`dim R + d`. -/
theorem ringKrullDim_stanleyReisnerRing [IsNoetherianRing R] (hK : K.faces.Finite) {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hd' : ∃ σ : Finset ι, (σ = ∅ ∨ σ ∈ K) ∧ σ.card = d) :
    ringKrullDim (K.StanleyReisnerRing R) = ringKrullDim R + d := by
  classical
  have hdim : ∀ σ : Finset ι, ringKrullDim (MvPolynomial σ R) = ringKrullDim R + σ.card := by
    intro σ
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_finsetCard]
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun p => ?_
    obtain ⟨σ, hσ, hle⟩ := exists_ker_faceProj_le hK p.head.asIdeal p.head.isPrime
    have hσd : σ.card ≤ d := hσ.elim (fun h => by simp [h]) (hd σ)
    -- The chain lies in the zero locus of the kernel, the spectrum of the ring of `σ`.
    let q : LTSeries (PrimeSpectrum.zeroLocus (RingHom.ker (faceProj R hσ) :
        Set (K.StanleyReisnerRing R))) :=
      { length := p.length
        toFun := fun i => ⟨p i, fun x hx => (p.monotone (Fin.zero_le i)) (hle hx)⟩
        step := fun i => p.step i }
    have h1 : (p.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum.zeroLocus
        (RingHom.ker (faceProj R hσ) : Set (K.StanleyReisnerRing R))) :=
      Order.LTSeries.length_le_krullDim q
    refine h1.trans ?_
    rw [← ringKrullDim_quotient, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := (faceProj R hσ).toRingHom)
        (faceProj_surjective hσ)), hdim]
    gcongr
  · obtain ⟨σ, hσ, rfl⟩ := hd'
    rw [← hdim]
    exact ringKrullDim_le_of_surjective (faceProj R hσ).toRingHom (faceProj_surjective hσ)

/-- The Krull dimension of the face ring of a finite complex over a field is the largest number of
vertices of a face, that is, the dimension of the complex plus one. -/
theorem ringKrullDim_stanleyReisnerRing_field {k : Type*} [Field k] (hK : K.faces.Finite) {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hd' : ∃ σ : Finset ι, (σ = ∅ ∨ σ ∈ K) ∧ σ.card = d) :
    ringKrullDim (K.StanleyReisnerRing k) = d := by
  rw [ringKrullDim_stanleyReisnerRing hK hd hd', ringKrullDim_eq_zero_of_field, zero_add]

end TopComb.FaceRing
