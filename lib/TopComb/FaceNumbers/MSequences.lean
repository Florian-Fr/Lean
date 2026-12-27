module

public import TopComb.CohenMacaulay.Shellable
public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.GTheorem.MSequence

/-!
# The h-vectors of Cohen–Macaulay and shellable complexes are M-sequences

* `TopComb.FaceNumbers.isMSequence_finrank_gradedPiece`: the dimensions of the homogeneous parts of
  the face ring of a complex modulo linear forms are an M-sequence, if the part of degree `0` is not
  zero.
* `TopComb.FaceNumbers.exists_isMSequence_hNumber_of_isCohenMacaulay`: **the theorem of Stanley**:
  the h-vector of a finite Cohen–Macaulay complex is an M-sequence.
* `TopComb.FaceNumbers.exists_isMSequence_hNumber_of_isShellable`: the case of shellable complexes.

## References

* R. P. Stanley, *Cohen–Macaulay complexes*, in: Higher Combinatorics (M. Aigner, ed.), Reidel,
  1977, 51–62.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 8.34.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem

namespace TopComb.FaceNumbers

universe u

/-- The dimensions of the homogeneous parts of the face ring modulo linear forms are an M-sequence,
if the part of degree `0` is not zero. -/
theorem isMSequence_finrank_gradedPiece {ι : Type*} [Fintype ι] {k : Type*} [Field k]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {Θ : Matrix (Fin d) ι k}
    (h0 : gradedPiece K Θ 0 ≠ ⊥) :
    IsMSequence fun i => Module.finrank k (gradedPiece K Θ i) := by
  let f : MvPolynomial ι k →ₐ[k] ParamQuotient K Θ :=
    (paramQuotientMk K Θ).comp (stanleyReisnerMk k K.faceIdeal)
  let I : Ideal (MvPolynomial ι k) := RingHom.ker f
  have hrank : ∀ i, Module.finrank k (gradedPiece K Θ i) =
      Module.finrank k ((homogeneousSubmodule ι k i).map (I.restrictScalars k).mkQ) := by
    intro i
    let g : (MvPolynomial ι k ⧸ I.restrictScalars k) →ₗ[k] ParamQuotient K Θ :=
      (I.restrictScalars k).liftQ f.toLinearMap fun p hp => hp
    have hg : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [(Submodule.equivMapOfInjective g hg _).finrank_eq, ← Submodule.map_comp]
    rfl
  have hI : I ≠ ⊤ := by
    intro htop
    refine h0 (eq_bot_iff.mpr ?_)
    rintro _ ⟨p, -, rfl⟩
    exact (RingHom.mem_ker (f := f)).mp (htop ▸ Submodule.mem_top : p ∈ I)
  have h := isMSequence_finrank hI
  simp only [← hrank] at h
  exact h

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The h-vector of a Cohen–Macaulay complex is an M-sequence** (R. P. Stanley). -/
theorem exists_isMSequence_hNumber_of_isCohenMacaulay [DecidableEq ι] {R : Type u} [CommRing R]
    [Nontrivial R] (h : IsCohenMacaulay R K) (hK : K.faces.Finite) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) : ∃ g, IsMSequence g ∧ ∀ i, K.hNumber (d + 1) i = g i := by
  classical
  obtain ⟨k, _, _, hk⟩ := exists_infinite_field_isCohenMacaulay h
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  have := Fintype.ofFinite {a : ι // ({a} : Finset ι) ∈ K}
  set f : {a : ι // ({a} : Finset ι) ∈ K} ↪ ι := Function.Embedding.subtype _
  set L := (PreCx.toCx K).toPreAbstractSimplicialComplex
  have hL : L.map f = K := PreCx.toCx_map K
  have hLk : IsCohenMacaulay k L := by rwa [← isCohenMacaulay_map_iff f.injective, hL]
  have hLp : IsPure L d := by rwa [← isPure_map_iff L f, hL]
  have hLne : L ≠ ⊥ := by
    intro h0
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hne
    rw [← hL] at hs
    obtain ⟨t, ht, -⟩ := mem_map_iff.mp hs
    exact notMem_bot (h0 ▸ ht)
  obtain ⟨Θ, hΘ⟩ := exists_spansInitial_of_infinite k (d + 1) L
  have hrank := finrank_gradedPiece_of_isCohenMacaulay hLk hLp hLne hΘ
  refine ⟨_, isMSequence_finrank_gradedPiece (K := L) (Θ := Θ) fun h0 => ?_, fun i => ?_⟩
  · have h1 := hrank 0
    rw [h0, finrank_bot, hNumber_zero] at h1
    exact absurd h1 (by simp)
  · rw [hrank, ← hNumber_map L f, hL]

/-- **The h-vector of a shellable complex is an M-sequence** (R. P. Stanley; G. M. Ziegler,
*Lectures on Polytopes*, Theorem 8.34, the implication (iv) ⇒ (i)). -/
theorem exists_isMSequence_hNumber_of_isShellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    ∃ g, IsMSequence g ∧ ∀ i, K.hNumber (d + 1) i = g i := by
  classical
  exact exists_isMSequence_hNumber_of_isCohenMacaulay (R := ℚ) (isCohenMacaulay_of_isShellable hK)
    hK.finite_faces hK.isPure hne

end TopComb.FaceNumbers
