module

public import TopComb.MomentAngleTor.VanishingProducts

/-!
# The decomposition of `Tor` over a commutative ring

The group `Tor_i(R[K], R)` over the polynomial ring is the product, over the sets `J` with at least
`i` elements, of the reduced cohomology groups of the full subcomplexes `K_J` on the faces with
`|J| - i` vertices, that is, in the degree `|J| - i - 1`. This is the formula of Hochster with
coefficients in an arbitrary commutative ring. Over a field, the formula with the dual spaces of the
homology groups is `TopComb.FaceRing.koszulHomologyEquiv`.

## Main definitions and statements

* `TopComb.MomentAngleTor.strandSumEquiv`: the decomposition of the part of the cohomology of the
  Koszul algebra for `i` exterior generators.
* `TopComb.MomentAngleTor.torEquivStrandSum`: the decomposition of `Tor`.

## References

* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, 1977.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FaceRing TopComb.PolyhedralProducts PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### Sums of linear maps -/

section Sums

variable {R A κ : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Fintype κ] {M : κ → Type*}
  [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]

/-- The sum of a finite family of linear maps on the product of the modules. -/
def familySum (f : ∀ k, M k →ₗ[R] A) : (∀ k, M k) →ₗ[R] A := ∑ k, f k ∘ₗ LinearMap.proj k

theorem familySum_apply (f : ∀ k, M k →ₗ[R] A) (x : ∀ k, M k) :
    familySum f x = ∑ k, f k (x k) := by
  rw [familySum, LinearMap.sum_apply]
  rfl

theorem range_familySum_le (f : ∀ k, M k →ₗ[R] A) {P : Submodule R A} (h : ∀ k x, f k x ∈ P) :
    LinearMap.range (familySum f) ≤ P := by
  rintro _ ⟨x, rfl⟩
  rw [familySum_apply]
  exact Submodule.sum_mem _ fun k _ => h k (x k)

theorem familySum_single [DecidableEq κ] (f : ∀ k, M k →ₗ[R] A) (k : κ) (x : M k) :
    familySum f (Pi.single k x) = f k x := by
  rw [familySum_apply, sum_eq_single k, Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, map_zero]
  · exact fun h => absurd (mem_univ _) h

theorem familySum_injective {W : κ → Submodule R A} (hW : iSupIndep W) (f : ∀ k, M k →ₗ[R] A)
    (hf : ∀ k, Function.Injective (f k)) (hfW : ∀ k x, f k x ∈ W k) :
    Function.Injective (familySum f) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => funext fun k => ?_
  rw [familySum_apply] at hx
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hW univ _
    (fun k _ => hfW k (x k)) hx k (mem_univ k)
  exact hf k (h.trans (map_zero _).symm)

end Sums

/-! ### The decomposition -/

variable {ι : Type} [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R]
  (K : PreAbstractSimplicialComplex ι)

/-- The product of the reduced cohomology groups of the full subcomplexes `K_J` on the faces with
`|J| - i` vertices, over the sets `J` with at least `i` elements. -/
abbrev StrandSum (i : ℕ) : Type :=
  ∀ J : {J : Finset ι // i ≤ #J}, CohomologyOfCard R (restrictFaces K J.1) (#J.1 - i)

/-- The inclusion of the reduced cohomology of `K_J` into the cohomology of the Koszul algebra. -/
def strandInclusion (J : Finset ι) (j : ℕ) : CohomologyOfCard R (restrictFaces K J) j →ₗ[R]
    (faceKoszulDG R K).Cohomology :=
  Submodule.subtype _ ∘ₗ (koszulStrandEquiv R K J j).toLinearMap

/-- The sum of the inclusions. -/
def strandSumMap (i : ℕ) : StrandSum R K i →ₗ[R] (faceKoszulDG R K).Cohomology :=
  familySum (M := fun J : {J : Finset ι // i ≤ #J} =>
    CohomologyOfCard R (restrictFaces K J.1) (#J.1 - i))
    fun J => strandInclusion R K J.1 (#J.1 - i)

variable {R K}

theorem strandInclusion_mem (J : Finset ι) (j : ℕ)
    (x : CohomologyOfCard R (restrictFaces K J) j) :
    strandInclusion R K J j x ∈ koszulPart R K fullExp (faceExp J) :=
  (koszulStrandEquiv R K J j x).2.1

theorem strandInclusion_mem_exteriorDegree (J : Finset ι) (j : ℕ)
    (x : CohomologyOfCard R (restrictFaces K J) j) :
    strandInclusion R K J j x ∈ koszulPart R K exteriorDegree (#J - j) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact koszulStrandClass_mem_exteriorDegree φ

theorem strandInclusion_injective (J : Finset ι) (j : ℕ) :
    Function.Injective (strandInclusion R K J j) :=
  Subtype.val_injective.comp (koszulStrandEquiv R K J j).injective

variable (R K) in
theorem iSupIndep_koszulPart_fullExp : iSupIndep (koszulPart R K fullExp) :=
  iSupIndep_koszulPart R K (t := id) Function.injective_id fun _ _ _ hj hm => fullExp_insert hj hm

theorem strandSumMap_injective (i : ℕ) : Function.Injective (strandSumMap R K i) := by
  have hinj : Function.Injective fun J : {J : Finset ι // i ≤ #J} => faceExp J.1 :=
    fun I J h => Subtype.ext (by
      have := congrArg Finsupp.support h
      simpa only [support_faceExp] using this)
  exact familySum_injective ((iSupIndep_koszulPart_fullExp R K).comp hinj) _
    (fun J => strandInclusion_injective J.1 (#J.1 - i))
    fun J x => strandInclusion_mem J.1 (#J.1 - i) x

theorem range_strandSumMap (i : ℕ) :
    LinearMap.range (strandSumMap R K i) = koszulPart R K exteriorDegree i := by
  classical
  apply le_antisymm
  · refine range_familySum_le _ fun J x => ?_
    have h := strandInclusion_mem_exteriorDegree J.1 (#J.1 - i) x
    rwa [Nat.sub_sub_self J.2] at h
  · intro c hc
    obtain ⟨φ, hφ⟩ := exists_sum_koszulStrandClass c
    refine mem_of_iSupIndep (isInternal_koszulPart_exteriorDegree R K).submodule_iSupIndep _
      (fun a : Finset ι × ℕ => #a.1 - a.2) _
      (fun a => koszulStrandClass_mem_exteriorDegree (φ a.1 a.2)) (fun a h₁ => ?_) hφ hc
    by_cases h₂ : #a.1 < a.2
    · have h₀ := koszulStrandClass_eq_zero_of_card_le h₂.le (by omega) (φ a.1 a.2)
      exact h₀ ▸ Submodule.zero_mem _
    · obtain ⟨J, j⟩ := a
      dsimp only at h₁ h₂ ⊢
      obtain rfl : j = #J - i := by omega
      have hJ : i ≤ #J := by omega
      exact ⟨Pi.single ⟨J, hJ⟩ (Submodule.Quotient.mk (φ J (#J - i))), familySum_single _ _ _⟩

variable (R K)

/-- **The decomposition of the part for `i` exterior generators** of the cohomology of the Koszul
algebra as the product of the reduced cohomology groups of the full subcomplexes. -/
def strandSumEquiv (i : ℕ) : StrandSum R K i ≃ₗ[R] koszulPart R K exteriorDegree i :=
  (LinearEquiv.ofInjective _ (strandSumMap_injective i)).trans
    (LinearEquiv.ofEq _ _ (range_strandSumMap i))

/-- **Hochster's formula over a commutative ring** (M. Hochster, 1977, over fields): the group
`Tor_i(R[K], R)` over the polynomial ring is the product, over the sets `J` with at least `i`
elements, of the reduced cohomology groups of `K_J` in the degrees `|J| - i - 1`. -/
def torEquivStrandSum (i : ℕ) : FaceTor R K i ≃+ StrandSum R K i :=
  (torEquivKoszulPart R K i).trans (strandSumEquiv R K i).symm.toAddEquiv

end TopComb.MomentAngleTor
