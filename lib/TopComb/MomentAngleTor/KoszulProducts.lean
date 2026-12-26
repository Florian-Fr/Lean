module

public import TopComb.MomentAngleTor.StrandProduct

/-!
# Products in the cohomology of the Koszul algebra

For a simplicial cocycle `φ` of the full subcomplex `K_J` on the faces with `j` vertices, the sum
of the terms `± φ ρ • u (J ∖ ρ) * v ρ` over the subsets `ρ` of `J` with `j` elements is a cocycle of
the Koszul algebra of the face ring. The classes of these cocycles span the cohomology of the Koszul
algebra, and their products are given by the product cochains on the joins.

## Main definitions and statements

* `TopComb.MomentAngleTor.strandPolynomial J j φ`: the element of the Koszul algebra.
* `TopComb.MomentAngleTor.koszulStrandClass R K J j`: its class.
* `TopComb.MomentAngleTor.koszulStrandClass_mul`,
  `TopComb.MomentAngleTor.koszulStrandClass_mul_of_not_disjoint`: the products.
* `TopComb.MomentAngleTor.koszulStrandClass_eq_zero_iff`,
  `TopComb.MomentAngleTor.range_koszulStrandClass`: the kernel and the image.
* `TopComb.MomentAngleTor.koszulStrandEquiv`: the part of a squarefree multidegree is the reduced
  cohomology of a full subcomplex; `TopComb.MomentAngleTor.koszulPart_fullExp_eq_bot`: the parts of
  the other multidegrees are zero.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FaceRing TopComb.SetChain TopComb.PolyhedralProducts
  TopComb.MomentAngleRing PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R]

/-- The sum of the terms `± φ ρ • u (J ∖ ρ) * v ρ` over the subsets `ρ` of `J` with `j` elements, in
the Koszul algebra of the polynomial ring. -/
def strandPolynomial (J : Finset ι) (j : ℕ) (φ : Finset ι → R) : ExtAlgebra ι (MvPolynomial ι R) :=
  fun α => MvPolynomial.monomial (faceExp (J \ α))
    (if α ⊆ J ∧ #(J \ α) = j then swapSign R (J \ α) J * φ (J \ α) else 0)

variable {J : Finset ι} {j : ℕ} {φ : Finset ι → R}

theorem coefs_strandPolynomial (α : Finset ι) (m : ι →₀ ℕ) :
    coefs R (strandPolynomial J j φ) α m = if faceExp (J \ α) = m then
      if α ⊆ J ∧ #(J \ α) = j then swapSign R (J \ α) J * φ (J \ α) else 0 else 0 :=
  MvPolynomial.coeff_monomial _ _ _

theorem extMap_strandPolynomial :
    extMap R (squarefreePart ι R) (strandPolynomial J j φ) = strandCochain R J j φ := by
  refine KoszulModel.ext fun α ρ => ?_
  refine (squarefreePart_apply R (strandPolynomial J j φ α) ρ).trans ?_
  refine (coefs_strandPolynomial α (faceExp ρ)).trans ?_
  rw [strandCochain_apply]
  have h : faceExp (J \ α) = faceExp ρ ↔ J \ α = ρ :=
    ⟨fun h => by rw [← support_faceExp (J \ α), h, support_faceExp], congrArg _⟩
  rw [if_congr h rfl rfl]
  by_cases h₁ : J \ α = ρ
  · subst h₁
    rw [ite_eq_left rfl]
    refine if_congr ⟨fun h => ⟨(Finset.sdiff_sdiff_eq_self h.1).symm, sdiff_subset, h.2⟩,
      fun h => ⟨?_, h.2.2⟩⟩ rfl rfl
    rw [h.1]
    exact sdiff_subset
  · rw [ite_eq_right h₁, ite_eq_right]
    rintro ⟨rfl, h₂, -⟩
    exact h₁ (Finset.sdiff_sdiff_eq_self h₂)

theorem strandPolynomial_mem_polyPart :
    strandPolynomial J j φ ∈ polyPart R fullExp (faceExp J) := by
  intro α m h
  rw [coefs_strandPolynomial]
  refine ite_eq_right_iff.mpr fun h₁ => ite_eq_right fun h₂ => h ?_
  subst h₁
  ext i
  rw [fullExp, Finsupp.add_apply, faceExp_apply, faceExp_apply, faceExp_apply]
  by_cases hα : i ∈ α
  · simp [hα, h₂.1 hα]
  · simp [hα]

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι}

theorem polyToFace_strandPolynomial_mem_cocycles
    (hφ : φ ∈ cocyclesOfCard R (restrictFaces K J) j) :
    polyToFace R K (strandPolynomial J j φ) ∈ (faceKoszulDG R K).cocycles := by
  rw [DGData.mem_cocycles, ← polyToFace_koszulD, polyToFace_eq_zero_iff]
  intro α m hm
  by_cases h : ∃ i, IsFirstDouble (fullExp α m) i
  · obtain ⟨i, hi⟩ := h
    rw [coefs_koszulD]
    refine sum_eq_zero fun j hj => ?_
    split_ifs with hjm
    · rw [strandPolynomial_mem_polyPart _ _ fun h₁ => ?_, mul_zero]
      rw [fullExp_insert (mem_compl.mp hj) hjm] at h₁
      have h₂ := hi.1
      rw [h₁, faceExp_apply] at h₂
      split_ifs at h₂ <;> omega
    · rfl
  · obtain ⟨h₁, h₂⟩ := exists_eq_faceExp (not_exists.mp h)
    have h₃ := strandCochain_mem_modelCocycles_iff.mpr hφ α m.support hm h₂
    rw [← extMap_strandPolynomial] at h₃
    rw [h₁]
    refine (squarefreePart_apply R (koszulD MvPolynomial.X (strandPolynomial J j φ) α)
      m.support).symm.trans (Eq.trans ?_ h₃)
    have h₄ : (fun i => squarefreePart ι R (MvPolynomial.X i)) = SquarefreeAlgebra.gen R :=
      funext fun i => MvPolynomial.aeval_X _ i
    have h₅ := extMap_koszulD R (squarefreePart ι R) MvPolynomial.X (strandPolynomial J j φ)
    rw [h₄] at h₅
    exact congrFun (congrFun h₅ α) m.support

variable (R K) in
/-- The class of the simplicial cocycle `φ` of `K_J` in the cohomology of the Koszul algebra. -/
def koszulStrandClass (J : Finset ι) (j : ℕ) :
    cocyclesOfCard R (restrictFaces K J) j →ₗ[R] (faceKoszulDG R K).Cohomology :=
  (koszulCohomologyEquiv R K).symm.toLinearMap ∘ₗ strandClass R K J j

theorem koszulCohomologyEquiv_koszulStrandClass (φ : cocyclesOfCard R (restrictFaces K J) j) :
    koszulCohomologyEquiv R K (koszulStrandClass R K J j φ) = strandClass R K J j φ :=
  (koszulCohomologyEquiv R K).apply_symm_apply _

/-- The class is represented by the sum of the terms `± φ ρ • u (J ∖ ρ) * v ρ`. -/
theorem koszulStrandClass_eq_cls (φ : cocyclesOfCard R (restrictFaces K J) j) :
    koszulStrandClass R K J j φ = (faceKoszulDG R K).cls ⟨polyToFace R K (strandPolynomial J j φ.1),
      polyToFace_strandPolynomial_mem_cocycles φ.2⟩ := by
  refine (koszulCohomologyEquiv R K).symm_apply_eq.mpr ?_
  rw [koszulCohomologyEquiv_cls, strandClass_apply]
  exact congrArg (complementRestrictEquiv R K)
    (congrArg (modelClass R K) (Subtype.ext extMap_strandPolynomial.symm))

/-- The kernel consists of the simplicial coboundaries. -/
theorem koszulStrandClass_eq_zero_iff (φ : cocyclesOfCard R (restrictFaces K J) j) :
    koszulStrandClass R K J j φ = 0 ↔ φ.1 ∈ coboundariesOfCard R (restrictFaces K J) j := by
  rw [← strandClass_eq_zero_iff, ← koszulCohomologyEquiv_koszulStrandClass]
  exact (koszulCohomologyEquiv R K).toLinearEquiv.map_eq_zero_iff.symm

variable (R K) in
/-- **The other multidegrees**: the part of the cohomology of the Koszul algebra for a multidegree
with an entry at least two is zero. -/
theorem koszulPart_fullExp_eq_bot {a : ι →₀ ℕ} {i : ι} (h : 2 ≤ a i) :
    koszulPart R K fullExp a = ⊥ := by
  have h₁ := map_koszulPart_multidegree (R := R) (K := K) a
  rw [multidegreePart_eq_bot h] at h₁
  exact Submodule.map_eq_bot_iff.mp h₁

/-- The image is the part of the multidegree `J` and the degree `j + |J|`. -/
theorem range_koszulStrandClass (J : Finset ι) (j : ℕ) :
    LinearMap.range (koszulStrandClass R K J j) =
      koszulPart R K fullExp (faceExp J) ⊓ koszulPart R K monomialDegree (j + #J) := by
  let e := (koszulCohomologyEquiv R K).toLinearEquiv
  apply Submodule.map_injective_of_injective e.injective
  have h : (LinearMap.range (koszulStrandClass R K J j)).map e.toLinearMap =
      LinearMap.range (strandClass R K J j) := by
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext koszulCohomologyEquiv_koszulStrandClass)
  refine h.trans ?_
  rw [range_strandClass, Submodule.map_inf _ e.injective, map_koszulPart_multidegree,
    map_koszulPart_degree, multidegreePart_faceExp]

variable (R K) in
/-- **The part of the squarefree multidegree `J`** of the cohomology of the Koszul algebra is, in
the degree `j + |J|`, the reduced simplicial cohomology of the full subcomplex `K_J` on the faces
with `j` vertices, that is, in the degree `j - 1`. -/
def koszulStrandEquiv (J : Finset ι) (j : ℕ) : CohomologyOfCard R (restrictFaces K J) j ≃ₗ[R]
    ↥(koszulPart R K fullExp (faceExp J) ⊓ koszulPart R K monomialDegree (j + #J)) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext φ
    exact (koszulStrandClass_eq_zero_iff φ).symm)).trans
      ((koszulStrandClass R K J j).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (range_koszulStrandClass J j)))

variable (R K) in
theorem koszulStrandEquiv_mk (φ : cocyclesOfCard R (restrictFaces K J) j) :
    (koszulStrandEquiv R K J j (Submodule.Quotient.mk φ)).1 = koszulStrandClass R K J j φ := rfl

variable (R K) in
theorem koszulCohomologyEquiv_smul (r : R) (x : (faceKoszulDG R K).Cohomology) :
    koszulCohomologyEquiv R K (r • x) = r • koszulCohomologyEquiv R K x :=
  (koszulCohomologyEquiv R K).toLinearEquiv.map_smul r x

/-- **Products in the cohomology of the Koszul algebra**, for disjoint sets `I` and `J`: the product
of the classes of `φ` and `ψ` is the class of the product cochain on the join of `K_I` and `K_J`,
restricted to `K_{I ∪ J}`, with the sign `(-1)^(q * |I|) * (-1)^#{(i, j) ∈ I × J : j < i}`. -/
theorem koszulStrandClass_mul {I J : Finset ι} {p q : ℕ} (hIJ : Disjoint I J)
    (φ : cocyclesOfCard R (restrictFaces K I) p) (ψ : cocyclesOfCard R (restrictFaces K J) q) :
    koszulStrandClass R K I p φ * koszulStrandClass R K J q ψ = joinSign R I J q •
      koszulStrandClass R K (I ∪ J) (p + q) ⟨_, joinCochain_mem_cocyclesOfCard hIJ φ.2 ψ.2⟩ := by
  apply (koszulCohomologyEquiv R K).injective
  rw [map_mul, koszulCohomologyEquiv_smul, koszulCohomologyEquiv_koszulStrandClass,
    koszulCohomologyEquiv_koszulStrandClass, koszulCohomologyEquiv_koszulStrandClass,
    strandClass_mul hIJ]

/-- **Products in the cohomology of the Koszul algebra** are zero for intersecting sets. -/
theorem koszulStrandClass_mul_of_not_disjoint {I J : Finset ι} {p q : ℕ} (hIJ : ¬ Disjoint I J)
    (φ : cocyclesOfCard R (restrictFaces K I) p) (ψ : cocyclesOfCard R (restrictFaces K J) q) :
    koszulStrandClass R K I p φ * koszulStrandClass R K J q ψ = 0 := by
  apply (koszulCohomologyEquiv R K).injective
  rw [map_mul, map_zero, koszulCohomologyEquiv_koszulStrandClass,
    koszulCohomologyEquiv_koszulStrandClass, strandClass_mul_of_not_disjoint hIJ]

end TopComb.MomentAngleTor
