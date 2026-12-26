module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.AdjoinRoot
public import TopComb.QuasitoricManifolds.DavisJanuszkiewicz
public import TopComb.QuasitoricManifolds.Examples

/-!
# The cohomology rings of Hirzebruch surfaces and of the Klein bottle

For the characteristic function `squareCharacteristic a` of the square, the quotient of the face
ring by the linear forms has the presentation `R[x, y]/(x², y (y + a x))`.

In this file the name Hirzebruch surface with the parameter `a` stands for the quasitoric space
`quasitoricSpace square (squareCharacteristic a)`, a quotient of `S³ × S³`; the description as a
bundle of projective lines is not proved here. The small covers of the square are identified with
the torus and the Klein bottle in `TopComb.QuasitoricManifolds.SquareSurfaces`.

* `squareQuotientEquiv`: this presentation.
* `exists_quasitoricCohomologyEquiv_square`: **the cohomology ring of the Hirzebruch surface** with
  the parameter `a` is `R[x, y]/(x², y (y + a x))`, for every commutative ring `R`, where `x` and
  `y` have the degree two.
* `exists_smallCoverCohomologyEquiv_square`: the small cover for `a ∈ 𝔽₂` has the mod 2 cohomology
  ring `𝔽₂[x, y]/(x², y (y + a x))`, where `x` and `y` have the degree one. For `a = 0` it is the
  torus, and for `a = 1` it is the Klein bottle.
* `isEmpty_homeomorph_smallCover_square`: these two surfaces are not homeomorphic.
* `isEmpty_homeomorph_quasitoricSpace_square`: Hirzebruch surfaces with an even and an odd parameter
  are not homeomorphic.

## References

* F. Hirzebruch, *Über eine Klasse von einfachzusammenhängenden komplexen Mannigfaltigkeiten*,
  Math. Ann. 124 (1951), 77–86.
* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public noncomputable section

open Set TauCeti TopComb.FaceRing TopComb.PolyhedralProducts PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-! ### The presentation -/

section Presentation

variable (R : Type*) [CommRing R] (b : R)

/-- The ideal `(x², y (y + b x))` of `R[x, y]`. -/
def squareRelations : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 0,
    MvPolynomial.X 1 * (MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0)}

/-- The ring `R[x, y]/(x², y (y + b x))`. -/
abbrev SquareRing := MvPolynomial (Fin 2) R ⧸ squareRelations R b

/-- The generators `x` and `y`. -/
def squareVar (i : Fin 2) : SquareRing R b := Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem squareVar_zero_mul_self : squareVar R b 0 * squareVar R b 0 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (.inl rfl))

theorem squareVar_one_mul :
    squareVar R b 1 * (squareVar R b 1 + algebraMap R _ b * squareVar R b 0) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (.inr rfl))

variable {R b} in
/-- The homomorphism from `R[x, y]/(x², y (y + b x))` for two elements that satisfy the relations.
-/
def squareLift {A : Type*} [CommRing A] [Algebra R A] (u v : A) (hu : u * u = 0)
    (hv : v * (v + algebraMap R A b * u) = 0) : SquareRing R b →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![u, v]) fun p hp => by
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := R) ![u, v]))).mpr ?_ hp
    rintro _ (rfl | rfl)
    · simpa using hu
    · simpa using hv

variable {R b} in
theorem squareLift_var {A : Type*} [CommRing A] [Algebra R A] {u v : A} (hu : u * u = 0)
    (hv : v * (v + algebraMap R A b * u) = 0) (i : Fin 2) :
    squareLift u v hu hv (squareVar R b i) = ![u, v] i := MvPolynomial.aeval_X _ i

/-- The values of the variables of the vertices of the square. -/
def squareValue : Fin 2 ⊕ Fin 2 → SquareRing R b :=
  Sum.elim (fun _ => squareVar R b 0)
    ![squareVar R b 1, squareVar R b 1 + algebraMap R _ b * squareVar R b 0]

/-- The homomorphism of the face ring of the square to `R[x, y]/(x², y (y + b x))`. -/
def squareFaceRingHom : square.StanleyReisnerRing R →ₐ[R] SquareRing R b :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (squareValue R b)) fun p hp => by
    rw [MvPolynomial.stanleyReisnerIdeal_def] at hp
    refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := R)
      (squareValue R b)))).mpr ?_ hp
    rintro _ ⟨σ, hσ, rfl⟩
    have h : σ.Nonempty ∧ σ ∉ square := by
      rw [mem_ofPred_eq, coe_mem_faceIdeal_iff, not_or] at hσ
      exact ⟨Finset.nonempty_iff_ne_empty.mpr hσ.1, hσ.2⟩
    have h' : ({.inl 0, .inl 1} : Finset (Fin 2 ⊕ Fin 2)) ⊆ σ ∨ {.inr 0, .inr 1} ⊆ σ := by
      by_contra h''
      rw [not_or] at h''
      exact h.2 (mem_square.mpr ⟨h.1, h''⟩)
    have key (τ : Finset (Fin 2 ⊕ Fin 2)) (hτ : τ ⊆ σ) (h₀ : ∏ i ∈ τ, squareValue R b i = 0) :
        MvPolynomial.aeval (squareValue R b) (MvPolynomial.squarefreeMonomial R σ) = 0 := by
      rw [MvPolynomial.squarefreeMonomial_def, map_prod]
      simp only [MvPolynomial.aeval_X]
      exact zero_dvd_iff.mp (h₀ ▸ Finset.prod_dvd_prod_of_subset _ _ _ hτ)
    rcases h' with h' | h'
    · refine key _ h' ?_
      rw [Finset.prod_pair (by decide)]
      exact squareVar_zero_mul_self R b
    · refine key _ h' ?_
      rw [Finset.prod_pair (by decide)]
      exact squareVar_one_mul R b

theorem squareFaceRingHom_var (i : Fin 2 ⊕ Fin 2) :
    squareFaceRingHom R b (MvPolynomial.stanleyReisnerVar R square.faceIdeal i) =
      squareValue R b i := by
  rw [MvPolynomial.stanleyReisnerVar_def, MvPolynomial.stanleyReisnerMk_def]
  exact MvPolynomial.aeval_X (R := R) (squareValue R b) i

/-- The variable of a vertex of the square in the quotient by the linear forms. -/
abbrev squareClass (i : Fin 2 ⊕ Fin 2) : ParamQuotient square (squareCharacteristic b) :=
  paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar R square.faceIdeal i)

theorem paramMap_square_zero : paramMap square (squareCharacteristic b) (MvPolynomial.X 0) =
    MvPolynomial.stanleyReisnerVar R square.faceIdeal (.inl 0) -
      MvPolynomial.stanleyReisnerVar R square.faceIdeal (.inl 1) := by
  rw [paramMap_X, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [squareCharacteristic, sub_eq_add_neg]

theorem paramMap_square_one : paramMap square (squareCharacteristic b) (MvPolynomial.X 1) =
    b • MvPolynomial.stanleyReisnerVar R square.faceIdeal (.inl 1) +
      (MvPolynomial.stanleyReisnerVar R square.faceIdeal (.inr 0) -
        MvPolynomial.stanleyReisnerVar R square.faceIdeal (.inr 1)) := by
  rw [paramMap_X, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [squareCharacteristic, sub_eq_add_neg]

theorem squareClass_inl : squareClass R b (.inl 0) = squareClass R b (.inl 1) := by
  have h : paramQuotientMk square (squareCharacteristic b)
      (paramMap square (squareCharacteristic b) (MvPolynomial.X 0)) = 0 :=
    paramQuotientMk_eq_zero_iff.mpr (Ideal.subset_span ⟨0, rfl⟩)
  rw [paramMap_square_zero, map_sub] at h
  exact sub_eq_zero.mp h

theorem squareClass_inr : squareClass R b (.inr 1) =
    squareClass R b (.inr 0) + algebraMap R _ b * squareClass R b (.inl 1) := by
  have h : paramQuotientMk square (squareCharacteristic b)
      (paramMap square (squareCharacteristic b) (MvPolynomial.X 1)) = 0 :=
    paramQuotientMk_eq_zero_iff.mpr (Ideal.subset_span ⟨1, rfl⟩)
  rw [paramMap_square_one, map_add, map_sub, map_smul, Algebra.smul_def, ← add_sub_assoc,
    sub_eq_zero] at h
  exact h.symm.trans (add_comm _ _)

theorem squareClass_mul (i j : Fin 2 ⊕ Fin 2) (hij : i ≠ j) (h : {i, j} ∉ square) :
    squareClass R b i * squareClass R b j = 0 := by
  rw [← map_mul]
  refine (congrArg _ ?_).trans (map_zero _)
  rw [MvPolynomial.stanleyReisnerVar_def, MvPolynomial.stanleyReisnerVar_def, ← map_mul,
    MvPolynomial.stanleyReisnerMk_def]
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  rw [MvPolynomial.stanleyReisnerIdeal_def]
  refine Ideal.subset_span ⟨{i, j}, fun h' => ?_, ?_⟩
  · rcases coe_mem_faceIdeal_iff.mp h' with h' | h'
    · exact Finset.insert_ne_empty _ _ h'
    · exact h h'
  · rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair hij]

/-- The homomorphism of the quotient by the linear forms to `R[x, y]/(x², y (y + b x))`. -/
def squareQuotientHom :
    ParamQuotient square (squareCharacteristic b) →ₐ[R] SquareRing R b :=
  Ideal.Quotient.liftₐ _ (squareFaceRingHom R b) fun p hp => by
    refine (Ideal.span_le (I := RingHom.ker (squareFaceRingHom R b))).mpr ?_ hp
    rintro _ ⟨j, rfl⟩
    change squareFaceRingHom R b _ = 0
    fin_cases j
    · change squareFaceRingHom R b (paramMap _ _ (MvPolynomial.X 0)) = 0
      rw [paramMap_square_zero, map_sub, squareFaceRingHom_var, squareFaceRingHom_var]
      exact sub_self _
    · change squareFaceRingHom R b (paramMap _ _ (MvPolynomial.X 1)) = 0
      rw [paramMap_square_one, map_add, map_sub, map_smul, squareFaceRingHom_var,
        squareFaceRingHom_var, squareFaceRingHom_var]
      refine (congrArg₂ _ (Algebra.smul_def b (squareVar R b 0)) rfl).trans ?_
      change _ + (squareVar R b 1 - (squareVar R b 1 + _)) = 0
      ring

theorem squareQuotientHom_class (i : Fin 2 ⊕ Fin 2) :
    squareQuotientHom R b (squareClass R b i) = squareValue R b i :=
  squareFaceRingHom_var R b i

/-- The homomorphism of `R[x, y]/(x², y (y + b x))` to the quotient by the linear forms. -/
def squareQuotientInv :
    SquareRing R b →ₐ[R] ParamQuotient square (squareCharacteristic b) :=
  squareLift (squareClass R b (.inl 1)) (squareClass R b (.inr 0))
    (by
      nth_rw 1 [← squareClass_inl]
      exact squareClass_mul R b _ _ (by decide) (by rw [mem_square]; decide))
    (by
      rw [← squareClass_inr]
      exact squareClass_mul R b _ _ (by decide) (by rw [mem_square]; decide))

theorem squareQuotientInv_value (i : Fin 2 ⊕ Fin 2) :
    squareQuotientInv R b (squareValue R b i) = squareClass R b i := by
  have h₀ : squareQuotientInv R b (squareVar R b 0) = squareClass R b (.inl 1) :=
    squareLift_var _ _ 0
  have h₁ : squareQuotientInv R b (squareVar R b 1) = squareClass R b (.inr 0) :=
    squareLift_var _ _ 1
  rcases i with i | i <;> fin_cases i
  · exact h₀.trans (squareClass_inl R b).symm
  · exact h₀
  · exact h₁
  · change squareQuotientInv R b (squareVar R b 1 + _) = _
    rw [map_add, map_mul, AlgHom.commutes, h₀, h₁]
    exact (squareClass_inr R b).symm

/-- **The quotient of the face ring of the square** by the linear forms of `squareCharacteristic b`
is `R[x, y]/(x², y (y + b x))`. -/
def squareQuotientEquiv :
    SquareRing R b ≃ₐ[R] ParamQuotient square (squareCharacteristic b) :=
  AlgEquiv.ofAlgHom (squareQuotientInv R b) (squareQuotientHom R b)
    (by
      refine Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _
        (MvPolynomial.algHom_ext fun i => ?_))
      have h := squareQuotientInv_value R b i
      rw [← squareQuotientHom_class, squareClass, MvPolynomial.stanleyReisnerVar_def,
        MvPolynomial.stanleyReisnerMk_def] at h
      exact h)
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
      change squareQuotientHom R b (squareQuotientInv R b (squareVar R b i)) = squareVar R b i
      fin_cases i
      · exact (congrArg _ (squareQuotientInv_value R b (.inl 1))).trans
          (squareQuotientHom_class R b (.inl 1))
      · exact (congrArg _ (squareQuotientInv_value R b (.inr 0))).trans
          (squareQuotientHom_class R b (.inr 0)))

theorem squareQuotientEquiv_zero :
    squareQuotientEquiv R b (squareVar R b 0) = squareClass R b (.inl 1) :=
  squareQuotientInv_value R b (.inl 1)

theorem squareQuotientEquiv_one :
    squareQuotientEquiv R b (squareVar R b 1) = squareClass R b (.inr 0) :=
  squareQuotientInv_value R b (.inr 0)

end Presentation

/-! ### Squares of elements modulo two -/

section Squares

/-- In `𝔽₂[x, y]/(x², y²)` the square of every element is `0` or `1`. -/
theorem mul_self_squareRing_zero (z : SquareRing (ZMod 2) 0) : z * z = 0 ∨ z * z = 1 := by
  have h₂ : (2 : SquareRing (ZMod 2) 0) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (SquareRing (ZMod 2) 0)) 2]
    exact map_zero _
  have hX (i : Fin 2) : squareVar (ZMod 2) 0 i * squareVar (ZMod 2) 0 i = 0 := by
    fin_cases i
    · exact squareVar_zero_mul_self _ _
    · simpa using squareVar_one_mul (ZMod 2) 0
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  have key : ∃ c : ZMod 2, Ideal.Quotient.mk (squareRelations (ZMod 2) 0) p *
      Ideal.Quotient.mk (squareRelations (ZMod 2) 0) p = algebraMap (ZMod 2) _ (c * c) := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨c, by rw [map_mul]; rfl⟩
    | add p q hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      refine ⟨c + d, ?_⟩
      rw [map_mul] at hc hd
      simp only [map_add, map_mul]
      linear_combination hc + hd + (Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ q -
        algebraMap (ZMod 2) (SquareRing (ZMod 2) 0) c * algebraMap (ZMod 2) _ d) * h₂
    | mul_X p i hp =>
      refine ⟨0, ?_⟩
      have h : Ideal.Quotient.mk (squareRelations (ZMod 2) 0) (MvPolynomial.X i) *
        Ideal.Quotient.mk (squareRelations (ZMod 2) 0) (MvPolynomial.X i) = 0 := hX i
      rw [map_mul, mul_zero, map_zero]
      linear_combination Ideal.Quotient.mk (squareRelations (ZMod 2) 0) p *
        Ideal.Quotient.mk (squareRelations (ZMod 2) 0) p * h
  obtain ⟨c, hc⟩ := key
  rw [hc]
  fin_cases c
  · exact .inl (map_zero _)
  · exact .inr (map_one _)

/-- In `𝔽₂[x, y]/(x², y² + x y)` the square of `y` is neither `0` nor `1`. -/
theorem squareVar_one_mul_self_ne :
    squareVar (ZMod 2) 1 1 * squareVar (ZMod 2) 1 1 ≠ 0 ∧
      squareVar (ZMod 2) 1 1 * squareVar (ZMod 2) 1 1 ≠ 1 := by
  let A := DualNumber (ZMod 2)
  let ε : A := DualNumber.eps
  have hε : ε ≠ 0 := fun h => by simpa [ε] using congrArg TrivSqZeroExt.snd h
  let f : Polynomial A := Polynomial.X ^ 2 + Polynomial.C ε * Polynomial.X
  have hf : (Polynomial.X ^ 2 + Polynomial.C ε * Polynomial.X).Monic := by monicity!
  have hfd : (Polynomial.X ^ 2 + Polynomial.C ε * Polynomial.X).natDegree = 2 := by
    compute_degree!
  let B := AdjoinRoot f
  let r : B := AdjoinRoot.root f
  let e : B := AdjoinRoot.of f ε
  have he : e * e = 0 := by
    rw [← map_mul]
    exact (congrArg _ DualNumber.eps_mul_eps).trans (map_zero _)
  have hr : r * (r + algebraMap (ZMod 2) B 1 * e) = 0 := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [map_add, map_pow, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    rw [map_one]
    linear_combination h
  let φ : SquareRing (ZMod 2) 1 →ₐ[ZMod 2] B := squareLift e r he hr
  have hφ : φ (squareVar (ZMod 2) 1 1) = r := squareLift_var he hr 1
  have key (c : A) : AdjoinRoot.mk f (Polynomial.C ε * Polynomial.X + Polynomial.C c) ≠ 0 := by
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hf (fun h => hε ?_) ?_
    · simpa using congrArg (fun p => p.coeff 1) h
    · refine lt_of_lt_of_eq ?_ hfd.symm
      exact (Polynomial.natDegree_linear_le).trans_lt one_lt_two
  rw [map_one, one_mul] at hr
  constructor
  · intro h
    refine key 0 ?_
    have h' := congrArg φ h
    rw [map_mul, hφ, map_zero] at h'
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_zero, map_zero]
    linear_combination hr - h'
  · intro h
    refine key 1 ?_
    have h' := congrArg φ h
    rw [map_mul, hφ, map_one] at h'
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one, map_one]
    linear_combination hr - h'

/-- The rings `𝔽₂[x, y]/(x², y²)` and `𝔽₂[x, y]/(x², y² + x y)` are not isomorphic. -/
theorem isEmpty_squareRing_ringEquiv :
    IsEmpty (SquareRing (ZMod 2) 0 ≃+* SquareRing (ZMod 2) 1) := by
  refine ⟨fun e => ?_⟩
  have h := mul_self_squareRing_zero (e.symm (squareVar (ZMod 2) 1 1))
  rw [← map_mul, EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_one_iff] at h
  exact h.elim squareVar_one_mul_self_ne.1 squareVar_one_mul_self_ne.2

end Squares

/-! ### The cohomology rings -/

section Cohomology

/-- **The cohomology ring of a Hirzebruch surface** (F. Hirzebruch, 1951): for every commutative
ring `R` the ring `H*(M; R)` of `M = quasitoricSpace square (squareCharacteristic a)` is
`R[x, y]/(x², y (y + a x))`. Here `x` and `y` are the first Chern classes of the canonical line
bundles of the vertices `inl 1` and `inr 0`. -/
theorem exists_quasitoricCohomologyEquiv_square (R : Type) [CommRing R] (a : ℤ) :
    ∃ Φ : SquareRing R (a : R) ≃ₐ[R]
        CohomologyRing R (TopCat.of (quasitoricSpace square (squareCharacteristic a))),
      ∀ f g : C(quasitoricSpace square (squareCharacteristic a), MilnorJoin.Base Circle),
        IsCircleVertexMap (.inl 1) f → IsCircleVertexMap (.inr 0) g →
          Φ (squareVar R _ 0) = ringPull R f (cohomologyOf 2 (circleChern R)) ∧
            Φ (squareVar R _ 1) = ringPull R g (cohomologyOf 2 (circleChern R)) := by
  have key : ∀ (K : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2))
      (Λ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) R), ofFacets squareFacets = K →
      (squareCharacteristic a).map (algebraMap ℤ R) = Λ →
      IsCharacteristic K (squareCharacteristic a) →
      ∃ Φ : ParamQuotient K Λ ≃ₐ[R]
          CohomologyRing R (TopCat.of (quasitoricSpace K (squareCharacteristic a))),
        ∀ i (f : C(quasitoricSpace K (squareCharacteristic a), MilnorJoin.Base Circle)),
          IsCircleVertexMap i f →
            Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar R K.faceIdeal i)) =
              ringPull R f (cohomologyOf 2 (circleChern R)) := by
    rintro _ _ rfl rfl hΛ
    exact exists_quasitoricCohomologyEquiv_of_isShellingOrder R (by decide)
      isShellingOrder_squareFacets hΛ
  obtain ⟨Φ, hΦ⟩ := key square (squareCharacteristic (a : R)) ofFacets_squareFacets (by
    ext i j
    rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [squareCharacteristic])
    (isCharacteristic_squareCharacteristic a)
  refine ⟨(squareQuotientEquiv R (a : R)).trans Φ, fun f g hf hg => ⟨?_, ?_⟩⟩
  · exact (congrArg Φ (squareQuotientEquiv_zero R _)).trans (hΦ _ f hf)
  · exact (congrArg Φ (squareQuotientEquiv_one R _)).trans (hΦ _ g hg)

/-- **The mod 2 cohomology rings of the torus and of the Klein bottle**: for `a ∈ 𝔽₂` the ring
`H*(M; 𝔽₂)` of `M = smallCover square (squareCharacteristic a)` is `𝔽₂[x, y]/(x², y (y + a x))`.
Here `x` and `y` are the first Stiefel–Whitney classes of the canonical line bundles of the vertices
`inl 1` and `inr 0`. -/
theorem exists_smallCoverCohomologyEquiv_square (a : ZMod 2) :
    ∃ Φ : SquareRing (ZMod 2) a ≃ₐ[ZMod 2]
        CohomologyRing (ZMod 2) (TopCat.of (smallCover square (squareCharacteristic a))),
      ∀ f g : C(smallCover square (squareCharacteristic a), MilnorJoin.Base ℤˣ),
        IsSignVertexMap (.inl 1) f → IsSignVertexMap (.inr 0) g →
          Φ (squareVar (ZMod 2) _ 0) = ringPull (ZMod 2) f (cohomologyOf 1 universalSign) ∧
            Φ (squareVar (ZMod 2) _ 1) = ringPull (ZMod 2) g (cohomologyOf 1 universalSign) := by
  have key : ∀ (K : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2)), ofFacets squareFacets = K →
      IsCharacteristic K (squareCharacteristic a) →
      ∃ Φ : ParamQuotient K (squareCharacteristic a) ≃ₐ[ZMod 2]
          CohomologyRing (ZMod 2) (TopCat.of (smallCover K (squareCharacteristic a))),
        ∀ i (f : C(smallCover K (squareCharacteristic a), MilnorJoin.Base ℤˣ)),
          IsSignVertexMap i f →
            Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar (ZMod 2) K.faceIdeal i)) =
              ringPull (ZMod 2) f (cohomologyOf 1 universalSign) := by
    rintro _ rfl hΛ
    exact exists_smallCoverCohomologyEquiv_of_isShellingOrder (by decide)
      isShellingOrder_squareFacets hΛ
  obtain ⟨Φ, hΦ⟩ := key square ofFacets_squareFacets (isCharacteristic_squareCharacteristic a)
  refine ⟨(squareQuotientEquiv (ZMod 2) a).trans Φ, fun f g hf hg => ⟨?_, ?_⟩⟩
  · exact (congrArg Φ (squareQuotientEquiv_zero _ _)).trans (hΦ _ f hf)
  · exact (congrArg Φ (squareQuotientEquiv_one _ _)).trans (hΦ _ g hg)

/-- **The small covers of the square** for `a = 0`, the torus, and for `a = 1`, the Klein bottle,
are not homeomorphic, by their mod 2 cohomology rings. -/
theorem isEmpty_homeomorph_smallCover_square :
    IsEmpty (smallCover square (squareCharacteristic (0 : ZMod 2)) ≃ₜ
      smallCover square (squareCharacteristic (1 : ZMod 2))) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨Φ, -⟩ := exists_smallCoverCohomologyEquiv_square 0
  obtain ⟨Ψ, -⟩ := exists_smallCoverCohomologyEquiv_square 1
  let e := AlgEquiv.ofBijective _ (bijective_ringPull (ZMod 2) h.symm.toHomotopyEquiv)
  exact isEmpty_squareRing_ringEquiv.elim ((Φ.trans e).trans Ψ.symm).toRingEquiv

/-- **Hirzebruch surfaces with an even and with an odd parameter are not homeomorphic**
(F. Hirzebruch, 1951), by their mod 2 cohomology rings. -/
theorem isEmpty_homeomorph_quasitoricSpace_square {a b : ℤ} (ha : Even a) (hb : Odd b) :
    IsEmpty (quasitoricSpace square (squareCharacteristic a) ≃ₜ
      quasitoricSpace square (squareCharacteristic b)) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨Φ, -⟩ := exists_quasitoricCohomologyEquiv_square (ZMod 2) a
  obtain ⟨Ψ, -⟩ := exists_quasitoricCohomologyEquiv_square (ZMod 2) b
  let e := AlgEquiv.ofBijective _ (bijective_ringPull (ZMod 2) h.symm.toHomotopyEquiv)
  have e' := ((Φ.trans e).trans Ψ.symm).toRingEquiv
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr ha.two_dvd,
    ZMod.intCast_eq_one_iff_odd.mpr hb] at e'
  exact isEmpty_squareRing_ringEquiv.elim e'

end Cohomology

end TopComb.QuasitoricManifolds
