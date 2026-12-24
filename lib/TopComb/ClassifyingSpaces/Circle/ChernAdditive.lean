module

public import TopComb.ClassifyingSpaces.Circle.TorusRing

/-!
# Additivity of the Euler class of characters

A continuous homomorphism `φ : G → S¹` gives the class `c(φ) = (Bφ)^* c ∈ H²(BG; K)`, an Euler class
of the complex line bundle over `BG` of the representation `φ`. We show that

`c(φ ψ) = c(φ) + c(ψ)`,

by restricting the universal case of the multiplication `Tⁿ → S¹` to the factors of the torus. In
particular the `m`-th power of the universal line bundle over `BS¹` has the Euler class `m c`
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.2, p. 185).

* `TopComb.characterChern`: the class `(Bφ)^* c`;
* `TopComb.span_torusChern`: the classes `t₁, …, tₙ` generate `H²(BTⁿ; K)`;
* `TopComb.characterChern_mul`, `TopComb.characterChern_pow`: additivity;
* `TopComb.isLineEulerClass_smul_circleChern`: `m c` is an Euler class of the `m`-th power line.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module DirectSum

namespace TopComb

section Functoriality

variable {G H L : Type*} [Group G] [Group H] [Group L] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace L]

/-- The map of classifying spaces of a composition. -/
theorem classifyingMap_comp (ψ : H →ₜ* L) (φ : G →ₜ* H) :
    classifyingMap (ψ.comp φ) = (classifyingMap ψ).comp (classifyingMap φ) :=
  ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- The map of classifying spaces of the identity. -/
theorem classifyingMap_id : classifyingMap (ContinuousMonoidHom.id G) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

end Functoriality

/-- The classifying space of the trivial group is contractible. -/
instance contractible_base_punit : ContractibleSpace (MilnorJoin.Base PUnit.{1}) := by
  have := Lashof.contractible PUnit.{1}
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel PUnit.{1} (MilnorJoin PUnit.{1}))) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hi : Function.Injective (Quotient.mk (orbitRel PUnit.{1} (MilnorJoin PUnit.{1}))) := by
    intro x y h
    obtain ⟨g, rfl⟩ := Quotient.exact h
    exact one_smul _ y
  exact ((Equiv.ofBijective _ ⟨hi, hq.surjective⟩).toHomeomorphOfContinuousOpen hq.continuous
    hq.isOpenMap).symm.contractibleSpace

variable (K : Type) [CommRing K] {G : Type} [Group G] [TopologicalSpace G]

/-- **The class of a character**: `c(φ) = (Bφ)^* c ∈ H²(BG; K)` for a continuous homomorphism
`φ : G → S¹`. -/
def characterChern (φ : G →ₜ* Circle) : CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) 2 :=
  cohomologyMap (TopCat.ofHom (classifyingMap φ)) 2 (circleChern K)

/-- The class of a character is natural in the group. -/
theorem characterChern_comp {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* Circle)
    (φ : G →ₜ* H) : characterChern K (ψ.comp φ) =
      cohomologyMap (TopCat.ofHom (classifyingMap φ)) 2 (characterChern K ψ) := by
  rw [characterChern, classifyingMap_comp, characterChern, ← cohomologyMap_comp]
  rfl

/-- The class of the identity of the circle is the generator. -/
@[simp] theorem characterChern_id :
    characterChern K (ContinuousMonoidHom.id Circle) = circleChern K := by
  rw [characterChern, classifyingMap_id]
  exact cohomologyMap_id 2 _

/-- The class of the trivial character is zero. -/
@[simp] theorem characterChern_one : characterChern K (1 : G →ₜ* Circle) = 0 := by
  have h : (1 : G →ₜ* Circle) = (1 : PUnit.{1} →ₜ* Circle).comp (1 : G →ₜ* PUnit.{1}) := rfl
  have := subsingleton_cohomologyGroup_of_contractible K (TopCat.of (MilnorJoin.Base PUnit.{1}))
    two_ne_zero
  rw [h, characterChern_comp, Subsingleton.elim (characterChern K (1 : PUnit.{1} →ₜ* Circle)) 0,
    map_zero]

/-- The classes `t₁, …, tₙ` generate the group `H²(BTⁿ; K)`. -/
theorem span_torusChern (n : ℕ) :
    Submodule.span K (Set.range fun i : Fin n ↦ torusChern K i) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨⟨f, hf⟩, hx⟩ := (bijective_torusHomogeneous K n 1).2 x
  have hx' : torusRingEquiv K n f 2 = x := hx
  rw [← hx', f.as_sum, map_sum, DirectSum.sum_apply]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hd : s.degree = 1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.1 hs)
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff s).1 hd
  have h : torusRingEquiv K n (MvPolynomial.monomial (Finsupp.single i 1) (f.coeff
      (Finsupp.single i 1))) = cohomologyOf 2 (f.coeff (Finsupp.single i 1) • torusChern K i) := by
    rw [← mul_one (f.coeff _), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul, map_smul,
      smul_eq_mul, mul_one]
    exact congrArg _ (torusRingEquiv_X K i)
  rw [h]
  refine (congrArg (· ∈ Submodule.span K (Set.range fun i : Fin n ↦ torusChern K i))
    (DirectSum.of_eq_same 2 _)).mpr ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The inclusion of the `i`-th factor into the torus. -/
def torusIncl {n : ℕ} (i : Fin n) : Circle →ₜ* (Fin n → Circle) where
  toMonoidHom := MonoidHom.mulSingle (fun _ : Fin n ↦ Circle) i
  continuous_toFun := continuous_mulSingle (A := fun _ : Fin n ↦ Circle) i

/-- The multiplication `Tⁿ → S¹`, `(z₁, …, zₙ) ↦ z₁ ⋯ zₙ`. -/
def torusMul (n : ℕ) : (Fin n → Circle) →ₜ* Circle where
  toFun z := ∏ i, z i
  map_one' := Finset.prod_const_one
  map_mul' _ _ := Finset.prod_mul_distrib
  continuous_toFun := continuous_finsetProd _ fun i _ ↦ continuous_apply i

/-- Multiplication by scalars is faithful on the generator `c`. -/
theorem smul_circleChern_injective : Function.Injective fun a : K ↦ a • circleChern K := by
  intro a b h
  refine (bijective_smul_circleChernPow K 1).1 ?_
  have h₁ : circleChernPow K 1 = circleChern K := cohomologyCup_one_left _ _
  rw [h₁]
  exact h

/-- **The class of the multiplication of the torus** is `t₁ + ⋯ + tₙ`. -/
theorem characterChern_torusMul (n : ℕ) :
    characterChern K (torusMul n) = ∑ i, torusChern K i := by
  have hmem : characterChern K (torusMul n) ∈
      Submodule.span K (Set.range fun i : Fin n ↦ torusChern K i) := by
    rw [span_torusChern]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  have key (i : Fin n) : a i = 1 := by
    apply smul_circleChern_injective K
    have h₁ : (torusMul n).comp (torusIncl i) = ContinuousMonoidHom.id Circle := by
      refine DFunLike.ext _ _ fun z ↦ ?_
      exact (Finset.prod_pi_mulSingle' i z Finset.univ).trans (ite_eq_left (Finset.mem_univ i))
    have h₂ := congrArg (cohomologyMap (TopCat.ofHom (classifyingMap (torusIncl i))) 2) ha
    rw [← characterChern_comp, h₁, characterChern_id, map_sum] at h₂
    rw [Finset.sum_eq_single i] at h₂
    · refine Eq.trans ?_ (h₂.trans (one_smul K _).symm)
      rw [map_smul]
      refine congrArg (a i • ·) ?_
      refine Eq.trans ?_ (characterChern_comp K (torusProj i) (torusIncl i))
      have h₃ : (torusProj i).comp (torusIncl i) = ContinuousMonoidHom.id Circle := by
        exact DFunLike.ext _ _ fun z ↦ Pi.mulSingle_eq_same (M := fun _ : Fin n ↦ Circle) i z
      rw [h₃, characterChern_id]
    · intro j _ hj
      rw [map_smul]
      refine Eq.trans (congrArg (a j • ·) ?_) (smul_zero _)
      refine (characterChern_comp K (torusProj j) (torusIncl i)).symm.trans ?_
      have h₃ : (torusProj j).comp (torusIncl i) = 1 := by
        exact DFunLike.ext _ _ fun z ↦
          Pi.mulSingle_eq_of_ne (M := fun _ : Fin n ↦ Circle) hj z
      rw [h₃, characterChern_one]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  rw [← ha]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [key, one_smul]

/-- **Additivity**: `c(φ ψ) = c(φ) + c(ψ)` for characters `φ, ψ : G → S¹`. -/
theorem characterChern_mul (φ ψ : G →ₜ* Circle) :
    characterChern K (φ * ψ) = characterChern K φ + characterChern K ψ := by
  let θ : G →ₜ* (Fin 2 → Circle) :=
    { toMonoidHom := MonoidHom.pi ![φ.toMonoidHom, ψ.toMonoidHom]
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · exact φ.continuous_toFun
        · exact ψ.continuous_toFun }
  have h₀ : (torusMul 2).comp θ = φ * ψ := by
    ext g
    exact congrArg _ (Fin.prod_univ_two _)
  rw [← h₀, characterChern_comp, characterChern_torusMul, Fin.sum_univ_two, map_add]
  exact congrArg₂ (· + ·) (characterChern_comp K (torusProj 0) θ).symm
    (characterChern_comp K (torusProj 1) θ).symm

/-- `c(φᵐ) = m c(φ)`. -/
theorem characterChern_pow (φ : G →ₜ* Circle) (m : ℕ) :
    characterChern K (φ ^ m) = m • characterChern K φ := by
  induction m with
  | zero => rw [pow_zero, characterChern_one, zero_smul]
  | succ m ih => rw [pow_succ, characterChern_mul, ih, succ_nsmul]

/-- **The Euler class of the powers of the universal line bundle** (T. tom Dieck, *Transformation
Groups*, III.2, p. 185): `m c` is an Euler class of the `m`-th power `L_m` of the universal line
bundle over `BS¹`. -/
theorem isLineEulerClass_smul_circleChern (m : ℕ) :
    universalNumeration.IsLineEulerClass m (m • circleChern K) := by
  have h := (isLineEulerClass_circleChern K).pullback_pow universalNumeration
    (MilnorJoin.mapHom ((ContinuousMonoidHom.id Circle) ^ m)) m
    (fun g x ↦ by rw [MilnorJoin.mapHom_smul, ContinuousMonoidHom.pow_apply]; rfl)
    (classifyingMap ((ContinuousMonoidHom.id Circle) ^ m))
    fun _ ↦ rfl
  rw [mul_one] at h
  have h' := characterChern_pow K (ContinuousMonoidHom.id Circle) m
  rw [characterChern_id] at h'
  rw [← h']
  exact h

end TopComb
