module

public import TopComb.Arrangement.OrlikSolomonAlgebra.NbcBasis
public import TopComb.Arrangement.OrlikSolomonAlgebra.StableHomology
public import TopComb.Arrangement.OrlikSolomonAlgebra.TorusMaps

/-!
# The cohomology ring of the complement of a complex hyperplane arrangement

Let `M` be the complement of the hyperplanes `ker (l i)`, `l i ≠ 0`, `i ∈ ι`, in a
finite-dimensional complex vector space, and let `R` be a commutative ring. The nowhere vanishing
function `l i` on `M` has a class `e i ∈ H¹(M; R)`, the pullback of the generator of `H¹(ℂ^×; R)`.
This module proves that these classes satisfy the relations of the Orlik–Solomon algebra of the
matroid of the forms and that the resulting homomorphism from the Orlik–Solomon algebra to the
cohomology ring of `M` is an isomorphism.

## Main definitions and results

* `degreeOneHom`: the homomorphism from an exterior algebra for classes of degree one with square
  zero.
* `hyperplaneClass l R i`: the class `e i`.
* `exists_detection`: **the classes of degree `k` are detected by the tori of the nbc sets
  with `k` elements.**
* `complementHom_exteriorBoundary`: **the relations of P. Orlik and L. Solomon hold in the
  cohomology ring.**
* `complementRingEquiv`: **the isomorphism of the Orlik–Solomon algebra with the cohomology ring of
  the complement**, for every commutative ring.
* `map_orlikSolomonPiece_complementRingEquiv`, `complementPieceEquiv`: it preserves the degrees.
* `free_cohomologyGroup_complement`, `finrank_cohomologyGroup_complement`: the cohomology is free,
  with ranks given by the characteristic polynomial of the matroid.
* `adjoin_hyperplaneClass`: the classes of the linear forms generate the cohomology ring.

## Method

The usual proof is an induction with the sequence of a triple of arrangements in cohomology. Here
the homomorphism is studied on tori. The restriction of the classes `e i` to the torus of an nbc set
`S` is described by the homomorphism `flagHom` for the flag of flats of `S`, and the matrix of the
values of the products for nbc sets on these tori is unitriangular. By the formula of M. Goresky and
R. MacPherson the module `Hᵏ(M; R)` is free, up to a free summand of finite rank, with one generator
for every nbc set with `k` elements. Hence the restriction to the tori is injective, and the
relations hold because `flagHom` respects them.

## References

* E. Brieskorn, *Sur les groupes de tresses (d'après V. I. Arnol'd)*, Séminaire Bourbaki 1971/72,
  exposé 401, Lecture Notes in Math. 317, Springer, 1973, 21–44.
* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Chapter 5.
-/

@[expose] public section

noncomputable section

open Set Matroid Module ExteriorAlgebra TopComb.PolyhedralProducts

namespace TopComb.OrlikSolomon

/-! ### Classes of degree one -/

section DegreeOne

variable {R : Type} [CommRing R] {ι : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A linear combination of classes of degree one with square zero has square zero. -/
theorem linearCombination_mul_self {c : ι → CohomologyRing R (TopCat.of X)}
    (h₁ : ∀ i, ∃ s, c i = cohomologyOf 1 s) (h₂ : ∀ i, c i * c i = 0) (f : ι →₀ R) :
    (∃ s, Finsupp.linearCombination R c f = cohomologyOf 1 s) ∧
      Finsupp.linearCombination R c f * Finsupp.linearCombination R c f = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨⟨0, by rw [map_zero, map_zero]⟩, by rw [map_zero, mul_zero]⟩
  | add f g hf hg =>
    obtain ⟨⟨s, hs⟩, hf⟩ := hf
    obtain ⟨⟨t, ht⟩, hg⟩ := hg
    refine ⟨⟨s + t, by rw [map_add, map_add, hs, ht]⟩, ?_⟩
    have h := of_mul_of_comm s t
    rw [mul_one, pow_one, neg_one_zsmul] at h
    rw [map_add, add_mul, mul_add, mul_add, hf, hg, hs, ht, h]
    abel
  | single i r =>
    obtain ⟨s, hs⟩ := h₁ i
    rw [Finsupp.linearCombination_single]
    exact ⟨⟨r • s, by rw [hs, map_smul]⟩, by rw [smul_mul_smul_comm, h₂, smul_zero]⟩

/-- **The homomorphism from an exterior algebra** to a cohomology ring for a family of classes of
degree one with square zero. -/
def degreeOneHom (c : ι → CohomologyRing R (TopCat.of X)) (h₁ : ∀ i, ∃ s, c i = cohomologyOf 1 s)
    (h₂ : ∀ i, c i * c i = 0) : ExteriorAlgebra R (ι →₀ R) →ₐ[R] CohomologyRing R (TopCat.of X) :=
  ExteriorAlgebra.lift R ⟨Finsupp.linearCombination R c, fun f =>
    (linearCombination_mul_self h₁ h₂ f).2⟩

variable {c : ι → CohomologyRing R (TopCat.of X)} (h₁ : ∀ i, ∃ s, c i = cohomologyOf 1 s)
    (h₂ : ∀ i, c i * c i = 0)

@[simp] theorem degreeOneHom_ι (i : ι) :
    degreeOneHom c h₁ h₂ (ExteriorAlgebra.ι R (Finsupp.single i 1)) = c i := by
  rw [degreeOneHom, ExteriorAlgebra.lift_ι_apply, Finsupp.linearCombination_single, one_smul]

theorem degreeOneHom_wedgeList (L : List ι) :
    degreeOneHom c h₁ h₂ (wedgeList R L) = (L.map c).prod := by
  rw [map_wedgeList]
  exact congrArg _ (List.map_congr_left fun i _ => degreeOneHom_ι h₁ h₂ i)

/-- The homomorphism preserves the degrees. -/
theorem exists_degreeOneHom_wedgeList_eq (L : List ι) {k : ℕ} (hk : L.length = k) :
    ∃ s, degreeOneHom c h₁ h₂ (wedgeList R L) = cohomologyOf k s := by
  rw [degreeOneHom_wedgeList]
  refine exists_prod_eq_cohomologyOf _ (fun a ha => ?_) k (by rw [List.length_map, hk])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact h₁ i

end DegreeOne

/-! ### The classes of the linear forms -/

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (l : ι → V →ₗ[ℂ] ℂ) (R : Type) [CommRing R]

/-- **The class of the linear form `l i`** in `H¹(M; R)`, the pullback of the generator of
`H¹(ℂ^×; R)`. -/
def hyperplaneClass (i : ι) : CohomologyRing R (TopCat.of
    (arrangementComplement fun i => LinearMap.ker (l i))) := logClass R (complementForm l i)

theorem exists_hyperplaneClass_eq (i : ι) : ∃ s, hyperplaneClass l R i = cohomologyOf 1 s :=
  exists_logClass_eq (complementForm l i)

theorem hyperplaneClass_mul_self (i : ι) : hyperplaneClass l R i * hyperplaneClass l R i = 0 :=
  logClass_mul_self (complementForm l i)

/-- The homomorphism from the exterior algebra to the cohomology ring of the complement that sends
the generators to the classes of the linear forms. -/
def complementHom : ExteriorAlgebra R (ι →₀ R) →ₐ[R] CohomologyRing R (TopCat.of
    (arrangementComplement fun i => LinearMap.ker (l i))) :=
  degreeOneHom (hyperplaneClass l R) (exists_hyperplaneClass_eq l R) (hyperplaneClass_mul_self l R)

@[simp] theorem complementHom_ι (i : ι) :
    complementHom l R (ExteriorAlgebra.ι R (Finsupp.single i 1)) = hyperplaneClass l R i :=
  degreeOneHom_ι ..

theorem exists_complementHom_wedgeList_eq (L : List ι) {k : ℕ} (hk : L.length = k) :
    ∃ s, complementHom l R (wedgeList R L) = cohomologyOf k s :=
  exists_degreeOneHom_wedgeList_eq _ _ L hk

variable [Finite ι] [LinearOrder ι] {l}

/-- **The restriction to the torus of an independent set.** For an independent set `S` with `k`
elements there is a linear form on the cohomology ring of the complement whose values on the
products of the classes of the linear forms are described by the homomorphism `flagHom` for the
flag of flats of `S`. -/
theorem exists_torusForm (hl : ∀ i, l i ≠ 0) {S : Finset ι} {k : ℕ} (hk : S.card = k)
    (hS : (linearMatroid (k := ℂ) l).Indep S) :
    ∃ (ψ : CohomologyRing R (TopCat.of (arrangementComplement fun i =>
        LinearMap.ker (l i))) →ₗ[R] R)
      (χ : ExteriorAlgebra R (ι →₀ R) →ₗ[R] R),
      (∀ a, ψ (complementHom l R a) = χ (flagHom (linearMatroid (k := ℂ) l) R S a)) ∧
        χ (wedgeList R S.sort) = 1 ∧
          ∀ L : List ι, L.length = k → (∃ b ∈ S, b ∉ L) → χ (wedgeList R L) = 0 := by
  classical
  have := loopless_linearMatroid (k := ℂ) hl
  obtain ⟨φ, hφ, hφ'⟩ := exists_torusMap l hl R hk hS
  obtain ⟨Φ, hΦ⟩ := exists_torus_functional R k
  let c : ι → CohomologyRing R (TopCat.of (Fin k → Circle)) := fun i =>
    if h : i ∈ S then torusClass R ((S.orderIsoOfFin hk).symm ⟨i, h⟩) else 0
  have hc₁ : ∀ i, ∃ s, c i = cohomologyOf 1 s := fun i => by
    by_cases h : i ∈ S
    · simp only [c, dite_eq_left h]
      exact exists_torusClass_eq _
    · simp only [c, dite_eq_right h]
      exact ⟨0, (map_zero _).symm⟩
  have hc₂ : ∀ i, c i * c i = 0 := fun i => by
    by_cases h : i ∈ S
    · simp only [c, dite_eq_left h]
      exact torusClass_mul_self _
    · simp only [c, dite_eq_right h, mul_zero]
  have hcomp : (ringPull R φ).comp (complementHom l R) =
      (degreeOneHom c hc₁ hc₂).comp (flagHom (linearMatroid (k := ℂ) l) R S) := by
    refine algHom_ext_single fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, complementHom_ι]
    refine (logClass_comp (complementForm l i) φ).symm.trans ?_
    by_cases hi : i ∈ (linearMatroid (k := ℂ) l).closure S
    · obtain ⟨b, hb⟩ := exists_isLevel S.finite_toSet hi
      have hbS : b ∈ S := hb.1
      rw [flagHom_ι R hb, degreeOneHom_ι]
      simp only [c, dite_eq_left hbS]
      refine hφ i _ ?_
      rwa [OrderIso.apply_symm_apply]
    · rw [flagHom_ι_of_notMem R hi, map_zero, hφ' i hi]
  refine ⟨Φ ∘ₗ (ringPull R φ).toLinearMap, Φ ∘ₗ (degreeOneHom c hc₁ hc₂).toLinearMap,
    fun a => congrArg Φ (AlgHom.congr_fun hcomp a), ?_, fun L hL ⟨b, hb, hbL⟩ => ?_⟩
  · refine (congrArg Φ ?_).trans hΦ
    refine (degreeOneHom_wedgeList hc₁ hc₂ _).trans (congrArg _ ?_)
    refine List.ext_getElem (by simp [hk]) fun j h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_ofFn]
    have h : S.sort[j]'(by simpa using h₁) = S.orderIsoOfFin hk ⟨j, by simpa using h₂⟩ := by
      rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
      rfl
    rw [h]
    simp only [c]
    rw [dite_eq_left (S.orderIsoOfFin hk ⟨j, by simpa using h₂⟩).2]
    exact congrArg _ ((S.orderIsoOfFin hk).symm_apply_apply _)
  · refine (congrArg Φ ?_).trans (map_zero Φ)
    by_cases h : ∀ x ∈ L, x ∈ S
    · have hnd : ¬ L.Nodup := fun hnd => by
        have h1 : L.toFinset ⊆ S.erase b := fun x hx => by
          rw [List.mem_toFinset] at hx
          exact Finset.mem_erase.2 ⟨fun h' => hbL (h' ▸ hx), h x hx⟩
        have h2 := Finset.card_le_card h1
        rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem hb, hL, hk] at h2
        have h3 := Finset.card_pos.2 ⟨b, hb⟩
        omega
      rw [wedgeList_eq_zero R hnd, map_zero]
    · push Not at h
      obtain ⟨x, hx, hxS⟩ := h
      refine (degreeOneHom_wedgeList hc₁ hc₂ L).trans (List.prod_eq_zero ?_)
      exact List.mem_map.2 ⟨x, hx, by simp only [c, dite_eq_right hxS]⟩

/-- The nbc sets with `k` elements of the matroid of the linear forms. -/
abbrev NbcIndex (l : ι → V →ₗ[ℂ] ℂ) (k : ℕ) : Type :=
  {S // S ∈ (nbcSets (linearMatroid (k := ℂ) l)).filter fun S => S.card = k}

/-- **The classes of degree `k` are detected by the tori of the nbc sets with `k` elements**, and
the products of the classes of the linear forms for these nbc sets are a basis of `Hᵏ(M; R)`. -/
theorem exists_detection (hl : ∀ i, l i ≠ 0) (k : ℕ) :
    ∃ (ψ : NbcIndex l k → CohomologyGroup R (TopCat.of
        (arrangementComplement fun i => LinearMap.ker (l i))) k →ₗ[R] R)
      (χ : NbcIndex l k → ExteriorAlgebra R (ι →₀ R) →ₗ[R] R)
      (v : NbcIndex l k → CohomologyGroup R (TopCat.of
        (arrangementComplement fun i => LinearMap.ker (l i))) k),
      Function.Bijective (LinearMap.pi ψ) ∧
      (∀ S a s, complementHom l R a = cohomologyOf k s →
        ψ S s = χ S (flagHom (linearMatroid (k := ℂ) l) R (S.1 : Set ι) a)) ∧
      (∀ S, complementHom l R (wedgeList R S.1.sort) = cohomologyOf k (v S)) ∧
      LinearIndependent R v ∧ ⊤ ≤ Submodule.span R (range v) := by
  have := Fintype.ofFinite ι
  have := loopless_linearMatroid (k := ℂ) hl
  have hS : ∀ S : NbcIndex l k, IsNBC (linearMatroid (k := ℂ) l) (S.1 : Set ι) ∧ S.1.card = k :=
    fun S => ⟨mem_nbcSets.1 (Finset.mem_filter.1 S.2).1, (Finset.mem_filter.1 S.2).2⟩
  choose ψ χ h₁ h₂ h₃ using fun S : NbcIndex l k => exists_torusForm R hl (hS S).2 (hS S).1.indep
  choose v hv using fun S : NbcIndex l k => exists_complementHom_wedgeList_eq (l := l) R S.1.sort
    ((Finset.length_sort _).trans (hS S).2)
  let ψ' := fun S => ψ S ∘ₗ cohomologyOf k
  have key : ∀ S a s, complementHom l R a = cohomologyOf k s →
      ψ' S s = χ S (flagHom (linearMatroid (k := ℂ) l) R (S.1 : Set ι) a) := fun S a s h => by
    rw [← h₁, h]
    rfl
  let w : NbcIndex l k → ℕ := fun S => ∑ x ∈ S.1, groundPosition (linearMatroid (k := ℂ) l) x
  have hdiag : ∀ S, ψ' S (v S) = 1 := fun S => by
    rw [key S _ _ (hv S), flagHom_wedgeList_sort (hS S).1.indep, h₂]
  have hoff : ∀ S T, S ≠ T → ¬ w S < w T → ψ' S (v T) = 0 := fun S T hST hw => by
    rw [key S _ _ (hv T)]
    rcases flagHom_wedgeList_sort_ne (R := R) (hS S).1 (T := T.1) (fun h => hST (Subtype.ext h))
      with h | ⟨L, hL, hb, h⟩ | h
    · rw [h, map_zero]
    · rw [h, h₃ S L (hL.trans (hS T).2) hb]
    · exact (hw h).elim
  obtain ⟨n, ⟨e⟩⟩ := AffineArrangement.nonempty_cohomologyGroup_prod_equiv hl R k
  have hbij := bijective_pi_of_prod_equiv w hdiag hoff e
  exact ⟨ψ', χ, v, hbij, key, hv, linearIndependent_of_unitriangular w hdiag hoff,
    top_le_span_of_unitriangular w hdiag hoff (LinearEquiv.ofBijective _ hbij).symm.toLinearMap
      (LinearEquiv.ofBijective _ hbij).symm.surjective⟩

omit [LinearOrder ι] in
/-- **The relations of P. Orlik and L. Solomon hold in the cohomology ring of the complement.** -/
theorem complementHom_exteriorBoundary (hl : ∀ i, l i ≠ 0) {L : List ι}
    (hC : (linearMatroid (k := ℂ) l).IsCircuit {x | x ∈ L}) :
    complementHom l R (exteriorBoundary R ι (wedgeList R L)) = 0 := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  have := loopless_linearMatroid (k := ℂ) hl
  obtain ⟨s, hs⟩ : ∃ s, complementHom l R (exteriorBoundary R ι (wedgeList R L)) =
      cohomologyOf (L.length - 1) s := by
    have h : ∀ i, ∃ s, i < L.length → complementHom l R (wedgeList R (L.eraseIdx i)) =
        cohomologyOf (L.length - 1) s := fun i => by
      by_cases hi : i < L.length
      · obtain ⟨s, hs⟩ := exists_complementHom_wedgeList_eq (l := l) R (L.eraseIdx i)
          (List.length_eraseIdx_of_lt hi)
        exact ⟨s, fun _ => hs⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose s hs using h
    refine ⟨∑ i ∈ Finset.range L.length, (-1 : ℤ) ^ i • s i, ?_⟩
    rw [exteriorBoundary_wedgeList, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, map_zsmul, hs i (Finset.mem_range.1 hi)]
  obtain ⟨ψ, χ, v, hbij, key, -⟩ := exists_detection R hl (L.length - 1)
  have h0 : s = 0 := hbij.1 (funext fun S => by
    rw [map_zero, LinearMap.pi_apply, key S _ s hs,
      flagHom_exteriorBoundary R S.1.finite_toSet hC, map_zero]
    rfl)
  rw [hs, h0, map_zero]

omit [LinearOrder ι]

/-- **The homomorphism from the Orlik–Solomon algebra to the cohomology ring of the complement**,
which sends the generator of the hyperplane `i` to the class of the linear form `l i`. -/
def toComplementRing (hl : ∀ i, l i ≠ 0) : ElementAlgebra (linearMatroid (k := ℂ) l) R →ₐ[R]
    CohomologyRing R (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) :=
  lift (complementHom l R) (fun _ _ hC => complementHom_exteriorBoundary R hl hC)
    fun x hx => (hx (mem_univ x)).elim

@[simp] theorem toComplementRing_gen (hl : ∀ i, l i ≠ 0) (i : ι) :
    toComplementRing R hl (gen _ R i) = hyperplaneClass l R i := complementHom_ι l R i

/-- The homomorphism maps the part of degree `k` onto `Hᵏ(M; R)`. -/
theorem map_elementPiece_toComplementRing (hl : ∀ i, l i ≠ 0) (k : ℕ) :
    (elementPiece (linearMatroid (k := ℂ) l) R k).map (toComplementRing R hl).toLinearMap =
      LinearMap.range (cohomologyOf (K := R) (X := TopCat.of
        (arrangementComplement fun i => LinearMap.ker (l i))) k) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  refine le_antisymm ?_ ?_
  · rw [elementPiece_eq_span_mono, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_complementHom_wedgeList_eq (l := l) R L hL
    exact ⟨s, hs.symm⟩
  · obtain ⟨-, -, v, -, -, hv, -, hspan⟩ := exists_detection R hl k
    rw [← Submodule.map_top, Submodule.map_le_iff_le_comap]
    refine hspan.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨S, rfl⟩
    refine ⟨mono _ R (S.1.sort (· ≤ ·)), ?_, hv S⟩
    have h := mono_mem (M := linearMatroid (k := ℂ) l) (R := R) (S.1.sort (· ≤ ·))
    rwa [Finset.length_sort, (Finset.mem_filter.1 S.2).2] at h

/-- **The Orlik–Solomon algebra is the cohomology ring of the complement.** -/
theorem bijective_toComplementRing (hl : ∀ i, l i ≠ 0) :
    Function.Bijective (toComplementRing R hl) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO (WellOrderingRel (α := ι))
  have := Fintype.ofFinite ι
  have := loopless_linearMatroid (k := ℂ) hl
  let M := linearMatroid (k := ℂ) l
  constructor
  · -- the images of the nbc monomials are linearly independent
    have hli : LinearIndependent R fun S : nbcSets M => toComplementRing R hl (nbcBasis M R S) := by
      have hS : ∀ S : nbcSets M, IsNBC M (S.1 : Set ι) := fun S => mem_nbcSets.1 S.2
      choose ψ χ h₁ h₂ h₃ using fun S : nbcSets M =>
        exists_torusForm R hl (S := S.1) rfl (hS S).indep
      have hval : ∀ T : nbcSets M, toComplementRing R hl (nbcBasis M R T) =
          complementHom l R (wedgeList R (T.1.sort (· ≤ ·))) := fun T => by
        rw [nbcBasis_apply]
        rfl
      let φ := fun S => ψ S ∘ₗ cohomologyOf S.1.card ∘ₗ DirectSum.component R ℕ _ S.1.card
      have key : ∀ S T : nbcSets M, T.1.card = S.1.card →
          φ S (toComplementRing R hl (nbcBasis M R T)) =
            χ S (flagHom M R (S.1 : Set ι) (wedgeList R (T.1.sort (· ≤ ·)))) := fun S T h => by
        obtain ⟨s, hs⟩ := exists_complementHom_wedgeList_eq (l := l) R (T.1.sort (· ≤ ·))
          ((Finset.length_sort _).trans h)
        rw [← h₁, hval, hs]
        simp only [φ, LinearMap.comp_apply]
        rw [DirectSum.component.lof_self]
      refine linearIndependent_of_unitriangular (φ := φ)
        (fun S => ∑ x ∈ S.1, groundPosition M x) (fun S => ?_) fun S T hST hw => ?_
      · rw [key S S rfl, flagHom_wedgeList_sort (hS S).indep, h₂]
      · by_cases h : T.1.card = S.1.card
        · rw [key S T h]
          rcases flagHom_wedgeList_sort_ne (R := R) (hS S) (T := T.1) (fun h => hST (Subtype.ext h))
            with h' | ⟨L, hL, hb, h'⟩ | h'
          · rw [h', map_zero]
          · rw [h', h₃ S L (hL.trans h) hb]
          · exact (hw h').elim
        · obtain ⟨s, hs⟩ := exists_complementHom_wedgeList_eq (l := l) R (T.1.sort (· ≤ ·))
            (Finset.length_sort _)
          rw [hval, hs]
          simp only [φ, LinearMap.comp_apply]
          rw [DirectSum.component.of, dite_eq_right h, map_zero, map_zero]
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    refine (nbcBasis M R).repr.map_eq_zero_iff.1 (hli ?_)
    rw [map_zero]
    refine Eq.trans ?_ ha
    conv_rhs => rw [← (nbcBasis M R).linearCombination_repr a]
    exact ((toComplementRing R hl).toLinearMap.map_finsupp_linearCombination _).symm
  · intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | of k s =>
      have h : cohomologyOf k s ∈ (elementPiece M R k).map (toComplementRing R hl).toLinearMap := by
        rw [map_elementPiece_toComplementRing]
        exact ⟨s, rfl⟩
      obtain ⟨a, -, ha⟩ := h
      exact ⟨a, ha⟩

/-! ### The main theorem -/

/-- **The cohomology ring of the complement of a complex hyperplane arrangement** (E. Brieskorn;
P. Orlik and L. Solomon): for nonzero linear forms `l i` on a finite-dimensional complex vector
space and every commutative ring `R` the Orlik–Solomon algebra of the matroid of the forms is
isomorphic to the cohomology ring of the complement of the hyperplanes `ker (l i)`. The generator
of the hyperplane `ker (l i)` corresponds to the pullback of the generator of `H¹(ℂ^×; R)` along
`l i`. -/
def complementRingEquiv (hl : ∀ i, l i ≠ 0) :
    OrlikSolomonAlgebra (linearMatroid (k := ℂ) l) R ≃ₐ[R]
      CohomologyRing R (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) :=
  have := loopless_linearMatroid (k := ℂ) hl
  elementAlgebraEquiv.symm.trans
    (AlgEquiv.ofBijective (toComplementRing R hl) (bijective_toComplementRing R hl))

theorem complementRingEquiv_elementAlgebraEquiv (hl : ∀ i, l i ≠ 0)
    [(linearMatroid (k := ℂ) l).Loopless] (a : ElementAlgebra (linearMatroid (k := ℂ) l) R) :
    complementRingEquiv R hl (elementAlgebraEquiv a) = toComplementRing R hl a :=
  congrArg (toComplementRing R hl) (AlgEquiv.symm_apply_apply _ a)

/-- The generator of a hyperplane is mapped to the class of its linear form. -/
theorem complementRingEquiv_generator (hl : ∀ i, l i ≠ 0) (i : ι)
    (hi : (linearMatroid (k := ℂ) l).IsNonloop i) :
    complementRingEquiv R hl (Ideal.Quotient.mk _ (ExteriorAlgebra.ι R (Finsupp.single
      (RankOneFlat.ofNonloop ⟨i, hi⟩) 1))) = hyperplaneClass l R i := by
  have := loopless_linearMatroid (k := ℂ) hl
  rw [← toComplementRing_gen R hl i, ← complementRingEquiv_elementAlgebraEquiv,
    elementAlgebraEquiv_gen hi]

/-- **The isomorphism preserves the degrees.** -/
theorem map_orlikSolomonPiece_complementRingEquiv (hl : ∀ i, l i ≠ 0) (k : ℕ) :
    (orlikSolomonPiece (linearMatroid (k := ℂ) l) R k).map
      (complementRingEquiv R hl).toLinearMap = LinearMap.range (cohomologyOf (K := R)
        (X := TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) k) := by
  have := loopless_linearMatroid (k := ℂ) hl
  rw [← map_elementPiece_toComplementRing R hl, ← map_elementPiece, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun a => complementRingEquiv_elementAlgebraEquiv R hl a

/-- **The part of degree `k` of the Orlik–Solomon algebra is `Hᵏ(M; R)`.** -/
def complementPieceEquiv (hl : ∀ i, l i ≠ 0) (k : ℕ) :
    orlikSolomonPiece (linearMatroid (k := ℂ) l) R k ≃ₗ[R] CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) k :=
  ((complementRingEquiv R hl).toLinearEquiv.submoduleMap _).trans
    ((LinearEquiv.ofEq _ _ (map_orlikSolomonPiece_complementRingEquiv R hl k)).trans
      (LinearEquiv.ofInjective _ (DirectSum.of_injective k)).symm)

/-- **The cohomology of the complement of a complex hyperplane arrangement is free** over every
commutative ring. -/
theorem free_cohomologyGroup_complement (hl : ∀ i, l i ≠ 0) (k : ℕ) :
    Module.Free R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) k) :=
  have := loopless_linearMatroid (k := ℂ) hl
  have := free_orlikSolomonPiece (linearMatroid (k := ℂ) l) R k
  Module.Free.of_equiv (complementPieceEquiv R hl k)

/-- **The cohomology of the complement in terms of the matroid**: the rank of `Hⁱ(M; R)` is
`(-1) ^ i` times the coefficient of `X ^ j` in the characteristic polynomial of the matroid, if the
rank of the matroid is `i + j`. -/
theorem finrank_cohomologyGroup_complement [Nontrivial R] (hl : ∀ i, l i ≠ 0) {i j : ℕ}
    (hij : i + j = (linearMatroid (k := ℂ) l).eRank.toNat) :
    (finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) i) : ℤ) =
        (-1) ^ i * (matroidCharPoly (linearMatroid (k := ℂ) l)).coeff j := by
  have := loopless_linearMatroid (k := ℂ) hl
  rw [← (complementPieceEquiv R hl i).finrank_eq, finrank_orlikSolomonPiece R hij]

/-- **The cohomology ring of the complement is generated by the classes of the linear forms.** -/
theorem adjoin_hyperplaneClass (hl : ∀ i, l i ≠ 0) :
    Algebra.adjoin R (range (hyperplaneClass l R)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, rfl⟩ := (bijective_toComplementRing R hl).2 z
  have ha : a ∈ Submodule.span R (range (mono (linearMatroid (k := ℂ) l) R)) := by
    rw [span_range_mono]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨L, rfl⟩ := ha
    change complementHom l R (wedgeList R L) ∈ _
    rw [complementHom, degreeOneHom_wedgeList]
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | smul r a _ ha => rw [map_smul]; exact Subalgebra.smul_mem _ (ha trivial) r

end TopComb.OrlikSolomon
