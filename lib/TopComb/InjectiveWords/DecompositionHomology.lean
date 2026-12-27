module

public import Mathlib.Algebra.Polynomial.Coeff
public import TopComb.InjectiveWords.Decomposition
public import TopComb.InjectiveWords.ReducedCoefficients
import TopComb.CohenMacaulay.Homology
import TopComb.PosetProducts.ProductHomology

/-!
# The homology of the complex of injective words of a simplicial complex

Let `K` be a finite simplicial complex, and let `Γ(K)` be the complex of the injective words whose
letters form a face of `K`. Let `D(n)` be the number of derangements of `n` elements. In the sums
`σ` runs through the faces of `K`, including the empty face.

* `TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv`: for all
  integers `r` and all modules `M` over a principal ideal domain, `H̃_r(Γ(K); M)` is the direct sum
  of `D(|σ|)` copies of `H̃_{r - |σ|}(lk(K, σ); M)`.
* `TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_addEquiv`: the same for
  coefficients in an abelian group.
* `TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex`: the reduced Poincaré
  polynomial of `Γ(K)` over a field is `∑_σ D(|σ|) t^{|σ|} p(lk(K, σ), t)`.

The complex `K` does not have to be connected here. The homology with coefficients in the ground
ring comes from the poset fiber theorem in homology; the universal coefficient theorem gives the
statement for modules.

## References

* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Corollaries 4.2 and 4.3.
* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex CategoryTheory
open TauCeti.SetLike (Face)
open TopComb.Nerve TopComb.PosetProducts TopComb.SetChain
open scoped ContinuousMap

namespace TopComb.InjectiveWords

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Coefficients in the ground ring -/

section GroundRing

variable {V R : Type} [CommRing R]

theorem injectiveWordComplex_eq_bot_iff {K : PreAbstractSimplicialComplex V} :
    injectiveWordComplex K = ⊥ ↔ K = ⊥ := by
  classical
  constructor
  · refine fun h => by_contra fun hK => ?_
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
    obtain ⟨w, -⟩ := lettersHom_surjective K ⟨s, hs⟩
    have hw : ({w.1} : Finset (InjWord V)) ∈ injectiveWordComplex K :=
      singleton_mem_fullSub_orderComplex.2 w.2
    rw [h] at hw
    exact hw
  · rintro rfl
    by_contra h
    obtain ⟨s, hs⟩ := exists_mem_of_ne_bot h
    obtain ⟨⟨w, hw⟩, -, hs⟩ := mem_fullSub_orderComplex.1 hs
    exact hs w hw

/-- The fiber theorem for the map from the words to their sets of letters, in homology. -/
theorem nonempty_homology_injectiveWordComplex_equiv_prod {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (j : ℕ) :
    Nonempty ((augmentedChains R (injectiveWordComplex K)).homology j ≃ₗ[R]
      (augmentedChains R K).homology j × ∀ σ : Face K,
        (augmentedChains R (fiberJoin (lettersHom K) σ)).homology j) := by
  classical
  have : Finite (Face K) := hK
  have : Finite (complexWords K) := finite_complexWords hK
  rcases j with - | d
  · obtain ⟨e⟩ := nonempty_homology_augmentedChains_zero_equiv (R := R)
      (injectiveWordComplex_eq_bot_iff (K := K))
    have (σ : Face K) : Subsingleton
        ((augmentedChains R (fiberJoin (lettersHom K) σ)).homology 0) := by
      refine subsingleton_homology_augmentedChains_zero fun h => ?_
      obtain ⟨w, hw⟩ := lettersHom_surjective K σ
      have hm : ({Sum.inl w} : Finset (complexWords K ⊕ Face K)) ∈ fiberJoin (lettersHom K) σ := by
        refine PreAbstractSimplicialComplex.mem_join_iff.2
          ⟨Finset.singleton_nonempty _, Or.inr ?_, Or.inl (by ext; simp)⟩
        rw [show ({Sum.inl w} : Finset (complexWords K ⊕ Face K)).toLeft = {w} by ext; simp]
        exact singleton_mem_fullSub_orderComplex.2 hw.le
      rw [h] at hm
      exact hm
    let : Unique (∀ σ : Face K, (augmentedChains R (fiberJoin (lettersHom K) σ)).homology 0) :=
      ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨e.trans (LinearEquiv.prodUnique (M₂ := ∀ σ : Face K,
      (augmentedChains R (fiberJoin (lettersHom K) σ)).homology 0)).symm⟩
  · obtain ⟨e₁⟩ := nonempty_simplicialRedHom_orderComplex_equiv (R := R) (lettersHom K)
      (fun σ => σ.1.card - 1) card_le_of_mem_fiber_lt
      (fun σ => isAcyclicBelow_of_isConnBelow (isConnBelow_fiber σ)) d
    obtain ⟨e₂⟩ := nonempty_simplicialRedHom_coe_equiv (R := R) (complexWords K) d
    obtain ⟨e₃⟩ := nonempty_homology_augmentedChains_equiv_of_homotopyEquiv (R := R)
      ((realizationHomeomorph (orderComplex (Face K))).symm.trans
        (orderComplexFaceHomeomorph K)).toHomotopyEquiv (d + 1)
    exact ⟨(((simplicialRedHomEquiv _ d).symm.trans e₂.symm).trans e₁).trans
      (((simplicialRedHomEquiv _ d).trans e₃).prodCongr
        (LinearEquiv.piCongrRight fun σ => simplicialRedHomEquiv _ d))⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [DecidableEq V]

theorem nonempty_homology_fiberJoin_equiv {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (σ : Face K) (j : ℕ) :
    Nonempty ((augmentedChains R (fiberJoin (lettersHom K) σ)).homology j ≃ₗ[R]
      (Fin (numDerangements σ.1.card) →
        iterDegreeShift (fun i => (augmentedChains R (link K σ.1)).homology i) σ.1.card j)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_fiberJoin_points_join hK σ
  obtain ⟨e₁⟩ := nonempty_homology_augmentedChains_equiv_of_homotopyEquiv (R := R) e j
  obtain ⟨e₂⟩ := nonempty_homology_augmentedChains_points_join_equiv (R := R)
    (numDerangements σ.1.card) (iterSuspension (link K σ.1) (σ.1.card - 1)) j
  have e₃ : Nonempty (degreeShift (fun i =>
      (augmentedChains R (iterSuspension (link K σ.1) (σ.1.card - 1))).homology i) j ≃ₗ[R]
        iterDegreeShift (fun i => (augmentedChains R (link K σ.1)).homology i) σ.1.card j) := by
    obtain ⟨m, hm⟩ : ∃ m, σ.1.card = m + 1 :=
      ⟨_, (Nat.sub_add_cancel (K.isRelLowerSet_faces σ.2).1.card_pos).symm⟩
    rw [hm, Nat.add_sub_cancel]
    exact nonempty_iterDegreeShift_equiv
      (nonempty_homology_augmentedChains_iterSuspension_equiv (link K σ.1) m) 1 j
  obtain ⟨e₃⟩ := e₃
  exact ⟨(e₁.trans e₂).trans (LinearEquiv.piCongrRight fun _ => e₃)⟩

/-- The faces of `K` and the empty face. -/
def optionFaceEquiv (K : PreAbstractSimplicialComplex V) : Option (Face K) ≃ augFaces K where
  toFun := fun o => o.elim ⟨∅, empty_mem_augFaces⟩ fun σ => ⟨σ.1, mem_augFaces.2 (Or.inr σ.2)⟩
  invFun σ := by
    classical
    exact if h : σ.1 ∈ K then some ⟨σ.1, h⟩ else none
  left_inv o := by
    rcases o with - | σ
    · exact dite_eq_right fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
    · exact dite_eq_left σ.2
  right_inv σ := by
    by_cases h : σ.1 ∈ K
    · simp [h]
    · refine Subtype.ext ?_
      simp only [h, dite_false, Option.elim_none]
      exact ((mem_augFaces.1 σ.2).resolve_right h).symm

/-- The homology of the complex of injective words with coefficients in a principal ideal domain. -/
theorem nonempty_homology_injectiveWordComplex_equiv {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (j : ℕ) :
    Nonempty ((augmentedChains R (injectiveWordComplex K)).homology j ≃ₗ[R]
      ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card),
        iterDegreeShift (fun i => (augmentedChains R (link K p.1.1)).homology i) p.1.1.card j) := by
  obtain ⟨e₁⟩ := nonempty_homology_injectiveWordComplex_equiv_prod (R := R) hK j
  let X (σ : Finset V) : Type := Fin (numDerangements σ.card) →
    iterDegreeShift (fun i => (augmentedChains R (link K σ)).homology i) σ.card j
  let : Unique (Fin (numDerangements (∅ : Finset V).card)) := inferInstanceAs (Unique (Fin 1))
  have e₂ : (augmentedChains R K).homology j ≃ₗ[R] X ∅ := by
    have h : (augmentedChains R K).homology j ≃ₗ[R] (augmentedChains R (link K ∅)).homology j := by
      rw [link_empty]
    exact h.trans (LinearEquiv.funUnique (Fin (numDerangements (∅ : Finset V).card)) R
      ((augmentedChains R (link K ∅)).homology j)).symm
  have e₃ (σ : Face K) := (nonempty_homology_fiberJoin_equiv (R := R) hK σ j).some
  have e₄ : (X ∅ × ∀ σ : Face K, X σ.1) ≃ₗ[R] ∀ o : Option (Face K), X (optionFaceEquiv K o).1 :=
    (LinearEquiv.piOptionEquivProd R (M := fun o => X (optionFaceEquiv K o).1)).symm
  have e₅ : (∀ o : Option (Face K), X (optionFaceEquiv K o).1) ≃ₗ[R] ∀ σ : augFaces K, X σ.1 :=
    LinearEquiv.piCongrLeft R (fun σ : augFaces K => X σ.1) (optionFaceEquiv K)
  exact ⟨(((e₁.trans (e₂.prodCongr (LinearEquiv.piCongrRight e₃))).trans e₄).trans e₅).trans
    (LinearEquiv.piCurry R (fun (σ : augFaces K) (_ : Fin (numDerangements σ.1.card)) =>
      iterDegreeShift (fun i => (augmentedChains R (link K σ.1)).homology i) σ.1.card j)).symm⟩

end GroundRing

/-! ### Coefficients in a module -/

section Coefficients

variable {V : Type} [DecidableEq V]

/-- **The homology of the complex of injective words.** Let `K` be a finite simplicial complex, `M`
a module over a principal ideal domain, and `r` an integer. Then `H̃_r(Γ(K); M)` is the direct sum
of `D(|σ|)` copies of `H̃_{r - |σ|}(lk(K, σ); M)` for all faces `σ` of `K`, including the empty
face, where `D(n)` is the number of derangements of `n` elements. The reduced homology in degree
`-1` of a complex is `M` if the complex has no faces, and zero otherwise.
Corollary 4.2 of arXiv:1908.03394, without the assumption that `K` is connected. -/
theorem nonempty_reducedCoeffHomology_injectiveWordComplex_equiv {R : Type} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (M : ModuleCat.{0} R) (r : ℤ) :
    Nonempty (reducedCoeffHomology (injectiveWordComplex K) M r ≃ₗ[R]
      ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card),
        reducedCoeffHomology (link K p.1.1) M (r - p.1.1.card)) := by
  have : Finite (augFaces K) := (hK.insert ∅).subset fun σ hσ => mem_augFaces.1 hσ
  unfold reducedCoeffHomology
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ : (∃ j : ℕ, r + 1 = j) ∨ ∃ j : ℕ, r + 1 = Int.negSucc j := by
    rcases r + 1 with j | j
    exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩]
  · obtain ⟨e⟩ := nonempty_coeffHomology_pi_equiv M (augmentedChains R (injectiveWordComplex K))
      (fun p : Σ σ : augFaces K, Fin (numDerangements σ.1.card) =>
        augmentedChains R (link K p.1.1)) (fun p => p.1.1.card)
      (nonempty_homology_injectiveWordComplex_equiv hK) j
    rw [hj]
    refine ⟨e.trans (LinearEquiv.piCongrRight fun p => Classical.choice ?_)⟩
    rw [show r - p.1.1.card + 1 = (j : ℤ) - p.1.1.card by rw [← hj]; ring]
    exact nonempty_extendByZero_equiv _ _ _
  · rw [hj]
    have h₁ : Subsingleton (extendByZero (coeffHomology M (augmentedChains R
      (injectiveWordComplex K))) (Int.negSucc j)) := inferInstanceAs (Subsingleton PUnit)
    have h₂ (p : Σ σ : augFaces K, Fin (numDerangements σ.1.card)) :
        Subsingleton (extendByZero (coeffHomology M (augmentedChains R (link K p.1.1)))
          (r - p.1.1.card + 1)) := by
      rw [show r - p.1.1.card + 1 = Int.negSucc (j + p.1.1.card) by
        rw [Int.negSucc_eq] at hj ⊢
        push_cast
        omega]
      exact inferInstanceAs (Subsingleton PUnit)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The homology of the complex of injective words with coefficients in an abelian group** `A`:
`H̃_r(Γ(K); A) ≅ ⨁_σ H̃_{r - |σ|}(lk(K, σ); A)^{D(|σ|)}`, where `σ` runs through the faces of the
finite complex `K`, including the empty face. Corollary 4.2 of arXiv:1908.03394. -/
theorem nonempty_reducedCoeffHomology_injectiveWordComplex_addEquiv
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite) (A : Type) [AddCommGroup A] (r : ℤ) :
    Nonempty (reducedCoeffHomology (injectiveWordComplex K) (ModuleCat.of ℤ A) r ≃+
      ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card),
        reducedCoeffHomology (link K p.1.1) (ModuleCat.of ℤ A) (r - p.1.1.card)) :=
  have key {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (M : ModuleCat.{0} R) :
      Nonempty (reducedCoeffHomology (injectiveWordComplex K) M r ≃+
        ∀ p : Σ σ : augFaces K, Fin (numDerangements σ.1.card),
          reducedCoeffHomology (link K p.1.1) M (r - p.1.1.card)) :=
    (nonempty_reducedCoeffHomology_injectiveWordComplex_equiv hK M r).map
      LinearEquiv.toAddEquiv
  key (ModuleCat.of ℤ A)

end Coefficients

/-! ### The Poincaré polynomial -/

section Poincare

open Polynomial

variable {α : Type} (F : Type) [Field F]

/-- The reduced Betti number `β̃_r(K; F)`: the dimension of the reduced homology `H̃_r(K; F)` with
coefficients in the field `F`, for `r ∈ ℤ`. -/
def reducedBetti (K : PreAbstractSimplicialComplex α) (r : ℤ) : ℕ :=
  Module.finrank F (reducedCoeffHomology K (ModuleCat.of F F) r)

/-- **The reduced Poincaré polynomial** `∑_{i ≥ 0} β̃_{i-1}(K; F) t^i` of a finite simplicial
complex over a field. -/
def reducedPoincarePolynomial (K : PreAbstractSimplicialComplex α) : ℕ[X] :=
  ∑ᶠ i : ℕ, monomial i (reducedBetti F K ((i : ℤ) - 1))

variable {F}

/-- Over a field the coefficients in the ground field do not change the homology. -/
theorem nonempty_coeffHomology_self_equiv (K : PreAbstractSimplicialComplex α) (j : ℕ) :
    Nonempty (coeffHomology (ModuleCat.of F F) (augmentedChains F K) j ≃ₗ[F]
      (augmentedChains F K).homology j) := by
  obtain ⟨e⟩ := nonempty_coeffHomology_equiv (ModuleCat.of F F) (augmentedChains F K) j
  have h : Subsingleton (degreeShift (fun i =>
      torOne (ModuleCat.of F F) ((augmentedChains F K).homology i)) j) := by
    rcases j with - | j
    · exact inferInstanceAs (Subsingleton PUnit)
    · have : Module.Projective F ((augmentedChains F K).homology j) :=
        have : Module.Free F ((augmentedChains F K).homology j) := Module.Free.of_divisionRing _ _
        Module.Projective.of_free
      have := ModuleCat.projective_of_categoryTheory_projective ((augmentedChains F K).homology j)
      exact ModuleCat.subsingleton_of_isZero (isZero_Tor_succ_of_projective _ _ _ 0)
  let : Unique (degreeShift (fun i =>
      torOne (ModuleCat.of F F) ((augmentedChains F K).homology i)) j) :=
    ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨(e.trans LinearEquiv.prodUnique).trans
    (TensorProduct.lid F ((augmentedChains F K).homology j))⟩

/-- The homology of a finite complex is finite-dimensional. -/
theorem finite_homology_augmentedChains {K : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) : Module.Finite F ((augmentedChains F K).homology j) := by
  let := Classical.choice (exists_linearOrder α)
  have hf : (faces (augFaces K) j).Finite :=
    (hK.insert ∅).subset fun s hs => mem_augFaces.1 hs.1
  have : Finite (faces (augFaces K) j) := hf
  have h₁ : Module.Finite F ((augmentedChains F K).X j) :=
    Module.Finite.equiv
      (Finsupp.supportedEquivFinsupp (M := F) (R := F) (faces (augFaces K) j)).symm
  have h₂ : Module.Finite F ((augmentedChains F K).cycles j) :=
    Module.Finite.of_injective ((augmentedChains F K).iCycles j).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective ((augmentedChains F K).homologyπ j).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

theorem finite_reducedCoeffHomology {K : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (r : ℤ) :
    Module.Finite F (reducedCoeffHomology K (ModuleCat.of F F) r) := by
  unfold reducedCoeffHomology
  rcases r + 1 with j | j
  · obtain ⟨e⟩ := nonempty_coeffHomology_self_equiv (F := F) K j
    have := finite_homology_augmentedChains (F := F) hK j
    exact Module.Finite.equiv e.symm
  · exact inferInstanceAs (Module.Finite F PUnit)

theorem reducedBetti_natCast_sub_one (K : PreAbstractSimplicialComplex α) (j : ℕ) :
    reducedBetti F K ((j : ℤ) - 1) = Module.finrank F ((augmentedChains F K).homology j) := by
  obtain ⟨e⟩ := nonempty_coeffHomology_self_equiv (F := F) K j
  rw [reducedBetti, reducedCoeffHomology, sub_add_cancel]
  exact e.finrank_eq

theorem reducedBetti_eq_zero_of_lt (K : PreAbstractSimplicialComplex α) {r : ℤ} (hr : r < -1) :
    reducedBetti F K r = 0 := by
  rw [reducedBetti, reducedCoeffHomology]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r + 1 = Int.negSucc j := ⟨(-r - 2).toNat, by
    rw [Int.negSucc_eq]
    omega⟩
  rw [hj]
  have : Subsingleton (extendByZero (coeffHomology (ModuleCat.of F F) (augmentedChains F K))
    (Int.negSucc j)) := inferInstanceAs (Subsingleton PUnit)
  exact Module.finrank_zero_of_subsingleton

/-- The coefficients of the reduced Poincaré polynomial of a finite complex are the reduced Betti
numbers. -/
theorem coeff_reducedPoincarePolynomial {K : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (i : ℕ) :
    (reducedPoincarePolynomial F K).coeff i = reducedBetti F K ((i : ℤ) - 1) := by
  let := Classical.choice (exists_linearOrder α)
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ K, s.card < N := by
    refine ⟨hK.toFinset.sup Finset.card + 1, fun s hs => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := Finset.card) (hK.mem_toFinset.2 hs)
  have h₀ {j : ℕ} (hj : N < j) : reducedBetti F K ((j : ℤ) - 1) = 0 := by
    rw [reducedBetti_natCast_sub_one]
    have : Subsingleton ((augmentedChains F K).homology j) :=
      SimplicialTopology.subsingleton_reducedHomology_of_card_lt (R := F) (by omega)
        fun s hs => (hN s hs).trans hj
    exact Module.finrank_zero_of_subsingleton
  rw [reducedPoincarePolynomial, finsum_eq_sum_of_support_subset (s := Finset.range (N + i + 1)),
    finsetSum_coeff]
  · rw [Finset.sum_eq_single i (fun j _ hj => coeff_monomial_of_ne _ hj.symm)
      fun h => (h (Finset.mem_range.2 (by omega))).elim, coeff_monomial_same]
  · intro j hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    refine hj ?_
    change monomial j (reducedBetti F K ((j : ℤ) - 1)) = 0
    rw [h₀ (by omega), map_zero]

variable {V : Type} [DecidableEq V]

/-- **The Betti numbers of the complex of injective words**:
`β̃_r(Γ(K)) = ∑_σ D(|σ|) β̃_{r - |σ|}(lk(K, σ))`, where `σ` runs through the faces of `K`, including
the empty face. -/
theorem reducedBetti_injectiveWordComplex {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (r : ℤ) :
    reducedBetti F (injectiveWordComplex K) r = ∑ᶠ σ ∈ augFaces K,
      numDerangements σ.card * reducedBetti F (link K σ) (r - σ.card) := by
  have hfin : (augFaces K).Finite := (hK.insert ∅).subset fun σ hσ => mem_augFaces.1 hσ
  have := hfin.fintype
  obtain ⟨e⟩ := nonempty_reducedCoeffHomology_injectiveWordComplex_equiv hK (ModuleCat.of F F) r
  have hlk (σ : Finset V) (r : ℤ) :=
    finite_reducedCoeffHomology (F := F) (finite_link hK σ) r
  rw [reducedBetti, e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma,
    ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ∑ _j : Fin (numDerangements σ.1.card), reducedBetti F (link K σ.1) (r - σ.1.card) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The Poincaré polynomial of the complex of injective words**: for a finite simplicial complex
`K` and a field `F`, `p_F(Γ(K), t) = ∑_σ D(|σ|) t^{|σ|} p_F(lk(K, σ), t)`, where `σ` runs
through the faces of `K`, including the empty face, and `D(n)` is the number of derangements of `n`
elements. Corollary 4.3 of arXiv:1908.03394, without the assumption that `K` is connected. -/
theorem reducedPoincarePolynomial_injectiveWordComplex {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) :
    reducedPoincarePolynomial F (injectiveWordComplex K) = ∑ᶠ σ ∈ augFaces K,
      C (numDerangements σ.card) * X ^ σ.card * reducedPoincarePolynomial F (link K σ) := by
  have hfin : (augFaces K).Finite := (hK.insert ∅).subset fun σ hσ => mem_augFaces.1 hσ
  have hΓ : (injectiveWordComplex K).faces.Finite :=
    ((finite_complexWords hK).toFinset.powerset.finite_toSet).subset fun s hs =>
      Finset.mem_powerset.2 fun w hw =>
        (finite_complexWords hK).mem_toFinset.2 ((mem_fullSub_orderComplex.1 hs).2.2 w hw)
  ext i
  rw [coeff_reducedPoincarePolynomial hΓ, reducedBetti_injectiveWordComplex hK,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  congr 1
  split_ifs with h
  · rw [coeff_reducedPoincarePolynomial (finite_link hK σ), Nat.cast_sub h]
    congr 1
    ring
  · exact reducedBetti_eq_zero_of_lt _ (by omega)

end Poincare

end TopComb.InjectiveWords
