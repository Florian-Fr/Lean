module

public import TopComb.CW.SubcomplexCover
public import TopComb.Homology.ExcisiveCoupleReduced
public import TopComb.Homology.ExcisiveCoupleCohomology

/-!
# Chapter 5, Section 3: the Mayer–Vietoris long exact sequence

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 5.3, pp. 85–86.

`X` is a CW complex, a Hausdorff space with a structure `CWComplex (Set.univ : Set X)` of Mathlib,
and `A`, `B` are subcomplexes with `A ∪ B = X`. Homology is singular homology with coefficients in
an object `R` of an abelian category `C` with coproducts, for example an abelian group. A long exact
sequence is given by its maps in all degrees and by exactness at each of its terms.

The maps are those of the book: `diag x = (i¹ x, i² x)` and `diff (x, y) = j¹ x - j² y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TopComb TopCat AlgebraicTopology
open TauCeti

universe w v u

namespace CombinatorialAlgebraicTopology

section Sign

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasBinaryBiproducts 𝒜] {P Q S T : 𝒜}

/-- The automorphism `(x, y) ↦ (x, -y)` of a direct sum. -/
private def signIso (P Q : 𝒜) : P ⊞ Q ≅ P ⊞ Q where
  hom := biprod.map (𝟙 P) (-𝟙 Q)
  inv := biprod.map (𝟙 P) (-𝟙 Q)

private theorem signIso_hom_hom : (signIso P Q).hom ≫ (signIso P Q).hom = 𝟙 _ :=
  (signIso P Q).hom_inv_id

private theorem exact_of_sign_right {d : S ⟶ T} {f g : T ⟶ P ⊞ Q}
    (hf : f ≫ (signIso P Q).hom = g) {w : d ≫ f = 0} (h : (ShortComplex.mk _ _ w).Exact) :
    ∃ w, (ShortComplex.mk d g w).Exact := by
  subst hf
  have w' : d ≫ f ≫ (signIso P Q).hom = 0 := by rw [reassoc_of% w, zero_comp]
  refine ⟨w', (ShortComplex.exact_iff_of_iso (S₁ := .mk _ _ w) (S₂ := .mk _ _ w')
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (signIso P Q) ?_ ?_)).1 h⟩ <;> simp

private theorem exact_of_sign_left {d : T ⟶ S} {f g : P ⊞ Q ⟶ T}
    (hf : (signIso P Q).hom ≫ f = g) {w : f ≫ d = 0} (h : (ShortComplex.mk _ _ w).Exact) :
    ∃ w, (ShortComplex.mk g d w).Exact := by
  subst hf
  have w' : ((signIso P Q).hom ≫ f) ≫ d = 0 := by rw [Category.assoc, w, comp_zero]
  refine ⟨w', (ShortComplex.exact_iff_of_iso (S₁ := .mk _ _ w) (S₂ := .mk _ _ w')
    (ShortComplex.isoMk (signIso P Q) (Iso.refl _) (Iso.refl _) ?_ ?_)).1 h⟩
  · simp [reassoc_of% signIso_hom_hom (P := P) (Q := Q)]
  · simp

private theorem exact_of_sign {f f' : S ⟶ P ⊞ Q} {g g' : P ⊞ Q ⟶ T}
    (hf : f ≫ (signIso P Q).hom = f') (hg : (signIso P Q).hom ≫ g = g') {w : f ≫ g = 0}
    (h : (ShortComplex.mk _ _ w).Exact) : ∃ w, (ShortComplex.mk f' g' w).Exact := by
  subst hf hg
  have w' : (f ≫ (signIso P Q).hom) ≫ (signIso P Q).hom ≫ g = 0 := by
    rw [Category.assoc, reassoc_of% signIso_hom_hom (P := P) (Q := Q), w]
  refine ⟨w', (ShortComplex.exact_iff_of_iso (S₁ := .mk _ _ w) (S₂ := .mk _ _ w')
    (ShortComplex.isoMk (Iso.refl _) (signIso P Q) (Iso.refl _) ?_ ?_)).1 h⟩
  · simp
  · simp [reassoc_of% signIso_hom_hom (P := P) (Q := Q)]

end Sign

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : Type w} [TopologicalSpace X]

section Maps

variable (A B : Set X)

/-- The map `diag : Hₙ(A ∩ B) ⟶ Hₙ(A) ⊕ Hₙ(B)`, `x ↦ (i¹ x, i² x)`, of the sequence **(5.10)**
(p. 86). -/
def display_5_10_diag (n : ℕ) :
    (toSSet.obj (of ↥(A ∩ B))).homology R n ⟶
      (toSSet.obj (of A)).homology R n ⊞ (toSSet.obj (of B)).homology R n :=
  biprod.lift
    (SSet.homologyMap (toSSet.map
      (ofHom (ContinuousMap.inclusion (inter_subset_left (s := A) (t := B))))) R n)
    (SSet.homologyMap (toSSet.map
      (ofHom (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B))))) R n)

/-- The map `diff : Hₙ(A) ⊕ Hₙ(B) ⟶ Hₙ(A ∪ B)`, `(x, y) ↦ j¹ x - j² y`, of the sequence **(5.10)**
(p. 86). -/
def display_5_10_diff (n : ℕ) :
    (toSSet.obj (of A)).homology R n ⊞ (toSSet.obj (of B)).homology R n ⟶
      (toSSet.obj (of X)).homology R n :=
  biprod.desc (SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) R n)
    (-SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) R n)

/-- The map `diag` of the reduced sequence **(5.12)** (p. 86). -/
def display_5_12_diag (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (of ↥(A ∩ B)) ⟶
      (reducedSingularHomologyFunctor R n).obj (of A) ⊞
        (reducedSingularHomologyFunctor R n).obj (of B) :=
  biprod.lift
    ((reducedSingularHomologyFunctor R n).map
      (ofHom (ContinuousMap.inclusion (inter_subset_left (s := A) (t := B)))))
    ((reducedSingularHomologyFunctor R n).map
      (ofHom (ContinuousMap.inclusion (inter_subset_right (s := A) (t := B)))))

/-- The map `diff` of the reduced sequence **(5.12)** (p. 86). -/
def display_5_12_diff (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (of A) ⊞
        (reducedSingularHomologyFunctor R n).obj (of B) ⟶
      (reducedSingularHomologyFunctor R n).obj (of X) :=
  biprod.desc ((reducedSingularHomologyFunctor R n).map (ofHom (ContinuousMap.subtypeVal A)))
    (-(reducedSingularHomologyFunctor R n).map (ofHom (ContinuousMap.subtypeVal B)))

variable (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The map `diff* : Hⁿ(A ∪ B) ⟶ Hⁿ(A) ⊕ Hⁿ(B)` of the cohomology sequence **(5.13)** (p. 86),
given by the restriction to `A` and the negative of the restriction to `B`. -/
def display_5_13_diff (n : ℕ) :
    (of X).singularCohomology R k M n ⟶
      (of A).singularCohomology R k M n ⊞ (of B).singularCohomology R k M n :=
  biprod.lift (TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal A)) n)
    (-TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal B)) n)

/-- The map `diag* : Hⁿ(A) ⊕ Hⁿ(B) ⟶ Hⁿ(A ∩ B)` of the cohomology sequence **(5.13)** (p. 86), the
sum of the two restrictions. -/
def display_5_13_diag (n : ℕ) :
    (of A).singularCohomology R k M n ⊞ (of B).singularCohomology R k M n ⟶
      (of ↥(A ∩ B)).singularCohomology R k M n :=
  biprod.desc
    (TopCat.singularCohomologyMap (ofHom (ContinuousMap.inclusion inter_subset_left)) n)
    (TopCat.singularCohomologyMap (ofHom (ContinuousMap.inclusion inter_subset_right)) n)

end Maps

section Signs

private theorem diag_eq (A B : Set X) (n : ℕ) :
    IsExcisiveCouple.toBiprod R (X := of X) A B n ≫ (signIso _ _).hom =
      display_5_10_diag R A B n := by
  ext <;> simp [signIso, display_5_10_diag]

private theorem diff_eq (A B : Set X) (n : ℕ) :
    (signIso _ _).hom ≫ IsExcisiveCouple.fromBiprod R (X := of X) A B n =
      display_5_10_diff R A B n := by
  ext <;> simp [signIso, display_5_10_diff]

private theorem reduced_diag_eq (A B : Set X) (n : ℕ) :
    IsExcisiveCouple.reducedToBiprod R (X := of X) A B n ≫ (signIso _ _).hom =
      display_5_12_diag R A B n := by
  ext <;> simp [signIso, display_5_12_diag, IsExcisiveCouple.reducedToBiprod]

private theorem reduced_diff_eq (A B : Set X) (n : ℕ) :
    (signIso _ _).hom ≫ IsExcisiveCouple.reducedFromBiprod R (X := of X) A B n =
      display_5_12_diff R A B n := by
  ext <;> simp [signIso, display_5_12_diff, IsExcisiveCouple.reducedFromBiprod]

private theorem cohomology_diff_eq (A B : Set X) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    singularCohomologyMayerVietorisToBiprod R k M (X := of X) A B n ≫ (signIso _ _).hom =
      display_5_13_diff R A B k M n := by
  refine biprod.hom_ext _ _ ?_ ?_ <;> simp only [signIso, display_5_13_diff, Category.assoc,
    biprod.map_fst, biprod.map_snd, biprod.lift_fst, biprod.lift_snd, Category.comp_id,
    Preadditive.comp_neg, neg_inj]
  · exact singularCohomologyMayerVietorisToBiprod_fst R k M (X := of X) A B n
  · exact singularCohomologyMayerVietorisToBiprod_snd R k M (X := of X) A B n

private theorem cohomology_diag_eq (A B : Set X) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (signIso _ _).hom ≫ singularCohomologyMayerVietorisFromBiprod R k M (X := of X) A B n =
      display_5_13_diag R A B k M n := by
  refine biprod.hom_ext' _ _ ?_ ?_ <;> simp only [signIso, display_5_13_diag, biprod.inl_desc,
    biprod.inr_desc, biprod.inl_map_assoc, biprod.inr_map_assoc, Category.id_comp,
    Preadditive.neg_comp]
  · exact inl_singularCohomologyMayerVietorisFromBiprod R k M (X := of X) A B n
  · exact neg_eq_iff_eq_neg.2
      (inr_singularCohomologyMayerVietorisFromBiprod R k M (X := of X) A B n)

end Signs

section MayerVietoris

variable [T2Space X] [CWComplex (univ : Set X)] {A B : Subcomplex (univ : Set X)}

/-- The connecting morphism `∂ : Hₙ₊₁(A ∪ B) ⟶ Hₙ(A ∩ B)` of the sequence **(5.10)** (p. 86). -/
def display_5_10_boundary (h : (A : Set X) ∪ B = univ) (n : ℕ) :
    (toSSet.obj (of X)).homology R (n + 1) ⟶
      (toSSet.obj (of ↥((A : Set X) ∩ B))).homology R n :=
  (isExcisiveCouple_of_union_eq_univ R h).δ (n + 1) n

/-- The connecting morphism `∂ : H̃ₙ₊₁(A ∪ B) ⟶ H̃ₙ(A ∩ B)` of the reduced sequence **(5.12)**
(p. 86). -/
def display_5_12_boundary (h : (A : Set X) ∪ B = univ) (n : ℕ) :
    (reducedSingularHomologyFunctor R (n + 1)).obj (of X) ⟶
      (reducedSingularHomologyFunctor R n).obj (of ↥((A : Set X) ∩ B)) :=
  (isExcisiveCouple_of_union_eq_univ R h).reducedδ n

/-- The connecting morphism `∂* : Hⁿ(A ∩ B) ⟶ Hⁿ⁺¹(A ∪ B)` of the cohomology sequence **(5.13)**
(p. 86). -/
def display_5_13_boundary [Projective R] (k : Type*) [Ring k] [Linear k C] (M : C)
    (h : (A : Set X) ∪ B = univ) (n : ℕ) :
    (of ↥((A : Set X) ∩ B)).singularCohomology R k M n ⟶
      (of X).singularCohomology R k M (n + 1) :=
  (isExcisiveCouple_of_union_eq_univ R h).cohomologyδ k M n (n + 1)

/-- **Theorem 5.17** (p. 86), the Mayer–Vietoris long exact sequence **(5.10)**. Let the CW complex
`X` be the union of its subcomplexes `A` and `B`. The sequence
`⋯ ⟶ Hₙ₊₁(X) ⟶ Hₙ(A ∩ B) ⟶ Hₙ(A) ⊕ Hₙ(B) ⟶ Hₙ(X) ⟶ ⋯` with the maps `∂`, `diag` and `diff` is
exact at every term, and it ends with an epimorphism onto `H₀(X)`. -/
theorem theorem_5_17 (h : (A : Set X) ∪ B = univ) :
    (∀ n, ∃ w, (ShortComplex.mk (display_5_10_boundary R h n)
      (display_5_10_diag R (A : Set X) B n) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_10_diag R (A : Set X) B n)
      (display_5_10_diff R (A : Set X) B n) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_10_diff R (A : Set X) B (n + 1))
      (display_5_10_boundary R h n) w).Exact) ∧
    Epi (display_5_10_diff R (A : Set X) B 0) := by
  have H := isExcisiveCouple_of_union_eq_univ R h
  refine ⟨fun n => exact_of_sign_right (diag_eq R _ _ n) (H.exact₁ (n + 1) n),
    fun n => exact_of_sign (diag_eq R _ _ n) (diff_eq R _ _ n) (H.exact₂ n),
    fun n => exact_of_sign_left (diff_eq R _ _ (n + 1)) (H.exact₃ (n + 1) n), ?_⟩
  have := H.epi_fromBiprod_zero
  rw [← diff_eq]
  exact epi_comp _ _

/-- **Remark 5.18** (p. 86), the reduced sequence **(5.12)**. The reduced Mayer–Vietoris sequence is
exact at every term. If `A ∩ B` is nonempty, it ends with an epimorphism onto `H̃₀(X)`. -/
theorem remark_5_18 (h : (A : Set X) ∪ B = univ) :
    (∀ n, ∃ w, (ShortComplex.mk (display_5_12_boundary R h n)
      (display_5_12_diag R (A : Set X) B n) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_12_diag R (A : Set X) B n)
      (display_5_12_diff R (A : Set X) B n) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_12_diff R (A : Set X) B (n + 1))
      (display_5_12_boundary R h n) w).Exact) ∧
    (((A : Set X) ∩ B).Nonempty → Epi (display_5_12_diff R (A : Set X) B 0)) := by
  have H := isExcisiveCouple_of_union_eq_univ R h
  refine ⟨fun n => exact_of_sign_right (reduced_diag_eq R _ _ n) (H.reduced_exact₁ n),
    fun n => exact_of_sign (reduced_diag_eq R _ _ n) (reduced_diff_eq R _ _ n) (H.reduced_exact₂ n),
    fun n => exact_of_sign_left (reduced_diff_eq R _ _ (n + 1)) (H.reduced_exact₃ n), fun hne => ?_⟩
  have := H.epi_reducedFromBiprod_zero hne
  rw [← reduced_diff_eq]
  exact epi_comp _ _

/-- **Remark 5.19** (p. 86), the cohomology sequence **(5.13)**. The sequence
`⋯ ⟵ Hⁿ⁺¹(X) ⟵ Hⁿ(A ∩ B) ⟵ Hⁿ(A) ⊕ Hⁿ(B) ⟵ Hⁿ(X) ⟵ ⋯` with the maps `∂*`, `diag*` and `diff*` is
exact at every term, and it begins with a monomorphism on `H⁰(X)`. -/
theorem remark_5_19 [Projective R] (k : Type*) [Ring k] [Linear k C] (M : C)
    (h : (A : Set X) ∪ B = univ) :
    (∀ n, ∃ w, (ShortComplex.mk (display_5_13_boundary R k M h n)
      (display_5_13_diff R (A : Set X) B k M (n + 1)) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_13_diff R (A : Set X) B k M n)
      (display_5_13_diag R (A : Set X) B k M n) w).Exact) ∧
    (∀ n, ∃ w, (ShortComplex.mk (display_5_13_diag R (A : Set X) B k M n)
      (display_5_13_boundary R k M h n) w).Exact) ∧
    Mono (display_5_13_diff R (A : Set X) B k M 0) := by
  have H := isExcisiveCouple_of_union_eq_univ R h
  refine ⟨fun n => exact_of_sign_right (cohomology_diff_eq R _ _ k M (n + 1))
      (H.cohomology_exact₁ k M n (n + 1)),
    fun n => exact_of_sign (cohomology_diff_eq R _ _ k M n) (cohomology_diag_eq R _ _ k M n)
      (H.cohomology_exact₂ k M n),
    fun n => exact_of_sign_left (cohomology_diag_eq R _ _ k M n)
      (H.cohomology_exact₃ k M n (n + 1)), ?_⟩
  have := H.mono_cohomologyToBiprod_zero k M
  rw [← cohomology_diff_eq]
  exact mono_comp _ _

end MayerVietoris

section Naturality

variable [T2Space X] [CWComplex (univ : Set X)] {A B : Subcomplex (univ : Set X)}
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  {A' B' : Subcomplex (univ : Set Y)}

/-- The map `S ⟶ T` that a continuous map `f` with `f(S) ⊆ T` induces on subspaces. -/
abbrev restrictHom (f : C(X, Y)) {S : Set X} {T : Set Y} (h : MapsTo f S T) : of S ⟶ of T :=
  ofHom ⟨h.restrict, f.continuous.restrict h⟩

/-- **Proposition 5.20** (p. 86). Let the CW complexes `X` and `Y` be unions of subcomplexes,
`X = A ∪ B` and `Y = A' ∪ B'`, and let `φ : X ⟶ Y` be a continuous map with `φ(A) ⊆ A'` and
`φ(B) ⊆ B'`. Then the maps induced by `φ` form a morphism between the Mayer–Vietoris sequences
**(5.10)**: they commute with `∂`, `diag` and `diff`. -/
theorem proposition_5_20 (h : (A : Set X) ∪ B = univ) (h' : (A' : Set Y) ∪ B' = univ) (φ : C(X, Y))
    (hA : MapsTo φ (A : Set X) A') (hB : MapsTo φ (B : Set X) B') (n : ℕ) :
    display_5_10_boundary R h n ≫
        SSet.homologyMap (toSSet.map (restrictHom φ (hA.inter_inter hB))) R n =
      SSet.homologyMap (toSSet.map (ofHom φ)) R (n + 1) ≫ display_5_10_boundary R h' n ∧
    display_5_10_diag R (A : Set X) B n ≫
        biprod.map (SSet.homologyMap (toSSet.map (restrictHom φ hA)) R n)
          (SSet.homologyMap (toSSet.map (restrictHom φ hB)) R n) =
      SSet.homologyMap (toSSet.map (restrictHom φ (hA.inter_inter hB))) R n ≫
        display_5_10_diag R (A' : Set Y) B' n ∧
    display_5_10_diff R (A : Set X) B n ≫ SSet.homologyMap (toSSet.map (ofHom φ)) R n =
      biprod.map (SSet.homologyMap (toSSet.map (restrictHom φ hA)) R n)
          (SSet.homologyMap (toSSet.map (restrictHom φ hB)) R n) ≫
        display_5_10_diff R (A' : Set Y) B' n := by
  refine ⟨(isExcisiveCouple_of_union_eq_univ R h).δ_naturality
    (isExcisiveCouple_of_union_eq_univ R h') (ofHom φ) hA hB (n + 1) n, ?_, ?_⟩
  · ext <;> simp [display_5_10_diag, ← SSet.homologyMap_comp, ← Functor.map_comp] <;> rfl
  · ext <;> simp [display_5_10_diff, ← SSet.homologyMap_comp, ← Functor.map_comp] <;> rfl

end Naturality

end CombinatorialAlgebraicTopology
