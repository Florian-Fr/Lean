module

public import CombinatorialAlgebraicTopology.Chapter16.Section3
public import TopComb.SpectralSequence.CWComparison
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Chapter 16, Sections 1 to 3: filtered CW complexes and cellular maps

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 16.1–16.3, pp. 275–283.

The cell filtrations of Section 16.1, Definition 16.2, the formulas (16.8) and (16.9), and
Theorem 16.4 for CW complexes and cellular maps. A CW complex is a subset `C` of a Hausdorff space
with a CW structure, in the sense of Whitehead. Its cellular chain groups are the groups
`Hₙ(Cⁿ, Cⁿ⁻¹; R)`, with the `n`-cells as basis, and `C*(C; M)` is the complex of homomorphisms to an
`R`-module `M`; a cochain of degree `n` is the same as a function from the `n`-cells to `M`
(`TopComb.cwCochainsEquiv`). A cell filtration `C = Cₜ ⊇ ⋯ ⊇ C₀` is an increasing sequence of
subcomplexes `G i`, `i ∈ ℤ`, with `G (-1) = ∅` and `G t = C`.

The corresponding statements for simplicial sets are in the files of Sections 16.1 to 16.3.
-/

@[expose] public section

open TopComb TopComb.CochainFiltration CategoryTheory HomologicalComplex Module Topology
  Topology.RelCWComplex TauCeti Metric

namespace CombinatorialAlgebraicTopology

universe u

section Filtration

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The complex `C*(X, A)` (p. 276) for a subcomplex `A` of a CW complex: the cochains that take the
value `0` on all cells of `A`. They form a subcomplex of `C*(X)`, which is isomorphic to the complex
of the cellular cochains of the relative CW complex `(X, A)`. -/
theorem relative_cochains_cw (A : Subcomplex C) :
    (∀ (n : ℕ) (φ : (cwCochains C R M).X n),
      φ ∈ cwVanishing R M A n ↔ ∀ i ∈ A.I n, cwCochainsEquiv C R M n φ i = 0) ∧
    ∃ e : ∀ n, (cwRelCochains R M A).X n ≃ₗ[R] cwVanishing R M A n, ∀ n m ψ,
      (e m ((cwRelCochains R M A).d n m ψ)).1 = (cwCochains C R M).d n m (e n ψ).1 :=
  ⟨fun _ _ ↦ mem_cwVanishing_iff, cwRelCochainsEquiv R M A, cwRelCochainsEquiv_d R M A⟩

/-- **The filtration of a cell filtration of a CW complex** (p. 276). Subcomplexes
`X = Xₜ ⊇ Xₜ₋₁ ⊇ ⋯ ⊇ X₀`, with `X₋₁ = ∅`, give the nested subcomplexes `𝒞ⱼ = C*(X, Xⱼ₋₁)`,
`j = 0, …, t + 1`, of `C*(X)`: a cochain lies in `𝒞ⱼ` if and only if it takes the value `0` on all
cells of `Xⱼ₋₁`. This is a finite filtration `C*(X) = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ ⊇ 𝒞ₜ₊₁ = 0`. -/
theorem cell_filtration_cw {G : ℤ →o Subcomplex C} {t : ℤ} (h₀ : G (-1) = ⊥) (ht : G t = ⊤) :
    (cwFiltration R M G).IsFiniteBetween 0 t ∧
      ∀ (j : ℤ) (n : ℕ) (φ : (cwCochains C R M).X n),
        CochainFiltration.extendEquiv ComplexShape.embeddingUpNat (cwCochains C R M)
          (i := n) rfl φ ∈ (cwFiltration R M G).sub j n ↔
            ∀ i ∈ (G (j - 1)).I n, cwCochainsEquiv C R M n φ i = 0 :=
  ⟨isFiniteBetween_cwFiltration R M h₀ ht, fun _ _ φ ↦
    (extendEquiv_mem_ofEmbedding (e := ComplexShape.embeddingUpNat) (cwFiltrationSub R M G)
      (fun h ↦ cwFiltrationSub_anti R M G h) (cwFiltrationSub_d_mem R M G) rfl φ).trans
        (mem_cwFiltrationSub G)⟩

/-- The filtration of a CW complex by its skeleta (p. 276) gives the standard skeleton filtration of
the cochains. If all cells have dimension at most `t`, then the `t`-skeleton is the whole
complex. -/
theorem skeleta_filtration_cw :
    (∀ (i : ℤ) (n : ℕ) (e : cell C n), e ∈ (cwSkeleta C i).I n ↔ (n : ℤ) ≤ i) ∧
    (∀ t : ℤ, (∀ n : ℕ, t < n → IsEmpty (cell C n)) → cwSkeleta C t = ⊤) ∧
    cwFiltration R M (cwSkeleta C) =
      skeletonFiltration ((cwCochains C R M).extend ComplexShape.embeddingUpNat) := by
  refine ⟨fun _ _ ↦ mem_cwSkeleta_I, fun _ ↦ cwSkeleta_eq_top,
    CochainFiltration.ext (funext fun j ↦ funext fun i ↦ ?_)⟩
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    ext x
    obtain ⟨φ, rfl⟩ := (CochainFiltration.extendEquiv ComplexShape.embeddingUpNat
      (cwCochains C R M) (i := n) rfl).surjective x
    refine (extendEquiv_mem_ofEmbedding (e := ComplexShape.embeddingUpNat)
      (cwFiltrationSub R M (cwSkeleta C)) (fun h ↦ cwFiltrationSub_anti R M (cwSkeleta C) h)
        (cwFiltrationSub_d_mem R M (cwSkeleta C)) rfl φ).trans ?_
    rw [cwFiltrationSub_skeleta]
    rcases le_or_gt j n with h | h
    · rw [skeletonFiltration_sub_of_le h, ite_eq_left h]
      exact iff_of_true trivial trivial
    · rw [skeletonFiltration_sub_of_lt h, ite_eq_right (not_le.2 h), Submodule.mem_bot]
      exact ((CochainFiltration.extendEquiv ComplexShape.embeddingUpNat (cwCochains C R M)
        (i := n) rfl).map_eq_zero_iff).symm
  · have := subsingleton_extend_X ComplexShape.embeddingUpNat (cwCochains C R M) (n := i)
      fun n hn ↦ hi ⟨n, hn⟩
    exact Subsingleton.elim _ _

/-- **Displays (16.8) and (16.9) for cell filtrations of CW complexes** (pp. 276 and 279):
`E₀^{p,q} ≅ C^{p+q}(X_p, X_{p-1})` and `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1})`. In the first two
isomorphisms, the cochains and the cohomology are the cellular ones of the relative CW complex
`(X_p, X_{p-1})`; in the third one the cohomology is relative singular cohomology. -/
theorem display_16_8_cw (G : ℤ →o Subcomplex C) (p q : ℤ) (n : ℕ) (hn : p + q = n) :
    Nonempty (((cwFiltration R M G).spectralSequence.page 0).X (p, q) ≃ₗ[R]
      (cwRelCochains R M (cwStage G p)).X n) ∧
    Nonempty (((cwFiltration R M G).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (cwRelCochains R M (cwStage G p)).homology n) ∧
    Nonempty (((cwFiltration R M G).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (TopPair.ofInclusion (X := TopCat.of X) (s := (G (p - 1) : Set X)) (t := (G p : Set X))
        (G.monotone (show p - 1 ≤ p by lia))).singularCohomology (ModuleCat.of R R) R M n) :=
  ⟨⟨cwPageZeroEquiv R M G p hn⟩, ⟨cwPageOneEquiv R M G p hn⟩, ⟨cwPageOneSingularEquiv R M G p hn⟩⟩

end Filtration

section Preimage

/-- **When is `φ⁻¹(A)` a subcomplex?** (addition to Definition 16.2, p. 276). For a continuous map
`φ : X → Y` of CW complexes and a subcomplex `A` of `Y`, the set `φ⁻¹(A)` is a subcomplex of `X` if
and only if every open cell of `X` is mapped into `A` or into the complement of `A`. -/
theorem preimage_subcomplex_iff {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {C : Set X} [CWComplex C] {C' : Set Y} [CWComplex C']
    (f : TopCat.of C ⟶ TopCat.of C') (A : Subcomplex C') :
    (∃ B : Subcomplex C, ∀ x : C, x.1 ∈ B ↔ (f x).1 ∈ A) ↔
      ∀ (n : ℕ) (i : cell C n), (∀ x : C, x.1 ∈ openCell n i → (f x).1 ∈ A) ∨
        ∀ x : C, x.1 ∈ openCell n i → (f x).1 ∉ A :=
  (exists_subcomplex_preimage_iff f A).trans
    ⟨fun h ↦ h.openCell, fun h ↦ ⟨fun _ hx ↦ hx.elim, h⟩⟩

/-- For a unit vector `p`, the map `x ↦ x + (|⟨p, x⟩| - ⟨p, x⟩) p` preserves the norm. -/
private theorem norm_fold {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : E}
    (hp : ‖p‖ = 1) (x : E) : ‖x + (|inner ℝ p x| - inner ℝ p x) • p‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, hp,
    inner_smul_right, real_inner_comm p x, Real.norm_eq_abs, mul_one, sq_abs]
  have := sq_abs (inner ℝ p x)
  linear_combination this

/-- **The preimage of a subcomplex under a cellular map** (remark on Definition 16.2, p. 276) need
not be a subcomplex: the unit circle has a CW structure, a cellular map `f` to itself and a
subcomplex `A` such that `f⁻¹(A)` is not a subcomplex. In the proof the circle has one vertex and
one edge, `A` is the vertex, and `f` folds the circle such that `f⁻¹(A)` consists of the vertex and
its antipode. -/
theorem cellular_preimage_not_subcomplex :
    let S := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    ∃ (_ : CWComplex S) (f : TopCat.of S ⟶ TopCat.of S) (A : Subcomplex S), IsCellular S S f ∧
      ¬ ∃ B : Subcomplex S, ∀ x : S, x.1 ∈ B ↔ (f x).1 ∈ A := by
  intro S
  have h : Fintype.card (Fin 2) = 1 + 1 := by simp
  let _ := sphereCWComplex h
  set p := spherePole h
  have hS : p ∈ S := spherePole_mem_sphere h
  have hp₁ : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hS
  let f : TopCat.of S ⟶ TopCat.of S := TopCat.ofHom
    ⟨fun x ↦ ⟨x.1 + (|inner ℝ p x.1| - inner ℝ p x.1) • p, mem_sphere_zero_iff_norm.2
      ((norm_fold hp₁ x.1).trans (mem_sphere_zero_iff_norm.1 x.2))⟩, by fun_prop⟩
  have hf (x : S) : (f x).1 = x.1 + (|inner ℝ p x.1| - inner ℝ p x.1) • p := rfl
  have hsk : (skeletonLT S 1 : Set (EuclideanSpace ℝ (Fin 2))) = {p} :=
    skeletonLT_sphereCWComplex h le_rfl (by simp)
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp₁, one_pow]
  have hpf : (f ⟨p, hS⟩).1 = p := by simp [hf]
  have hmem (x : S) : x.1 ∈ skeletonLT S 1 ↔ x.1 = p := by
    rw [← SetLike.mem_coe, hsk, Set.mem_singleton_iff]
  have hcard : Nat.card (cell S 1) = 1 := by simpa using nat_card_cell_sphereCWComplex h 1
  have hsub : Subsingleton (cell S 1) := (Nat.card_eq_one_iff_unique.1 hcard).1
  -- Every point different from the pole lies in the open `1`-cell.
  have hcell (x : S) (hx : x.1 ≠ p) : ∃ i : cell S 1, x.1 ∈ openCell 1 i := by
    have hx' : x.1 ∈ ∅ ∪ ⋃ (n : ℕ) (j : cell S n), openCell n j := by
      rw [union_iUnion_openCell_eq_complex]
      exact x.2
    obtain ⟨n, i, hi⟩ := Set.mem_iUnion₂.1 (hx'.resolve_left fun h ↦ h.elim)
    obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 1 + 1 ≤ n := by lia
    · exact absurd ((hmem x).1 (mem_skeletonLT_iff.2 (Or.inr ⟨0, by simp, i, hi⟩))) hx
    · exact ⟨i, hi⟩
    · exact ((isEmpty_cell_sphereCWComplex h hn).false i).elim
  refine ⟨inferInstance, f, skeletonLT S 1, fun n x hx ↦ ?_, fun hB ↦ ?_⟩
  · by_cases hxp : x.1 = p
    · obtain rfl : x = ⟨p, hS⟩ := Subtype.ext hxp
      change (f ⟨p, hS⟩).1 ∈ skeletonLT S n
      rw [hpf]
      exact hx
    · have hn : 1 < n := by
        by_contra hn
        have hn' : (n : ℕ∞) ≤ 1 := mod_cast not_lt.1 hn
        exact hxp ((hmem x).1 (skeletonLT_mono hn' hx))
      by_cases hfp : (f x).1 = p
      · exact skeletonLT_mono (mod_cast hn.le) ((hmem (f x)).2 hfp)
      · obtain ⟨j, hj⟩ := hcell (f x) hfp
        exact mem_skeletonLT_iff.2 (Or.inr ⟨1, mod_cast hn, j, hj⟩)
  -- The antipode of the pole and a vector orthogonal to the pole lie in the open `1`-cell; only
  -- the first one is mapped to the pole.
  have hne : -p ∈ S := by simpa [S] using hp₁
  let q : EuclideanSpace ℝ (Fin 2) := !₂[-p 1, p 0]
  have hpq : inner ℝ p q = 0 := by
    simp [q, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hq : q ∈ S := by
    rw [mem_sphere_zero_iff_norm, ← hp₁, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [q, Fin.sum_univ_two, add_comm]
  have hqp : q ≠ p := fun h ↦ by
    rw [h, hpp] at hpq
    exact one_ne_zero hpq
  obtain ⟨i, hi⟩ := hcell ⟨-p, hne⟩ fun h ↦ by
    have := congrArg (inner ℝ p) (show -p = p from h)
    rw [inner_neg_right, hpp] at this
    norm_num at this
  obtain ⟨j, hj⟩ := hcell ⟨q, hq⟩ hqp
  obtain rfl := Subsingleton.elim i j
  have h₁ : (f ⟨-p, hne⟩).1 = p := by
    simp only [hf, inner_neg_right, hpp, abs_neg, abs_one, sub_neg_eq_add, add_smul, one_smul]
    abel
  have h₂ : (f ⟨q, hq⟩).1 = q := by simp [hf, hpq]
  rcases (preimage_subcomplex_iff f _).1 hB 1 i with h' | h'
  · exact hqp (h₂.symm.trans ((hmem _).1 (h' ⟨q, hq⟩ hj)))
  · exact h' ⟨-p, hne⟩ hi ((hmem _).2 h₁)

end Preimage

section Maps

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {C : Set X} [CWComplex C] {C' : Set Y} [CWComplex C'] {f : TopCat.of C ⟶ TopCat.of C'}

/-- **Definition 16.2** (p. 276) for CW complexes. Let `φ : X → Y` be a cell map: every open cell of
`X` is mapped into an open cell of `Y`. For a filtration `Y = Yₜ ⊇ ⋯ ⊇ Y₀` by subcomplexes, the sets
`Xᵢ = φ⁻¹(Yᵢ)` are subcomplexes of `X`, and they form a cell filtration of `X`, with `X₋₁ = ∅` and
`Xₜ = X`. This is the pullback of the filtration of `Y` along `φ`. -/
theorem definition_16_2_cw (hf : IsCellMap C C' f) (G : ℤ →o Subcomplex C') :
    (∀ (i : ℤ) (x : C), x.1 ∈ cwPullback (fun i ↦ hf.respectsSubcomplex (G i)) i ↔
      (f x).1 ∈ G i) ∧
    (G (-1) = ⊥ → cwPullback (fun i ↦ hf.respectsSubcomplex (G i)) (-1) = ⊥) ∧
    ∀ t, G t = ⊤ → cwPullback (fun i ↦ hf.respectsSubcomplex (G i)) t = ⊤ :=
  ⟨mem_cwPullback _, cwPullback_eq_bot (fun _ hx ↦ False.elim hx) _, fun _ ↦ cwPullback_eq_top _⟩

/-- **The Leray–Serre filtration** (p. 276) of a cell map `φ : X → Y` of CW complexes: the pullback
of the filtration of `Y` by skeleta. -/
abbrev leraySerreFiltrationCW (hf : IsCellMap C C' f) : ℤ →o Subcomplex C :=
  cwPullback fun i ↦ hf.respectsSubcomplex (cwSkeleta C' i)

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The Leray–Serre filtration of the cellular cochains of `X` is finite if all cells of `Y` have
dimension at most `t`. -/
theorem leraySerreFiltrationCW_isFinite (hf : IsCellMap C C' f) {t : ℤ}
    (h : ∀ n : ℕ, t < n → IsEmpty (cell C' n)) :
    (cwFiltration R M (leraySerreFiltrationCW hf)).IsFiniteBetween 0 t :=
  isFiniteBetween_cwFiltration R M
    ((definition_16_2_cw hf (cwSkeleta C')).2.1 (cwSkeleta_of_neg (by lia)))
    ((definition_16_2_cw hf (cwSkeleta C')).2.2 t (cwSkeleta_eq_top h))

variable {G : ℤ →o Subcomplex C} {G' : ℤ →o Subcomplex C'} (hf : IsCellular C C' f)

/-- **Theorem 16.4(1)** (p. 283) for CW complexes. Let `X = Xₜ ⊇ ⋯ ⊇ X₀` and `X̃ = X̃ₜ ⊇ ⋯ ⊇ X̃₀` be
filtered CW complexes. A cellular map `φ : X → X̃` with `φ(Xᵢ) ⊆ X̃ᵢ` for all `i` induces a morphism
from the spectral sequence of `X̃` to that of `X`. It is the only one that maps the class of a
cochain `x` to the class of its image under `C*(X̃) → C*(X)`. -/
theorem theorem_16_4_1_cw (h : ∀ i, ∀ x : C, x.1 ∈ G i → (f x).1 ∈ G' i) :
    ∃! F : (cwFiltration R M G').spectralSequence ⟶ (cwFiltration R M G).spectralSequence,
      ∀ (n : ℤ) (hn : 0 ≤ n) (p q d : ℤ) (hd : p + q = d) (x : (cwFiltration R M G').Z n p d)
        (hx : (cwExtendMap R M hf).f d x.1 ∈ (cwFiltration R M G).Z n p d),
        (F.hom n).f (p, q) ((cwFiltration R M G').pageClass n hn p q d hd x) =
          (cwFiltration R M G).pageClass n hn p q d hd ⟨(cwExtendMap R M hf).f d x.1, hx⟩ :=
  theorem_16_4_1_cochains _ (isMap_cwCochainsMap R M hf h)

/-- **Theorem 16.4(2)** (p. 283) for CW complexes. If for some `n` all homomorphisms `f_n^{p,q}` of
the morphism of Theorem 16.4(1) are isomorphisms, then so are all `f_s^{p,q}` with `s ≥ n`,
including `s = ∞`, and `φ` induces isomorphisms `H^d(X̃) → H^d(X)` for all `d`, in cellular
cohomology and in singular cohomology. -/
theorem theorem_16_4_2_cw (h : ∀ i, ∀ x : C, x.1 ∈ G i → (f x).1 ∈ G' i) {t : ℤ}
    (h₀ : G (-1) = ⊥) (ht : G t = ⊤) (h₀' : G' (-1) = ⊥) (ht' : G' t = ⊤) (n : ℤ) (hn : 0 ≤ n)
    (hb : ∀ i, Function.Bijective
      (((spectralSequenceMap (isMap_cwCochainsMap R M hf h)).hom n).f i)) :
    (∀ (s : ℤ) (hs : n ≤ s) (i : ℤ × ℤ), Function.Bijective
      (((spectralSequenceMap (isMap_cwCochainsMap R M hf h)).hom s).f i)) ∧
    (∀ d : ℕ, Function.Bijective (homologyMap (cwCochainsMap R M hf) d)) ∧
    ∀ d : ℕ, Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) f d) := by
  have hc := bijective_homologyMap_cwCochainsMap R M hf h (a := 0) h₀ ht h₀' ht' n hn hb
  exact ⟨fun s hs i ↦ bijective_hom_f_of_le _ n hn hb s hs i, hc,
    fun d ↦ (bijective_singularCohomologyMap_iff_of_isCellular R M hf d).2 (hc d)⟩

end Maps

end CombinatorialAlgebraicTopology
