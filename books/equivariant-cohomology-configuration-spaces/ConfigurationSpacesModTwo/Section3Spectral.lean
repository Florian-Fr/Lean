module

public import TopComb.WreathSquareSpectral.TensorSquare
public import TopComb.WreathSquareSpectral.ModuleStructure

/-!
# Section 3.3: the spectral sequences of `(X × X) ×_{ℤ/2} S^{d-1}` and `(X × X) ×_{ℤ/2} Eℤ/2`

All coefficients are in `𝔽₂`, and `ℤ/2` exchanges the factors of `X × X`. The model of `Eℤ/2` is the
sphere `S^∞` with the antipodal map, with `Bℤ/2 = ℝP^∞`; Theorem 3.4 is also stated for every
contractible space with a covering space action of `ℤ/2`. The space `(X × X) ×_{ℤ/2} S^{d-1}` is
`WreathSquare X (d - 1)`.

The Serre spectral sequence of a map `π : W → B` is the spectral sequence of the filtration of the
singular cochains of `W` by the preimages of the skeleta of the singular complex of `B`
(`serreTower`). The space `X` is an arbitrary space; it need not be a CW complex.
-/

@[expose] public section

open TopComb TopComb.Height TopComb.WreathSquareSpectral TopComb.Examples
open TopComb.WreathSquareSpectral.IsAssociatedBundle (SecondPage singularProj)
open CategoryTheory Module

namespace ConfigurationSpacesModTwo

/-! ### The module `V ⊗ V` -/

/-- **Lemma 3.1.** For a vector space `V` over `𝔽₂` with a basis `v` indexed by a linearly ordered
set `I`, the `𝔽₂[ℤ/2]`-module `V ⊗ V` is the direct sum of the trivial module with basis `I` and of
the free module with basis the pairs `i < j`. The generators of the trivial modules correspond to
the elements `vᵢ ⊗ vᵢ`, the generators of the free modules to the elements `vᵢ ⊗ vⱼ`, `i < j`. If
the element `vᵢ` has the degree `deg i`, the isomorphism `Φ` is compatible with the grading. -/
theorem lemma_3_1 {V I : Type} [AddCommGroup V] [Module (ZMod 2) V] [LinearOrder I]
    (v : Basis I (ZMod 2) V) :
    ∃ Φ : SquareModel (ZMod 2) I ≃ₗ[MonoidAlgebra (ZMod 2) ℤˣ]
        (swapRepresentation (ZMod 2) V).asModule,
      (∀ i, Φ ((Representation.trivial (ZMod 2) ℤˣ (I →₀ ZMod 2)).asModuleEquiv.symm
          (Finsupp.single i 1), 0) =
        (swapRepresentation (ZMod 2) V).asModuleEquiv.symm (v i ⊗ₜ v i)) ∧
      (∀ p : OrderedPair I, Φ (0, Finsupp.single p 1) =
        (swapRepresentation (ZMod 2) V).asModuleEquiv.symm (v p.1.1 ⊗ₜ v p.1.2)) ∧
      ∀ (deg : I → ℕ) (n : ℕ),
        (fun x ↦ (swapRepresentation (ZMod 2) V).asModuleEquiv (Φ x)) ''
          (modelGradedPart (k := ZMod 2) deg n) = gradedPart v deg n :=
  ⟨tensorSquareEquiv v, tensorSquareEquiv_diagonal v, tensorSquareEquiv_pair v, fun deg n ↦
    SetLike.ext'_iff.1 (map_tensorSquareEquiv_gradedPart v deg n)⟩

/-! ### The second pages -/

variable (X : Type) [TopologicalSpace X]

/-- **The equation (32)**: `E₂^{r,s}(∞) ≅ H^r(ℤ/2; H^s(X × X; 𝔽₂))`. -/
theorem equation_32 (r s : ℕ) : Nonempty
    (SecondPage (InfiniteWreathSquare.toProjective X) r s ≃ₗ[ZMod 2]
      groupCohomology (fibreRep (ZMod 2) ℤˣ (Square X) s) r) :=
  ⟨infinitePageEquivGroupCohomology X r s⟩

/-- **The equation (31)**: `E₂^{r,s}(d) ≅ H^r(ℝP^{d-1}; ℋ^s(X × X; 𝔽₂))` for `d ≥ 2`, with the local
coefficient system of the cohomology of the fibres. -/
theorem equation_31 {d : ℕ} (hd : 2 ≤ d) (r s : ℕ) : Nonempty
    (SecondPage (WreathSquare.toProjective X (d - 1)) r s ≃ₗ[ZMod 2]
      ((isAssociatedBundle_wreathSquare X (d - 1)).fibreSystem (ZMod 2) s).cohomology r) :=
  ⟨finitePageEquiv X (by omega) r s⟩

/-- **Lemma 3.2, the terms**: `E₂^{r,s}(∞)` is isomorphic to `H^s(X × X; 𝔽₂)^{ℤ/2}` for `r = 0`, to
`H^{s/2}(X; 𝔽₂)` for `r > 0` and even `s`, and to zero for `r > 0` and odd `s`. -/
theorem lemma_3_2 (r s : ℕ) :
    (r = 0 → Nonempty (SecondPage (InfiniteWreathSquare.toProjective X) r s ≃ₗ[ZMod 2]
      symmetricClasses X s)) ∧
    (0 < r → Even s → Nonempty (SecondPage (InfiniteWreathSquare.toProjective X) r s ≃ₗ[ZMod 2]
      H X (s / 2))) ∧
    (0 < r → Odd s → Subsingleton (SecondPage (InfiniteWreathSquare.toProjective X) r s)) := by
  refine ⟨?_, fun hr hs ↦ ?_, fun hr hs ↦ subsingleton_infiniteOddColumn X hr.ne' hs⟩
  · rintro rfl
    exact ⟨(infiniteColumnZeroEquiv X s).symm⟩
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hs
    rw [Nat.mul_div_cancel_left j two_pos]
    exact nonempty_infiniteEvenColumnEquiv X hr.ne' j

variable {X} in
/-- **Lemma 3.2, the module structure.** Let the groups `Hʲ(X; 𝔽₂)` be finite dimensional, with
bases `v j` indexed by `ι j`, and with a linear order on the set `I` of all indices. The classes
`D n s a = wⁿ (v_a × v_a)` and `O s (a, b) = v_a × v_b + v_b × v_a`, `a < b`, form a basis of
`E₂^{*,*}(∞)`: a basis of `E₂^{0,s}(∞)` consists of the elements `D 0 s a` with `2|a| = s` and
`O s (a, b)` with `|a| + |b| = s`, and a basis of `E₂^{n,s}(∞)`, `n > 0`, consists of the elements
`D n s a` with `2|a| = s`. The powers `wᵐ` of the generator `w ∈ H¹(Bℤ/2; 𝔽₂)`, which are a basis of
`H^*(Bℤ/2; 𝔽₂)`, operate by `wᵐ · D n s a = D (m + n) s a` and by `wᵐ · O s (a, b) = 0`, `m > 0`.
Hence `E₂^{*,*}(∞)` is the direct sum of the free modules `H^*(ℤ/2; 𝔽₂)` indexed by `I` and of the
modules `𝔽₂` indexed by the pairs `a < b`, with trivial operation. -/
theorem lemma_3_2_module {ι : ℕ → Type} [∀ j, Finite (ι j)] [LinearOrder (Σ j, ι j)]
    (v : ∀ j, Basis (ι j) (ZMod 2) (H X j)) :
    ∃ (D : ∀ n s, {a : Σ j, ι j // a.1 + a.1 = s} →
        SecondPage (InfiniteWreathSquare.toProjective X) n s)
      (O : ∀ s, {c : PairIndex ι s // c.1.1 ≠ c.1.2} →
        SecondPage (InfiniteWreathSquare.toProjective X) 0 s),
      (∀ s, LinearIndependent (ZMod 2) (Sum.elim (D 0 s) (O s)) ∧
        Submodule.span (ZMod 2) (Set.range (Sum.elim (D 0 s) (O s))) = ⊤) ∧
      (∀ n s, n ≠ 0 → LinearIndependent (ZMod 2) (D n s) ∧
        Submodule.span (ZMod 2) (Set.range (D n s)) = ⊤) ∧
      (∀ m n R s (hR : m + n = R) a,
        baseAction (ZMod 2) (singularProj (InfiniteWreathSquare.toProjective X)) 2 le_rfl hR s
          (mono InfiniteSphere.projectiveClass m) (D n s a) = D R s a) ∧
      ∀ m R s (hR : m + 0 = R) c, m ≠ 0 →
        baseAction (ZMod 2) (singularProj (InfiniteWreathSquare.toProjective X)) 2 le_rfl hR s
          (mono InfiniteSphere.projectiveClass m) (O s c) = 0 :=
  exists_moduleDecomposition v

/-- **Lemma 3.3**, for `d ≥ 2`: `E₂^{r,s}(d)` is isomorphic to `H^s(X × X; 𝔽₂)^{ℤ/2}` for `r = 0`
and `r = d - 1`, to `H^{s/2}(X; 𝔽₂)` for `1 ≤ r ≤ d - 2` and even `s`, and to zero for
`1 ≤ r ≤ d - 2` and odd `s` and for `r ≥ d`. -/
theorem lemma_3_3 {d : ℕ} (hd : 2 ≤ d) (r s : ℕ) :
    (r = 0 ∨ r = d - 1 → Nonempty
      (SecondPage (WreathSquare.toProjective X (d - 1)) r s ≃ₗ[ZMod 2] symmetricClasses X s)) ∧
    (1 ≤ r → r ≤ d - 2 → Even s → Nonempty
      (SecondPage (WreathSquare.toProjective X (d - 1)) r s ≃ₗ[ZMod 2] H X (s / 2))) ∧
    (1 ≤ r → r ≤ d - 2 → Odd s →
      Subsingleton (SecondPage (WreathSquare.toProjective X (d - 1)) r s)) ∧
    (d ≤ r → Subsingleton (SecondPage (WreathSquare.toProjective X (d - 1)) r s)) := by
  refine ⟨?_, fun hr hr' hs ↦ ?_, fun hr hr' hs ↦ subsingleton_finiteOddColumn X (by omega)
    (by omega) hs, fun hr ↦ subsingleton_finiteHighColumn X (by omega) (by omega) s⟩
  · rintro (rfl | rfl)
    · exact nonempty_finiteColumnZeroEquiv X (by omega) s
    · exact nonempty_finiteTopColumnEquiv X (by omega) s
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hs
    rw [Nat.mul_div_cancel_left j two_pos]
    exact nonempty_finiteEvenColumnEquiv X (by omega) (by omega) j

/-! ### Collapse -/

/-- The Serre spectral sequence of `π` collapses at the term `E₂`: all differentials `d_r`, `r ≥ 2`,
vanish, the terms `E₂^{r,s}` and `E_m^{r,s}` are isomorphic for all `m ≥ 2` and all integers `r`
and `s`, and `E₂^{r,s}`, for `r, s ≥ 0`, is isomorphic to
`E_∞^{r,s} = F^r H^{r+s} / F^{r+1} H^{r+s}` for the filtration `F` of the cohomology of the
total space. -/
def Collapses {W B : Type} [TopologicalSpace W] [TopologicalSpace B] (π : C(W, B)) : Prop :=
  (∀ (m : ℤ) (hm : 2 ≤ m) (a b : ℤ × ℤ),
    ((serreTower (ZMod 2) π).spectralSequence.page m (by lia)).d a b = 0) ∧
  (∀ (m : ℤ) (hm : 2 ≤ m) (a : ℤ × ℤ), Nonempty
    (((serreTower (ZMod 2) π).spectralSequence.page 2).X a ≃ₗ[ZMod 2]
      ((serreTower (ZMod 2) π).spectralSequence.page m (by lia)).X a)) ∧
  ∀ r s : ℕ, Nonempty (SecondPage π r s ≃ₗ[ZMod 2] GradedPiece (ZMod 2) π r s)

theorem collapses_of_degenerates {W B : Type} [TopologicalSpace W] [TopologicalSpace B]
    {π : C(W, B)} (h : (serreTower (ZMod 2) π).Degenerates) : Collapses π :=
  ⟨h, nonempty_page_equiv h, nonempty_page_equiv_gradedPiece h⟩

/-- **Theorem 3.4.** For every space `X` the Serre spectral sequence of the bundle
`X × X → (X × X) ×_{ℤ/2} Eℤ/2 → Bℤ/2` collapses at the term `E₂`. -/
theorem theorem_3_4 : Collapses (InfiniteWreathSquare.toProjective X) :=
  collapses_of_degenerates (degenerates_infiniteWreathSquare X)

variable {X} in
/-- **Theorem 3.4 for every model of `Eℤ/2`**: here `E` is a contractible space, `p : E → B` is the
quotient map of a covering space action of `ℤ/2`, and `q : E × (X × X) → W` is the quotient map of
the diagonal action, with the projection `π : W → B`. -/
theorem theorem_3_4_model {E B W : Type} [TopologicalSpace E] [ContractibleSpace E]
    [TopologicalSpace B] [TopologicalSpace W] [MulAction ℤˣ E] {p : C(E, B)}
    {q : C(E × Square X, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π) : Collapses π :=
  collapses_of_degenerates (degenerates_square_of_acyclic h fun i ↦
    ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
      _ _ _ _ (Nat.succ_ne_zero i)))

/-- **Corollary 3.5.** For every space `X` and every `d ≥ 1` the Serre spectral sequence of the
bundle `X × X → (X × X) ×_{ℤ/2} S^{d-1} → ℝP^{d-1}` collapses at the term `E₂`. -/
theorem corollary_3_5 (d : ℕ) : Collapses (WreathSquare.toProjective X (d - 1)) :=
  collapses_of_degenerates (degenerates_wreathSquare X (d - 1))

end ConfigurationSpacesModTwo
