module

public import CombinatorialAlgebraicTopology.Chapter16.Section2

/-!
# Chapter 16, Section 3: maps between spectral sequences

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.3, pp. 281–283.

A spectral sequence of modules is a `CohomologicalSpectralSequence (ModuleCat R) 0`: tableaux
`E.page n`, `n ≥ 0`, with differentials of bidegree `(n, 1 - n)`, and isomorphisms of the cohomology
of `E.page n` with `E.page (n + 1)`. Morphisms are the morphisms of the category of spectral
sequences.

A map `φ : X → X̃` of cell complexes induces a map of cochain complexes `C*(X̃) → C*(X)`. So the
morphism of Theorem 16.4 goes from the spectral sequence of `X̃` to that of `X`.
-/

@[expose] public section

open TopComb TopComb.CochainFiltration CategoryTheory HomologicalComplex Module Simplicial Opposite

namespace CombinatorialAlgebraicTopology

universe u v w

section Algebra

variable {R : Type*} [Ring R]

/-- **Definition 16.3** (p. 282). A morphism of spectral sequences is a collection of homomorphisms
`f_n^{p,q} : E_n^{p,q} → Ẽ_n^{p,q}` that commute with the differentials of the tableaux and for
which `f_{n+1}` is the map on the cohomology of the tableaux induced by `f_n`, for the
identifications of (16.7). -/
theorem definition_16_3 {E E' : CohomologicalSpectralSequence (ModuleCat.{v} R) 0}
    (f : ∀ (n : ℤ) (hn : 0 ≤ n) (i : ℤ × ℤ), (E.page n).X i ⟶ (E'.page n).X i) :
    (∃! φ : E ⟶ E', ∀ (n : ℤ) (hn : 0 ≤ n) (i : ℤ × ℤ), (φ.hom n).f i = f n hn i) ↔
      ∃ comm : ∀ (n : ℤ) (hn : 0 ≤ n) (i j : ℤ × ℤ),
          f n hn i ≫ (E'.page n).d i j = (E.page n).d i j ≫ f n hn j,
        ∀ (n : ℤ) (hn : 0 ≤ n) (i : ℤ × ℤ),
          homologyMap { f := f n hn, comm' := fun i j _ ↦ comm n hn i j } i ≫
              (E'.iso n (n + 1) i).hom =
            (E.iso n (n + 1) i).hom ≫ f (n + 1) (by lia) i := by
  constructor
  · rintro ⟨φ, hφ, -⟩
    obtain rfl : (fun n hn i ↦ (φ.hom n hn).f i) = f :=
      funext fun n ↦ funext fun hn ↦ funext fun i ↦ hφ n hn i
    exact ⟨fun n hn i j ↦ (φ.hom n hn).comm i j, fun n hn i ↦ φ.comm n (n + 1) i⟩
  · rintro ⟨comm, h⟩
    refine ⟨{ hom := fun n hn ↦ { f := f n hn, comm' := fun i j _ ↦ comm n hn i j }
              comm := fun n n' i hn' hn ↦ ?_ }, fun _ _ _ ↦ rfl, fun ψ hψ ↦ ?_⟩
    · subst hn'
      exact h n hn i
    · exact SpectralSequence.hom_ext fun n hn ↦ HomologicalComplex.hom_ext _ _ fun i ↦ hψ n hn i

variable {K K' : CochainComplex (ModuleCat.{v} R) ℤ} {F : CochainFiltration K}
  {F' : CochainFiltration K'}

/-- **Theorem 16.4(1)** (p. 283) for filtered cochain complexes: a map of cochain complexes
`g : 𝒞 → 𝒞'` with `g(𝒞_p) ⊆ 𝒞'_p` for all `p` induces a morphism of spectral sequences. It is the
only one that maps the class of a cochain `x ∈ Z_n^{p,q}` to the class of `g(x)`. -/
theorem theorem_16_4_1_cochains (g : K ⟶ K')
    (hg : ∀ p i, ∀ x ∈ F.sub p i, g.f i x ∈ F'.sub p i) :
    ∃! f : F.spectralSequence ⟶ F'.spectralSequence,
      ∀ (n : ℤ) (hn : 0 ≤ n) (p q d : ℤ) (hd : p + q = d) (x : F.Z n p d)
        (hx : g.f d x.1 ∈ F'.Z n p d),
        (f.hom n).f (p, q) (F.pageClass n hn p q d hd x) =
          F'.pageClass n hn p q d hd ⟨g.f d x.1, hx⟩ := by
  have hf : IsMap F F' g := fun p i x hx ↦ hg p i x hx
  refine ⟨spectralSequenceMap hf, fun n hn p q d hd x _ ↦
    spectralSequenceMap_pageClass hf n p d hn q hd x, fun f h ↦ ?_⟩
  refine CochainFiltration.hom_ext fun n hn p q x ↦ ?_
  exact (h n hn p q _ rfl x (hf.map_mem_Z n p _ x.2)).trans
    (spectralSequenceMap_pageClass hf n p _ hn q rfl x).symm

/-- **Theorem 16.4(2)** (p. 283) for finite filtrations of cochain complexes: if for some `n` all
homomorphisms `f_n^{p,q}` are isomorphisms, then so are all `f_s^{p,q}` with `s ≥ n`. This includes
the stable tableau `E_∞`, which is `E_s` for large `s`. Moreover, the map induces isomorphisms of
the cohomology groups. -/
theorem theorem_16_4_2_cochains {g : K ⟶ K'} (hg : IsMap F F' g) {t : ℤ}
    (h : F.IsFiniteBetween 0 t) (h' : F'.IsFiniteBetween 0 t) (n : ℤ) (hn : 0 ≤ n)
    (hf : ∀ i, Function.Bijective (((spectralSequenceMap hg).hom n).f i)) :
    (∀ (s : ℤ) (hs : n ≤ s) (i : ℤ × ℤ),
      Function.Bijective (((spectralSequenceMap hg).hom s).f i)) ∧
        ∀ d, Function.Bijective (homologyMap g d) :=
  ⟨fun s hs i ↦ bijective_hom_f_of_le _ n hn hf s hs i,
    fun d ↦ IsMap.bijective_homologyMap hg h h' n hn hf d⟩

end Algebra

section Cells

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {X X' : SSet.{u}}
  {F : ℤ →o X.Subcomplex} {F' : ℤ →o X'.Subcomplex}

/-- **Theorem 16.4(1)** (p. 283). Let `X = Xₜ ⊇ ⋯ ⊇ X₀` and `X̃ = X̃ₜ ⊇ ⋯ ⊇ X̃₀` be filtered cell
complexes. A map `φ : X → X̃` with `φ(Xᵢ) ⊆ X̃ᵢ` for all `i` induces a morphism from the spectral
sequence of `X̃` to that of `X`. It is the only one that maps the class of a cochain `x` to the
class of its image under `C*(X̃) → C*(X)`. -/
theorem theorem_16_4_1 (φ : X ⟶ X') (hφ : ∀ i, F i ≤ (F' i).preimage φ) :
    ∃! f : (cellFiltration R M F').spectralSequence ⟶ (cellFiltration R M F).spectralSequence,
      ∀ (n : ℤ) (hn : 0 ≤ n) (p q d : ℤ) (hd : p + q = d) (x : (cellFiltration R M F').Z n p d)
        (hx : (cellExtendMap R M φ).f d x.1 ∈ (cellFiltration R M F).Z n p d),
        (f.hom n).f (p, q) ((cellFiltration R M F').pageClass n hn p q d hd x) =
          (cellFiltration R M F).pageClass n hn p q d hd ⟨(cellExtendMap R M φ).f d x.1, hx⟩ :=
  theorem_16_4_1_cochains _ (isMap_cellCochainsMap R M φ hφ)

/-- **Theorem 16.4(2)** (p. 283). If for some `n` all homomorphisms `f_n^{p,q}` of the morphism of
Theorem 16.4(1) are isomorphisms, then so are all `f_s^{p,q}` with `s ≥ n`, including `s = ∞`, and
`φ` induces isomorphisms `H^d(X̃) → H^d(X)` for all `d`. -/
theorem theorem_16_4_2 (φ : X ⟶ X') (hφ : ∀ i, F i ≤ (F' i).preimage φ) {t : ℤ}
    (h₀ : F (-1) = ⊥) (ht : F t = ⊤) (h₀' : F' (-1) = ⊥) (ht' : F' t = ⊤) (n : ℤ) (hn : 0 ≤ n)
    (hf : ∀ i, Function.Bijective
      (((spectralSequenceMap (isMap_cellCochainsMap R M φ hφ)).hom n).f i)) :
    (∀ (s : ℤ) (hs : n ≤ s) (i : ℤ × ℤ), Function.Bijective
      (((spectralSequenceMap (isMap_cellCochainsMap R M φ hφ)).hom s).f i)) ∧
        ∀ d : ℕ, Function.Bijective (homologyMap (cellPull R M φ) d) :=
  ⟨fun s hs i ↦ bijective_hom_f_of_le _ n hn hf s hs i,
    fun d ↦ bijective_homologyMap_cellCochainsMap R M φ hφ (a := 0) h₀ ht h₀' ht' n hn hf d⟩

end Cells

end CombinatorialAlgebraicTopology
