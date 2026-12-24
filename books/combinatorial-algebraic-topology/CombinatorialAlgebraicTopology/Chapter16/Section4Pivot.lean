module

public import Mathlib.Algebra.DirectSum.Module
public import TopComb.SpectralSequence.MoebiusPages
public import TopComb.SpectralSequence.PivotMoebius
public import TopComb.SpectralSequence.Whitney

/-!
# Chapter 16, Section 4: pivots and the Möbius function

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.4, pp. 283–286.

This file contains the filtration of `Δ(K)` by a pivot function with the displays (16.11)–(16.14)
and (16.16), the Whitney cohomology groups, and Proposition 16.5.

A pivot function is given by its weights `w : PivotFunction K`: the weight of an object `x` is the
value `f(x) ≥ 1` for `x ∈ J`, and it is `0` for `x ∉ J`; so `J = w.support`
(`pivot_function_of_data`). The filtration `Δ₀ ⊆ Δ₁ ⊆ ⋯` is `w.filtration`. The category
`S_a ∪ {a}` is `w.Stage a`, the full subcategory of `a` and all objects of smaller weight, and the
object `a` of this category is `w.apex a`. The reduced cohomology `H̃^d(X; M)`, `d ∈ ℤ`, is
`augCellCohomology R M X d`, the cohomology of the cochains on the cells with one more term in
degree `-1`. The entries `E_1^{p,q}` are those of the spectral sequence of the cochain filtration
`𝒞_j = C*(Δ(K), Δ_{j-1}; M)`, with coefficients in a module `M` over an arbitrary ring `R`.

In the library an arrow `x ⟶ y` of a poset is the relation `x ≤ y`.
-/

@[expose] public section

open TopComb TopComb.SpectralSequence TopComb.GluingData TopComb.AcyclicCat
open CategoryTheory HomologicalComplex Module Simplicial Opposite SSet
open scoped DirectSum

namespace CombinatorialAlgebraicTopology

universe u v w

/-! ### Pivots -/

section Pivot

variable {K : Type u} [Category.{v} K]

/-- **The data of a pivot filtration** (p. 284): a set `J` of objects of `K` and a function
`f : J → {1, 2, …}` with `f x ≠ f y` if there is an arrow between the different objects `x` and `y`
give weights `w` with `w = f` on `J` and `w = 0` outside `J`. The category `S_a ∪ {a}` has the
objects `a`, all objects outside `J`, and the objects `b ∈ J` with `f b < f a`. -/
theorem pivot_function_of_data (J : Set K) (f : J → ℕ) (hpos : ∀ a, 0 < f a)
    (hf : ∀ a b : J, (a.1 ⟶ b.1) → a ≠ b → f a ≠ f b) :
    ∃ w : PivotFunction K, (∀ a : J, w.weight a = f a) ∧ (∀ x ∉ J, w.weight x = 0) ∧
      w.support = J ∧ ∀ (a : J) (b : K), (b = a.1 ∨ w.weight b < w.weight a) ↔
        b = a.1 ∨ b ∉ J ∨ ∃ h : b ∈ J, f ⟨b, h⟩ < f a := by
  let w := PivotFunction.ofSubset J f hf
  have h₁ (a : J) : w.weight a = f a := PivotFunction.ofSubset_weight a
  have h₂ (x : K) (hx : x ∉ J) : w.weight x = 0 := dite_eq_right hx
  refine ⟨w, h₁, h₂, ?_, fun a b ↦ or_congr_right ?_⟩
  · ext x
    exact (not_congr (PivotFunction.ofSubset_weight_eq_zero_iff hpos x)).trans not_not
  · by_cases hb : b ∈ J
    · rw [h₁ a, h₁ ⟨b, hb⟩]
      exact ⟨fun h ↦ .inr ⟨hb, h⟩, fun h ↦ h.elim (fun h ↦ absurd hb h) fun h ↦ h.2⟩
    · rw [h₁ a, h₂ b hb]
      exact ⟨fun _ ↦ .inl hb, fun _ ↦ hpos a⟩

variable (w : PivotFunction K)

/-- **The pivot of a chain** (p. 284): in a chain of arrows that are not identities with an object
in `J` there is exactly one object at which the greatest weight is attained. -/
theorem pivot_unique [IsAcyclicCat K] {n : ℕ} (s : (nerve K).nonDegenerate n)
    (hs : ∃ k : Fin (n + 1), s.1.obj k ∈ w.support) :
    ∃! k : Fin (n + 1), ∀ l : Fin (n + 1), w.weight (s.1.obj l) ≤ w.weight (s.1.obj k) :=
  w.existsUnique_pivot s hs

/-- **The filtration by the weight** (p. 284): `Δᵢ` consists of the chains of weight at most `i`, it
is the nerve of the full subcategory of the objects of weight at most `i`, and
`∅ = Δ₋₁ ⊆ Δ₀ ⊆ ⋯ ⊆ Δₜ = Δ(K)` if `t` is an upper bound for the weights. -/
theorem pivot_filtration {t : ℕ} (ht : ∀ x, w.weight x ≤ t) :
    (∀ (i : ℤ) (n : ℕ) (s : (nerve K) _⦋n⦌), s ∈ (w.filtration i).obj (op ⦋n⦌) ↔
      ∀ k : Fin (n + 1), (w.weight (s.obj k) : ℤ) ≤ i) ∧
    (∀ i : ℤ, Nonempty (nerve (Deletion K {x | i < w.weight x}) ≅ (w.filtration i : SSet))) ∧
    w.filtration (-1) = ⊥ ∧ w.filtration t = ⊤ ∧ ∀ i j, i ≤ j → w.filtration i ≤ w.filtration j :=
  ⟨fun _ _ s ↦ w.mem_filtration_iff s, fun i ↦ ⟨w.filtrationIso i⟩,
    w.filtration_eq_bot (by norm_num), w.filtration_eq_top ht, fun _ _ h ↦ w.filtration.monotone h⟩

end Pivot

/-! ### The first tableau -/

section FirstTableau

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

/-- For finitely many summands the product is the direct sum. -/
theorem nonempty_directSum_equiv {ι : Type*} [Finite ι] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] : Nonempty ((∀ i, N i) ≃ₗ[R] ⨁ i, N i) := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨(DirectSum.linearEquivFunOnFintype R ι N).symm⟩

section Fact

variable {X : SSet.{u}} [IsTrisp X] {Y : X.Subcomplex}

/-- **Fact**, display (16.11) (p. 284), for the cochains. Let `Y` be a subcomplex of a trisp `X`
such that no edge has both ends outside `Y` and such that a simplex belongs to `Y` if all its
vertices do. Then `C*(X, Y)` is the product of the *augmented* cochain complexes of the links
`lk v`, shifted by one degree, over the vertices `v ∉ Y`: there are cochain maps to these complexes
which in every degree identify `Cⁿ(X, Y)` with the product. The components are the restrictions
`φ ↦ ± φ(v ∗ τ)`; the coefficients are arbitrary. -/
theorem display_16_11 (hY : HasIsolatedComplement Y) :
    ∃ p : ∀ v : VerticesOutside Y,
        cellCochains R M X Y ⟶ augCellCochains R M (link v.1).toSSet,
      ∀ n, Function.Bijective fun (φ : (cellCochains R M X Y).X n) v ↦ (p v).f n φ :=
  ⟨linkCochainMap R M hY, bijective_linkCochainMap hY⟩

/-- **Fact**, display (16.11) (p. 284), for the cohomology: with finitely many vertices `v ∉ Y`, the
relative cohomology `Hⁿ(X, Y)` is the direct sum of the groups `H̃^{n-1}(lk v)`. -/
theorem display_16_11_cohomology (hY : HasIsolatedComplement Y) [Finite (VerticesOutside Y)]
    (n : ℕ) : Nonempty ((cellCochains R M X Y).homology n ≃ₗ[R]
      ⨁ v : VerticesOutside Y, augCellCohomology R M (link v.1).toSSet (n - 1)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R
    fun v : VerticesOutside Y ↦ augCellCohomology R M (link v.1).toSSet (n - 1)
  exact ⟨relativeCohomologyLinkEquiv R M hY n ≪≫ₗ e⟩

end Fact

section Category

variable {K : Type u} [Category.{v} K] [IsAcyclicCat K] [Finite K] (w : PivotFunction K)

/-- **Display (16.12)** (p. 284): for `p ≥ 1` the entry `E_1^{p,q}` is the direct sum of the groups
`H̃^{p+q-1}(lk a)` over the objects `a` with `f(a) = p`, where `lk a` is the link of `a` in
`Δ(S_a ∪ {a})`. -/
theorem display_16_12 {p : ℤ} (hp : 1 ≤ p) (q : ℤ) :
    Nonempty (((cellFiltration R M w.filtration).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      ⨁ a : {a : K // (w.weight a : ℤ) = p},
        augCellCohomology R M (link (nerveVertex (w.apex a.1))).toSSet (p + q - 1)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R fun a : {a : K // (w.weight a : ℤ) = p} ↦
    augCellCohomology R M (link (nerveVertex (w.apex a.1))).toSSet (p + q - 1)
  exact ⟨w.pageOneEquiv R M (by lia) q ≪≫ₗ e⟩

omit [IsAcyclicCat K] [Finite K] in
/-- **Display (16.13)** (p. 285): `E_1^{0,q} = H^q(Δ(K ∖ J))` for `q ≥ 0`, and `E_1^{0,q} = 0` for
`q < 0`. -/
theorem display_16_13 :
    (∀ q : ℕ, Nonempty (((cellFiltration R M w.filtration).spectralSequence.page 1).X (0, q) ≃ₗ[R]
      (cellCochains R M (nerve (Deletion K w.support)) ⊥).homology q)) ∧
    ∀ q : ℤ, q < 0 → Subsingleton
      (((cellFiltration R M w.filtration).spectralSequence.page 1).X (0, q)) :=
  ⟨fun q ↦ ⟨w.pageOneZeroEquiv R M q rfl⟩, fun _ hq ↦
    subsingleton_cellPage_of_neg R M _ 1 zero_le_one (by simpa using hq)⟩

/-- **Display (16.14)** (p. 285). Let `K` be a finite acyclic category with an initial object `s`
and a terminal object `t` that do not belong to `J`. The value of the Möbius function of `K` at
`s ⟶ t` is its value for `K ∖ J` plus the sum over `a ∈ J` of the products of the values at `s ⟶ a`
and `a ⟶ t` in the category `S_a ∪ {a}`. -/
theorem display_16_14 [∀ x y : K, Finite (x ⟶ y)] [Fintype w.support] {s t : K}
    (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t) (hs₀ : w.weight s = 0)
    (ht₀ : w.weight t = 0) :
    moebius ℤ K (ht.from s) =
      moebius ℤ (Deletion K w.support) (ObjectProperty.homMk (ht.from s) :
        (⟨s, not_not.2 hs₀⟩ : Deletion K w.support) ⟶ ⟨t, not_not.2 ht₀⟩) +
      ∑ a : w.support,
        moebius ℤ (w.Stage a.1) (ObjectProperty.homMk (hs.to a.1) :
          (⟨s, Or.inr (hs₀ ▸ Nat.pos_of_ne_zero a.2)⟩ : w.Stage a.1) ⟶ w.apex a.1) *
        moebius ℤ (w.Stage a.1) (ObjectProperty.homMk (ht.from a.1) :
          w.apex a.1 ⟶ (⟨t, Or.inr (ht₀ ▸ Nat.pos_of_ne_zero a.2)⟩ : w.Stage a.1)) :=
  w.moebius_eq_add_sum hs ht hs₀ ht₀

end Category

section Posets

variable {P : Type u} [PartialOrder P] [Finite P]

/-- **Display (16.16)** (p. 285). Let `J` be a lower ideal of a finite poset `P`, and let `f` be a
strictly order-preserving function on `J` with values in `{1, 2, …}`. For `p ≥ 1` the entry
`E_1^{p,q}` is the direct sum of the groups `H̃^{p+q-1}(Δ(P_{<a}) ∗ Δ(P_{>a} ∩ (P ∖ J)))` over the
elements `a ∈ J` with `f(a) = p`. -/
theorem display_16_16 (J : LowerSet P) (f : ↥(J : Set P) → ℕ) (hf : StrictMono f)
    (hpos : ∀ a, 0 < f a) {p : ℤ} (hp : 1 ≤ p) (q : ℤ) :
    Nonempty (((cellFiltration R M (posetPivot J f hf).filtration).spectralSequence.page 1).X
        (p, q) ≃ₗ[R]
      ⨁ a : {a : ↥(J : Set P) // (f a : ℤ) = p}, augCellCohomology R M
        (join (nerve (Set.Iio a.1.1)) (nerve {b : P // a.1.1 < b ∧ b ∉ J})) (p + q - 1)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R fun a : {a : ↥(J : Set P) // (f a : ℤ) = p} ↦
    augCellCohomology R M
      (join (nerve (Set.Iio a.1.1)) (nerve {b : P // a.1.1 < b ∧ b ∉ J})) (p + q - 1)
  exact ⟨posetPageOneEquiv hf hpos R M (by lia) q ≪≫ₗ e⟩

/-- **The first tableau for `J = P`** (p. 285). If `f` is a strictly order-preserving function on a
finite poset `P` with values in `{1, 2, …}`, for example the rank function of a ranked poset, then
`E_1^{p,q}` is the direct sum of the groups `H̃^{p+q-1}(Δ(P_{<a}))` over the elements `a` with
`f(a) = p`, for all `p, q ∈ ℤ`. -/
theorem whitney_first_tableau {f : P → ℕ} (hf : StrictMono f) (hpos : ∀ a, 0 < f a) (p q : ℤ) :
    Nonempty (((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page 1).X
        (p, q) ≃ₗ[R] ⨁ a : {a : P // (f a : ℤ) = p},
      augCellCohomology R M (nerve (Set.Iio a.1)) (p + q - 1)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R fun a : {a : P // (f a : ℤ) = p} ↦
    augCellCohomology R M (nerve (Set.Iio a.1)) (p + q - 1)
  exact ⟨wholePageOneEquiv hf hpos R M p q ≪≫ₗ e⟩

/-- **Whitney cohomology groups** (p. 285): for `d ∈ ℤ` the sum `W^d(P)` of the entries `E_1^{p,q}`,
`p + q = d`, of the preceding tableau is the direct sum of the groups `H̃^{d-1}(Δ(P_{<a}))` over all
`a ∈ P`. The sum of the entries is written as a product over all `p ∈ ℤ`; only the entries with
`1 ≤ p ≤ t` can be different from `0`, where `t` is an upper bound for `f`. -/
theorem whitney_cohomology {f : P → ℕ} (hf : StrictMono f) (hpos : ∀ a, 0 < f a) (d : ℤ) :
    Nonempty ((∀ p : ℤ, ((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page
        1).X (p, d - p)) ≃ₗ[R] ⨁ a : P, augCellCohomology R M (nerve (Set.Iio a)) (d - 1)) ∧
    ∀ t : ℕ, (∀ a, f a ≤ t) → ∀ p : ℤ, p < 1 ∨ t < p → Subsingleton
      (((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page 1).X
        (p, d - p)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R fun a : P ↦
    augCellCohomology R M (nerve (Set.Iio a)) (d - 1)
  refine ⟨⟨whitneyEquiv hf hpos R M d ≪≫ₗ e⟩, fun t ht p hp ↦ ?_⟩
  have : IsEmpty {a : P // (f a : ℤ) = p} := ⟨fun a ↦ by
    have := a.2
    have := hpos a.1
    have := ht a.1
    lia⟩
  exact (wholePageOneEquiv hf hpos R M p (d - p)).injective.subsingleton

/-- **Whitney cohomology groups** (p. 285) for a finite poset `P` with a least element `0̂`: for the
poset `P ∖ {0̂}` and a strictly order-preserving function `f` on it with values in `{1, 2, …}`, the
sum of the entries `E_1^{p,q}`, `p + q = d`, is the direct sum of the groups `H̃^{d-1}(Δ((0̂, a)))`
over all `a ≠ 0̂`. -/
theorem whitney_cohomology_orderBot [OrderBot P] {f : {a : P // a ≠ ⊥} → ℕ} (hf : StrictMono f)
    (hpos : ∀ a, 0 < f a) (d : ℤ) :
    Nonempty ((∀ p : ℤ, ((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page
        1).X (p, d - p)) ≃ₗ[R]
      ⨁ a : {a : P // a ≠ ⊥}, augCellCohomology R M (nerve (Set.Ioo ⊥ a.1)) (d - 1)) := by
  obtain ⟨e⟩ := nonempty_directSum_equiv R fun a : {a : P // a ≠ ⊥} ↦
    augCellCohomology R M (nerve (Set.Ioo ⊥ a.1)) (d - 1)
  let i (a : {a : P // a ≠ ⊥}) : Set.Ioo ⊥ a.1 ≃o Set.Iio a :=
    { toFun := fun b ↦ ⟨⟨b.1, b.2.1.ne'⟩, b.2.2⟩
      invFun := fun b ↦ ⟨b.1.1, bot_lt_iff_ne_bot.2 b.1.2, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨whitneyEquiv hf hpos R M d ≪≫ₗ LinearEquiv.piCongrRight (fun a ↦
    augCellCohomologyEquivOfIso R M (nerveIsoOfEquivalence (i a).equivalence) (d - 1)) ≪≫ₗ e⟩

end Posets

end FirstTableau

/-! ### The Möbius function -/

section Moebius

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)]
  {s t : C} (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t) (hst : s ≠ t)
  (R : Type w) [Ring R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{max u v w} R]

include hs hst

/-- **Proposition 16.5**, display (16.17) (p. 286). Let `C` be a finite acyclic category with a
terminal object `t` and an initial object `s ≠ t`, and let `E` be a spectral sequence that converges
to the cohomology of `Δ(C̄)`, `C̄ = C ∖ {s, t}`. Then `μ_C(s) = ∑ (-1)^{p+q} rk E_n^{p,q} - 1` for
all `n`. The entries of the tableau `E_n` are supposed to be finitely generated and only finitely
many of them to have positive rank, so that the sum is defined. -/
theorem proposition_16_5 {E : CohomologicalSpectralSequence (ModuleCat.{max u v w} R) 0} {a b : ℤ}
    (h : Convergence E (fun d ↦ cellCohomology R (nerve (Deletion C {s, t})) d) a b) (n : ℤ)
    (hn : 0 ≤ n) (hE : ∀ i, Module.Finite R ((E.page n).X i))
    (hE' : (GradedObject.finrankSupport (E.page n).X).Finite) :
    moebius ℤ C (ht.from s) =
      ∑ᶠ i : ℤ × ℤ, ((i.1 + i.2).negOnePow : ℤ) * finrank R ((E.page n).X i) - 1 :=
  moebius_eq_bigradedEulerChar_page hs ht hst R h n hn hE hE'

/-- **Proposition 16.5** (p. 286) for the spectral sequence of a finite filtration
`∅ = X₋₁ ⊆ ⋯ ⊆ X_b = Δ(C̄)` by subcomplexes: the formula (16.17) holds for all tableaux without
further hypotheses. -/
theorem proposition_16_5_cell_filtration {F : ℤ →o (nerve (Deletion C {s, t})).Subcomplex} {b : ℤ}
    (h₀ : F (-1) = ⊥) (hb : F b = ⊤) (n : ℤ) (hn : 0 ≤ n) :
    moebius ℤ C (ht.from s) = ∑ᶠ i : ℤ × ℤ, ((i.1 + i.2).negOnePow : ℤ) *
      finrank R (((cellFiltration R R F).spectralSequence.page n).X i) - 1 := by
  have := finite_nerve_of_isAcyclicCat (Deletion C {s, t})
  rw [moebius_eq_reducedTrispEulerChar hs ht hst, reducedTrispEulerChar,
    trispEulerChar_nerve_eq_finsum, ← bigradedEulerChar_cellPage (a := 0) R h₀ hb n hn]
  rfl

end Moebius

end CombinatorialAlgebraicTopology
