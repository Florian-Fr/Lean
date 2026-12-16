module

public import TopComb.Nerve.NerveLemma
public import TopComb.Nerve.Connectivity
public import TopComb.Index.Conn
public import TopComb.Index.Sphere

@[expose] public section

/-!
# Connectivity, coindex and the nerve lemmas

The background results of Section 2 of arXiv:2604.01510, from the library:

* `proposition_11` (Proposition 11, Proposition 5.3.2 of Matoušek's *Using the Borsuk–Ulam
  Theorem*): an `(d − 1)`-connected space with an involution has coindex at least `d`;
* `corollary_12` (Corollary 12): an equivariant map from such a space bounds the index of the target
  from below;
* `lemma_13`, `lemma_13_connGE` (Lemma 13, the nerve lemma): a finite simplicial complex covered by
  subcomplexes with contractible nonempty intersections is homotopy equivalent to the nerve of the
  cover, so both have the same connectivity;
* `lemma_14` (Lemma 14, A. Björner's connectivity nerve lemma): if the nerve of a finite cover of a
  finite simplicial complex by subcomplexes is `k`-connected and every nonempty intersection of
  `s` members of the cover is `(k - s + 1)`-connected, the complex is `k`-connected.

Connectivity is lib's `ConnGE X k` (`X` is `k`-connected, with Matoušek's conventions).
-/

noncomputable section
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace SignRank
open TopComb

/-- **Proposition 11** of arXiv:2604.01510 (Proposition 5.3.2 of Matoušek): an
`r`-connected space with an involution, `r = d − 1 ≥ −1`, has coindex at least `r + 1 = d`. -/
theorem proposition_11 {X : Type*} [TopologicalSpace X] {τ : C(X, X)}
    (hτ : Function.Involutive τ) {d : ℕ} (h : ConnGE X ((d : ℤ) - 1)) : CoindexGE τ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x⟩ := (connGE_neg_one_iff (X := X)).mp (by simpa using h)
    exact ConnectedCover.coindex_zero hτ x
  · exact ConnectedCover.coindex hτ (h.connectedBelow hd)

/-- **Corollary 12** of arXiv:2604.01510: if an `r`-connected space `X` with an involution,
`r = d − 1`, maps equivariantly to `Y`, then `ind(Y) ≥ r + 1 = d`. -/
theorem corollary_12 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {τ : C(X, X)}
    (hτ : Function.Involutive τ) {σ : Y → Y} {d : ℕ} (h : ConnGE X ((d : ℤ) - 1))
    (f : C(X, Y)) (hf : ∀ x, f (τ x) = σ (f x)) : ((d : ℝ) : WithTop ℝ) ≤ index σ := by
  obtain ⟨g, hg⟩ := proposition_11 hτ h
  exact CoindexGE.le_index ⟨f.comp g, fun x => by simp [hg, hf]⟩

/-- **Lemma 13** of arXiv:2604.01510 (the nerve lemma): if a finite simplicial complex `K` is
covered by subcomplexes `U i`, `i` in a finite set, all of whose nonempty intersections are
contractible, then `|K|` is homotopy equivalent to the realization of the nerve of the cover. -/
theorem lemma_13 {α ι : Type*} [DecidableEq α] [Finite ι] {K : AbstractSimplicialComplex α}
    {U : ι → PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (hU : ∀ i, (U i).faces.Nonempty)
    (hcontr : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ContractibleSpace (Nerve.Poly (⨅ i ∈ τ, U i))) :
    Nonempty (Realization K ≃ₕ Realization (nerve (fun i => (U i).faces) hU)) :=
  Nerve.nonempty_homotopyEquiv_realization_nerve hK hUK hcover hU hcontr

/-- **Lemma 13** of arXiv:2604.01510, second sentence: under the hypotheses of the nerve lemma,
`|K|` and the realization of the nerve have the same connectivity. -/
theorem lemma_13_connGE {α ι : Type*} [DecidableEq α] [Finite ι]
    {K : AbstractSimplicialComplex α} {U : ι → PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty)
    (hcontr : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ContractibleSpace (Nerve.Poly (⨅ i ∈ τ, U i)))
    (k : ℤ) :
    ConnGE (Realization K) k ↔ ConnGE (Realization (nerve (fun i => (U i).faces) hU)) k := by
  obtain ⟨e⟩ := lemma_13 hK hUK hcover hU hcontr
  exact connGE_congr e

/-- **Lemma 14** of arXiv:2604.01510 (A. Björner's connectivity nerve lemma, cited): let a
finite simplicial complex `K` be covered by subcomplexes `U i`, `i` in a finite set. If the nerve of
the cover is `k`-connected and every nonempty intersection `⋂ i ∈ τ, U i` of `s = |τ|` members of
the cover is `(k - s + 1)`-connected, then `|K|` is `k`-connected. -/
theorem lemma_14 {α ι : Type} [DecidableEq α] [Finite ι] {K : AbstractSimplicialComplex α}
    {U : ι → PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (hU : ∀ i, (U i).faces.Nonempty) {k : ℤ}
    (hN : ConnGE (Realization (nerve (fun i => (U i).faces) hU)) k)
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ConnGE (Nerve.Poly (⨅ i ∈ τ, U i)) (k - τ.card + 1)) :
    ConnGE (Realization K) k :=
  Nerve.connGE_realization_of_nerve hK hUK hcover hU hN hint

end SignRank
