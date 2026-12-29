module

public import TopComb.KneserProducts.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The Poljak–Rödl function

The Poljak–Rödl function `poljakRodl n` is the least chromatic number of the categorical product
`G × H` of two finite graphs `G`, `H` of chromatic number at least `n`. The conjecture of Hedetniemi
says `poljakRodl n = n` for all `n`, and its weak form says that the function is unbounded.

* `TopComb.WeakHedetniemi.poljakRodl_mem`: the minimum is attained;
* `TopComb.WeakHedetniemi.poljakRodl_le_chromaticNumber`: it is a lower bound for the finite graphs
  of all universes;
* `TopComb.WeakHedetniemi.poljakRodl_le_self`, `TopComb.WeakHedetniemi.poljakRodl_mono`: the
  function is monotone and at most `n`;
* `TopComb.WeakHedetniemi.exists_finite_subgraph_not_colorable`: a graph without a proper coloring
  with `n` colors has a finite subgraph without such a coloring (N. G. de Bruijn, P. Erdős).

## References

* S. Poljak, V. Rödl, *On the arc-chromatic number of a digraph*, J. Combin. Theory Ser. B 31
  (1981), 190–198.
-/

@[expose] public section

open SimpleGraph TopComb.KneserProducts

namespace TopComb.WeakHedetniemi

/-- The chromatic numbers of the products of two finite graphs of chromatic number at least `n`. -/
def productChromaticNumbers (n : ℕ) : Set ℕ :=
  {c | ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
    n ≤ G.chromaticNumber ∧ n ≤ H.chromaticNumber ∧ (tensor G H).chromaticNumber = c}

/-- The Poljak–Rödl function: the minimum of the chromatic numbers of the products `G × H` of finite
graphs `G`, `H` of chromatic number at least `n`. The set is not empty
(`productChromaticNumbers_nonempty`), so the infimum is a minimum (`poljakRodl_mem`). -/
noncomputable def poljakRodl (n : ℕ) : ℕ := sInf (productChromaticNumbers n)

/-- A homomorphism of products from homomorphisms of the factors. -/
def tensorMap {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (f : G →g G') (g : H →g H') : tensor G H →g tensor G' H' where
  toFun := Prod.map f g
  map_rel' h := ⟨f.map_rel h.1, g.map_rel h.2⟩

/-- The product of two complete graphs with `n` vertices has chromatic number at most `n`. -/
theorem exists_mem_productChromaticNumbers_le (n : ℕ) :
    ∃ c ∈ productChromaticNumbers n, c ≤ n := by
  have h : (⊤ : SimpleGraph (Fin n)).chromaticNumber = n := by
    rw [chromaticNumber_top, Fintype.card_fin]
  have h1 := tensor_upper (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin n))
  rw [h, min_self] at h1
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (h1.trans_lt (ENat.natCast_lt_top n)).ne
  exact ⟨c, ⟨Fin n, Fin n, inferInstance, inferInstance, ⊤, ⊤, h.ge, h.ge, hc.symm⟩, by
    rw [← hc] at h1; exact_mod_cast h1⟩

theorem productChromaticNumbers_nonempty (n : ℕ) : (productChromaticNumbers n).Nonempty :=
  (exists_mem_productChromaticNumbers_le n).imp fun _ h => h.1

/-- The minimum in the definition of the Poljak–Rödl function is attained. -/
theorem poljakRodl_mem (n : ℕ) : poljakRodl n ∈ productChromaticNumbers n :=
  Nat.sInf_mem (productChromaticNumbers_nonempty n)

theorem poljakRodl_le_self (n : ℕ) : poljakRodl n ≤ n := by
  obtain ⟨c, hc, h⟩ := exists_mem_productChromaticNumbers_le n
  exact (Nat.sInf_le hc).trans h

/-- The Poljak–Rödl function is monotone. -/
theorem poljakRodl_mono : Monotone poljakRodl := by
  intro m n hmn
  obtain ⟨V, W, hV, hW, G, H, hG, hH, h⟩ := poljakRodl_mem n
  have h1 : (m : ℕ∞) ≤ n := by exact_mod_cast hmn
  exact Nat.sInf_le ⟨V, W, hV, hW, G, H, h1.trans hG, h1.trans hH, h⟩

/-- The Poljak–Rödl function is a lower bound for the finite graphs of all universes. -/
theorem poljakRodl_le_chromaticNumber {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} (hG : n ≤ G.chromaticNumber) (hH : n ≤ H.chromaticNumber) :
    poljakRodl n ≤ (tensor G H).chromaticNumber := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨l, ⟨e'⟩⟩ := Finite.exists_equiv_fin W
  let f : G.comap e.symm ≃g G := Iso.comap e.symm G
  let f' : H.comap e'.symm ≃g H := Iso.comap e'.symm H
  by_cases ht : (tensor G H).chromaticNumber = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 ht
  rw [← hc]
  exact_mod_cast Nat.sInf_le (show c ∈ productChromaticNumbers n from
    ⟨Fin k, Fin l, inferInstance, inferInstance, _, _,
      hG.trans (chromaticNumber_mono_of_hom f.symm.toHom),
      hH.trans (chromaticNumber_mono_of_hom f'.symm.toHom), by
        rw [hc]
        exact le_antisymm (chromaticNumber_mono_of_hom (tensorMap f.toHom f'.toHom))
          (chromaticNumber_mono_of_hom (tensorMap f.symm.toHom f'.symm.toHom))⟩)

/-- The theorem of de Bruijn and Erdős: a graph without a proper coloring with `n` colors has a
finite subgraph without such a coloring. -/
theorem exists_finite_subgraph_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h : ¬ G.Colorable n) : ∃ K : G.Subgraph, K.verts.Finite ∧ ¬ K.coe.Colorable n := by
  by_contra! hc
  exact h (nonempty_hom_of_forall_finite_subgraph_hom fun K hK => (hc K hK).some)

/-- Finite graphs from infinite graphs: if two graphs have no proper coloring with `n` colors and
their product has one with `k` colors, then there are finite graphs with these properties. -/
theorem exists_finite_of_not_colorable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {n k : ℕ} (hG : ¬ G.Colorable n) (hH : ¬ H.Colorable n) (hk : (tensor G H).Colorable k) :
    ∃ (V' W' : Type) (_ : Finite V') (_ : Finite W') (G' : SimpleGraph V') (H' : SimpleGraph W'),
      n < G'.chromaticNumber ∧ n < H'.chromaticNumber ∧ (tensor G' H').Colorable k := by
  obtain ⟨K, hK, hKn⟩ := exists_finite_subgraph_not_colorable hG
  obtain ⟨L, hL, hLn⟩ := exists_finite_subgraph_not_colorable hH
  refine ⟨K.verts, L.verts, hK, hL, K.coe, L.coe, ?_, ?_, ?_⟩
  · exact not_le.1 fun h => hKn (chromaticNumber_le_iff_colorable.1 h)
  · exact not_le.1 fun h => hLn (chromaticNumber_le_iff_colorable.1 h)
  · exact hk.of_hom (tensorMap K.hom L.hom)

end TopComb.WeakHedetniemi
