module

public import TopComb.SpectralSequence.Embedding
public import TopComb.SpectralSequence.Naturality

/-!
# Maps of filtered complexes with degrees in `ℕ` and of filtered chain complexes

Let `L` and `L'` be complexes of modules whose shape embeds into the cochain complexes with degrees
in `ℤ`, with filtrations by submodules `F^p L_i` and `F'^p L'_i`. A chain map `g : L → L'` with
`g(F^p L_i) ⊆ F'^p L'_i` induces a map of filtered complexes on the extensions by zero
(`TopComb.CochainFiltration.isMap_extendMap`), hence a morphism of spectral sequences
`TopComb.CochainFiltration.spectralSequenceMap`. If this is an isomorphism on some page and the
filtrations are finite, then `g` induces isomorphisms of the homology
(`TopComb.CochainFiltration.bijective_homologyMap_of_embedding`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module

universe v

namespace TopComb.CochainFiltration

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (e : c.Embedding (ComplexShape.up ℤ)) {L L' : HomologicalComplex (ModuleCat.{v} R) c}

/-- The extension of a chain map by zero, on elements. -/
theorem extendMap_extendEquiv (g : L ⟶ L') {i : ι} {n : ℤ} (h : e.f i = n) (x : L.X i) :
    (extendMap g e).f n (extendEquiv e L h x) = extendEquiv e L' h (g.f i x) := by
  rw [extendMap_f g e h]
  exact congrArg (fun u ↦ extendEquiv e L' h (g.f i u)) ((extendEquiv e L h).symm_apply_apply x)

variable {e} {S : ℤ → ∀ i, Submodule R (L.X i)} {hS : ∀ {p q : ℤ}, p ≤ q → ∀ i, S q i ≤ S p i}
  {hd : ∀ p i j (x : L.X i), x ∈ S p i → L.d i j x ∈ S p j}
  {S' : ℤ → ∀ i, Submodule R (L'.X i)} {hS' : ∀ {p q : ℤ}, p ≤ q → ∀ i, S' q i ≤ S' p i}
  {hd' : ∀ p i j (x : L'.X i), x ∈ S' p i → L'.d i j x ∈ S' p j} {g : L ⟶ L'}

/-- A chain map `g` with `g(F^p L_i) ⊆ F'^p L'_i` induces a map of the filtered extensions by
zero. -/
theorem isMap_extendMap (hg : ∀ p i (x : L.X i), x ∈ S p i → g.f i x ∈ S' p i) :
    IsMap (ofEmbedding (e := e) S hS hd) (ofEmbedding (e := e) S' hS' hd') (extendMap g e) := by
  intro p n x hx
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    obtain ⟨x, rfl⟩ := (extendEquiv e L hi).surjective x
    rw [extendMap_extendEquiv, extendEquiv_mem_ofEmbedding]
    exact hg p i x ((extendEquiv_mem_ofEmbedding S hS hd hi x).1 hx)
  · have := subsingleton_extend_X e L' fun j hj ↦ hn ⟨j, hj⟩
    rw [Subsingleton.elim ((extendMap g e).f n x) 0]
    exact zero_mem _

/-- **Isomorphisms of the homology.** Let `g : L → L'` be a chain map that respects filtrations of
the extensions by zero, for filtrations with `F^a = L`, `F'^a = L'` and
`F^{b+1} = F'^{b+1} = 0`. If the map of spectral sequences is bijective on all entries of some page,
then `g` induces bijections `H_i(L) → H_i(L')` for all `i`. -/
theorem bijective_homologyMap_of_embedding
    (hg : IsMap (ofEmbedding (e := e) S hS hd) (ofEmbedding (e := e) S' hS' hd') (extendMap g e))
    {a b : ℤ} (h : (ofEmbedding (e := e) S hS hd).IsFiniteBetween a b)
    (h' : (ofEmbedding (e := e) S' hS' hd').IsFiniteBetween a b) (r : ℤ) (hr : 0 ≤ r)
    (hb : ∀ i, Function.Bijective (((spectralSequenceMap hg).hom r hr).f i)) (i : ι) :
    Function.Bijective (homologyMap g i) := by
  have key := IsMap.bijective_homologyMap _ h h' r hr hb (e.f i)
  have h₁ := (ConcreteCategory.isIso_iff_bijective _).2 key
  have h₂ := extendHomologyIso_hom_naturality g e (rfl : e.f i = e.f i)
  refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
  rw [← (Iso.inv_comp_eq _).2 h₂]
  infer_instance

end TopComb.CochainFiltration
