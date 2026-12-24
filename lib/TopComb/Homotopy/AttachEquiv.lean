module

public import TauCeti.Topology.Homotopy.Extension.Pushout

@[expose] public section

/-!
# Maps between attachments that are homotopy equivalences

Let `i : B ⟶ Y` be an embedding whose image has the homotopy extension property, and let `P` be the
space obtained from `Z` by attaching `Y` along a map `a : B ⟶ Z`, that is a pushout of `i` and `a`.

* `TopComb.exists_homotopyEquiv_of_homotopy_inl`: a map `φ : Z ∪_{a₀} Y ⟶ Z ∪_{a₁} Y` that is the
  identity on `Z` is a homotopy equivalence if on `Y` it is homotopic to the canonical map, through
  a homotopy that over `B` runs along a homotopy of the attaching maps inside `Z`.
* `TopComb.exists_homotopyEquiv_attach`: more generally, let `φ : Z ∪_a Y ⟶ Z' ∪_{a'} Y` restrict to
  a homotopy equivalence `Z ⟶ Z'` and let it on `Y` be homotopic to the canonical map, through a
  homotopy that over `B` stays in `Z'`. Then `φ` is a homotopy equivalence.
* `TopComb.exists_homotopyEquiv_attach_of_homotopic`: for a homotopy equivalence `e : Z ⟶ Z'` and an
  attaching map `a'` homotopic to `e ∘ a`, there is a homotopy equivalence
  `Z ∪_a Y ⟶ Z' ∪_{a'} Y` that extends `e`.

The existence of an equivalence is `CategoryTheory.IsPushout.exists_homotopicRel_id_of_homotopy` and
`CategoryTheory.IsPushout.exists_homotopic_id_of_homotopic_id`; the first two statements recognize a
given map. See A. Hatcher, *Algebraic Topology*, Proposition 0.18.
-/

noncomputable section

open Set Topology unitInterval ContinuousMap TauCeti CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace TopComb

universe u

variable {B Y Z P : TopCat.{u}} {i : B ⟶ Y}

section Same

variable {a₀ a₁ : B ⟶ Z} {P₀ P₁ : TopCat.{u}} {j₀ : Y ⟶ P₀} {k₀ : Z ⟶ P₀} {j₁ : Y ⟶ P₁}
  {k₁ : Z ⟶ P₁}

private theorem id_homotopic_comp (h₀ : IsPushout i a₀ j₀ k₀)
    (hA : HasHomotopyExtensionProperty (range i)) {K : a₀.hom.Homotopy a₁.hom}
    {φ : P₀ ⟶ P₁} {ψ : P₁ ⟶ P₀} (hφ : k₀ ≫ φ = k₁) (hψ : k₁ ≫ ψ = k₀)
    (G : j₁.hom.Homotopy (j₀ ≫ φ).hom) (G' : j₀.hom.Homotopy (j₁ ≫ ψ).hom)
    (hG : ∀ t b, G (t, i b) = k₁ (K (σ t, b))) (hG' : ∀ t b, G' (t, i b) = k₀ (K (t, b))) :
    (ContinuousMap.id P₀).Homotopic (φ ≫ ψ).hom := by
  refine (h₀.homotopicRel_of_homotopicRel_comp_inl (fun z => ?_) ?_).homotopic
  · have : k₀ ≫ φ ≫ ψ = k₀ := by rw [reassoc_of% hφ, hψ]
    simpa using (ConcreteCategory.congr_hom this z).symm
  let F₁ : j₀.hom.Homotopy (ψ.hom.comp j₁.hom) := G'
  let F₂ : (ψ.hom.comp j₁.hom).Homotopy (ψ.hom.comp (j₀ ≫ φ).hom) :=
    (Homotopy.refl ψ.hom).comp G
  have := hA.homotopicRel_of_retracing F₁ F₂ fun t y hy => by
    obtain ⟨b, rfl⟩ := hy
    simp only [F₁, F₂, Homotopy.comp_apply, Homotopy.refl_apply, hG, hG']
    rw [← ConcreteCategory.comp_apply, hψ]
  simpa using this

/-- Let `P₀` and `P₁` be obtained from `Z` by attaching `Y` along homotopic maps `a₀` and `a₁`, and
let `φ : P₀ ⟶ P₁` be the identity on `Z` and on `Y` homotopic to the canonical map `j₁`, through a
homotopy that over `B` runs backwards along the homotopy `K` from `a₀` to `a₁`. Then `φ` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_of_homotopy_inl (h₀ : IsPushout i a₀ j₀ k₀)
    (h₁ : IsPushout i a₁ j₁ k₁) (hi : IsEmbedding i)
    (hA : HasHomotopyExtensionProperty (range i)) (K : a₀.hom.Homotopy a₁.hom)
    {φ : P₀ ⟶ P₁} (hφ : k₀ ≫ φ = k₁) (G : j₁.hom.Homotopy (j₀ ≫ φ).hom)
    (hG : ∀ t b, G (t, i b) = k₁ (K (σ t, b))) : ∃ E : P₀ ≃ₕ P₁, E.toFun = φ.hom := by
  obtain ⟨ψ, G', hψ, hG'⟩ := h₁.exists_homotopy_inl_comp h₀ hi hA K.symm
  refine ⟨⟨φ.hom, ψ.hom, ?_, ?_⟩, rfl⟩
  · exact (id_homotopic_comp h₀ hA hφ hψ G G' hG fun t b => by simpa using hG' t b).symm
  · exact (id_homotopic_comp h₁ hA (K := K.symm) hψ hφ G' G hG'
      (fun t b => by simpa using hG t b)).symm

end Same

variable {Z' P' : TopCat.{u}} {a : B ⟶ Z} {j : Y ⟶ P} {k : Z ⟶ P} {a' : B ⟶ Z'} {j' : Y ⟶ P'}
  {k' : Z' ⟶ P'}

/-- **Recognition of homotopy equivalences between attachments.** Let `P` be obtained from `Z` by
attaching `Y` along `a`, and `P'` from `Z'` by attaching `Y` along `a'`. Let `φ : P ⟶ P'` restrict
to a homotopy equivalence `e : Z ⟶ Z'`, and let `G` be a homotopy from the canonical map `j'` to the
restriction of `φ` to `Y` which over `B` is given by a homotopy `K` in `Z'`. Then `φ` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_attach (h : IsPushout i a j k) (h' : IsPushout i a' j' k')
    (hi : IsEmbedding i) (hA : HasHomotopyExtensionProperty (range i)) (e : Z ≃ₕ Z') {φ : P ⟶ P'}
    (hφ : k ≫ φ = TopCat.ofHom e.toFun ≫ k') (G : j'.hom.Homotopy (j ≫ φ).hom)
    (K : a'.hom.Homotopy (a ≫ TopCat.ofHom e.toFun).hom)
    (hG : ∀ t b, G (t, i b) = k' (K (t, b))) : ∃ E : P ≃ₕ P', E.toFun = φ.hom := by
  -- Attach `Y` to `Z'` along `e ∘ a`; the map `φ` factors through this space.
  have h'' := IsPushout.of_hasPushout i (a ≫ TopCat.ofHom e.toFun)
  let F : P ⟶ pushout i (a ≫ TopCat.ofHom e.toFun) :=
    h.desc (pushout.inl _ _) (TopCat.ofHom e.toFun ≫ pushout.inr _ _) (by
      simpa [Category.assoc] using h''.w)
  have w : i ≫ j ≫ φ = (a ≫ TopCat.ofHom e.toFun) ≫ k' := by
    rw [h.w_assoc, hφ, Category.assoc]
  let κ : pushout i (a ≫ TopCat.ofHom e.toFun) ⟶ P' := h''.desc (j ≫ φ) k' w
  have hFκ : F ≫ κ = φ := h.hom_ext (by simp [F, κ]) (by simp [F, κ, hφ])
  obtain ⟨F', -, hF₁, hF₂⟩ := h.exists_homotopic_id_of_homotopic_id h'' hi hA rfl
    (g := TopCat.ofHom e.invFun) (by simpa using e.left_inv) (by simpa using e.right_inv)
    (h.inl_desc _ _ _) (h.inr_desc _ _ _) (F := F)
  obtain ⟨E₂, hE₂⟩ := exists_homotopyEquiv_of_homotopy_inl h'' h' hi hA K.symm (φ := κ)
    (h''.inr_desc _ _ _) (G.cast rfl (by rw [h''.inl_desc])) fun t b => by simpa using hG t b
  let E₁ : P ≃ₕ (pushout i (a ≫ TopCat.ofHom e.toFun) : TopCat) :=
    ⟨F.hom, F'.hom, by simpa using hF₁, by simpa using hF₂⟩
  refine ⟨E₁.trans E₂, ?_⟩
  rw [← hFκ, TopCat.hom_comp, ← hE₂]
  rfl

/-- **Attaching along homotopic maps.** Let `P` be obtained from `Z` by attaching `Y` along `a`, and
`P'` from `Z'` by attaching `Y` along `a'`. If `e : Z ⟶ Z'` is a homotopy equivalence and `a'` is
homotopic to `e ∘ a`, then there is a homotopy equivalence `P ⟶ P'` that extends `e`. -/
theorem exists_homotopyEquiv_attach_of_homotopic (h : IsPushout i a j k) (h' : IsPushout i a' j' k')
    (hi : IsEmbedding i) (hA : HasHomotopyExtensionProperty (range i)) (e : Z ≃ₕ Z')
    (ha : (e.toFun.comp a.hom).Homotopic a'.hom) :
    ∃ E : P ≃ₕ P', ∀ z, E (k z) = k' (e z) := by
  obtain ⟨K⟩ := ha
  have h'' := IsPushout.of_hasPushout i (a ≫ TopCat.ofHom e.toFun)
  obtain ⟨χ, G, hχ, hG⟩ := h''.exists_homotopy_inl_comp h' hi hA (K.cast (by simp) rfl)
  let F : P ⟶ pushout i (a ≫ TopCat.ofHom e.toFun) :=
    h.desc (pushout.inl _ _) (TopCat.ofHom e.toFun ≫ pushout.inr _ _) (by
      simpa [Category.assoc] using h''.w)
  have hF : k ≫ F ≫ χ = TopCat.ofHom e.toFun ≫ k' := by simp [F, hχ]
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_attach h h' hi hA e (φ := F ≫ χ) hF
    (G.cast rfl (by simp [F])) (K.symm.cast rfl (by simp)) fun t b => by simpa using hG t b
  exact ⟨E, fun z => (DFunLike.congr_fun hE (k z)).trans (ConcreteCategory.congr_hom hF z)⟩

end TopComb
