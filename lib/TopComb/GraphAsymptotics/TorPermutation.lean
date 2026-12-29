module

public import TopComb.GraphAsymptotics.LinkCone

/-!
# The order of the vertices in an iterated cone

The homology of an iterated cone does not depend on the order in which the cones are formed, if the
vertices have different ends. For the proof, the source of a map `f : C ⟶ D` of chain complexes is
embedded into the sum of `D` and an acyclic complex. The cokernel `Z` of this embedding is
quasi-isomorphic to the cone of `f`, and a functor that preserves short exact sequences and
quasi-isomorphisms sends `Z` to a complex that is quasi-isomorphic to the cone of the image of `f`.

## Main results

* `TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_cofiber_iso`: the cone at a vertex of the
  cone of a map has the same homology as the cone of the induced map.
* `TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_swap`: the exchange of two vertices.
* `TopComb.GraphAsymptotics.nonempty_coneTor_iso_of_perm`: **the functors `Tor_p` do not depend on
  the order of the vertices.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-- A quasi-isomorphism induces an isomorphism on the homology of the iterated cones. -/
theorem nonempty_homology_iteratedCone_iso_of_quasiIso (l : List (ConeDatum X))
    {C D : ChainComplex (LetterModule X I F) ℕ} (f : C ⟶ D) (hf : QuasiIso f) (p : ℕ) :
    Nonempty (((iteratedCone l).obj C).homology p ≅ ((iteratedCone l).obj D).homology p) :=
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iteratedCone_map l f hf).quasiIsoAt p)
  ⟨asIso (homologyMap ((iteratedCone l).map f) p)⟩

/-- Every map of chain complexes becomes injective after the addition of an acyclic complex to its
target. -/
theorem exists_mono_acyclic {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] (C : ChainComplex 𝒜 ℕ) :
    ∃ (A : ChainComplex 𝒜 ℕ) (i : C ⟶ A), A.Acyclic ∧ Mono i :=
  ⟨_, homotopyCofiber.inr (𝟙 C), acyclic_cone_of_isIso _,
    (homotopyCofiber.coneShortComplex_shortExact (𝟙 C) chainRel).mono_f⟩

/-- **The cone at a vertex of the cone of a map** `f` and the cone of the map that is induced by `f`
on the cones at the vertex have isomorphic homology, also after further cones. -/
theorem nonempty_homology_iteratedCone_cofiber_iso (l : List (ConeDatum X)) (v : ConeDatum X)
    {C D : ChainComplex (LetterModule X I F) ℕ} (f : C ⟶ D) (p : ℕ) :
    Nonempty (((iteratedCone l).obj (homotopyCofiber ((vertexCone v).map f))).homology p ≅
      ((iteratedCone l).obj ((vertexCone v).obj (homotopyCofiber f))).homology p) := by
  obtain ⟨A, i, hA, hi⟩ := exists_mono_acyclic C
  let g : C ⟶ A ⊞ D := biprod.lift i f
  have hg : Mono g := mono_of_mono_fac (biprod.lift_fst i f)
  have hsnd : QuasiIso (biprod.snd : A ⊞ D ⟶ D) :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct A D).shortExact.quasiIso_g_iff.2 hA
  have hS : (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_cokernel g }
  have hT := shortExact_vertexCone v hS
  obtain ⟨e₁⟩ := nonempty_homology_iteratedCone_iso_of_quasiIso l
    (homotopyCofiber.desc _ _ (Homotopy.ofEq (ShortComplex.zero _)))
      (hT.quasiIso_homotopyCofiberDesc chainRel) p
  obtain ⟨e₂⟩ := nonempty_homology_iteratedCone_iso_of_quasiIso l
    (coneMap ((vertexCone v).map g) ((vertexCone v).map f) (𝟙 _) ((vertexCone v).map biprod.snd) (by
      rw [← Functor.map_comp, biprod.lift_snd, Category.id_comp]))
    (quasiIso_coneMap _ inferInstance (quasiIso_vertexCone_map v _ hsnd)) p
  obtain ⟨e₃⟩ := nonempty_homology_iteratedCone_iso_of_quasiIso l _ (quasiIso_vertexCone_map v
    (homotopyCofiber.desc _ _ (Homotopy.ofEq (ShortComplex.zero _)))
      (hS.quasiIso_homotopyCofiberDesc chainRel)) p
  obtain ⟨e₄⟩ := nonempty_homology_iteratedCone_iso_of_quasiIso l _ (quasiIso_vertexCone_map v
    (coneMap g f (𝟙 _) biprod.snd (by rw [biprod.lift_snd, Category.id_comp]))
    (quasiIso_coneMap _ inferInstance hsnd)) p
  exact ⟨e₂.symm ≪≫ e₁ ≪≫ e₃.symm ≪≫ e₄⟩

/-- **The exchange of two vertices** with different ends. -/
theorem nonempty_homology_iteratedCone_swap (l : List (ConeDatum X)) {v w : ConeDatum X}
    (hv : Disjoint v.ends w.ends) (C : ChainComplex (LetterModule X I F) ℕ) (p : ℕ) :
    Nonempty (((iteratedCone l).obj ((vertexCone w).obj ((vertexCone v).obj C))).homology p ≅
      ((iteratedCone l).obj ((vertexCone v).obj ((vertexCone w).obj C))).homology p) := by
  obtain ⟨e₁, e₂, he⟩ := exists_iso_vertexCone hv (natChainMap (vertexMap w) C) (Iso.refl _)
    (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let e : homotopyCofiber ((vertexCone v).map (natChainMap (vertexMap w) C)) ≅
      (vertexCone w).obj ((vertexCone v).obj C) :=
    homotopyCofiber.mapArrowIso _ _ chainRel (Arrow.isoMk e₁ e₂ he.symm)
  obtain ⟨e₃⟩ := nonempty_homology_iteratedCone_cofiber_iso l v (natChainMap (vertexMap w) C) p
  exact ⟨((iteratedCone l ⋙ homologyFunctor _ _ p).mapIso e).symm ≪≫ e₃⟩

/-- The homology of an iterated cone does not depend on the order of the vertices. -/
theorem nonempty_homology_iteratedCone_iso_of_perm {l l' : List (ConeDatum X)} (h : l.Perm l')
    (hl : l.Pairwise fun v w => Disjoint v.ends w.ends) (l₀ : List (ConeDatum X))
    (C : ChainComplex (LetterModule X I F) ℕ) (p : ℕ) :
    Nonempty (((iteratedCone (l₀ ++ l)).obj C).homology p ≅
      ((iteratedCone (l₀ ++ l')).obj C).homology p) := by
  induction h generalizing l₀ with
  | nil => exact ⟨Iso.refl _⟩
  | cons v _ ih =>
    have := ih (List.pairwise_cons.1 hl).2 (l₀ ++ [v])
    simpa only [List.append_assoc, List.singleton_append] using this
  | swap v w l =>
    have h1 := (List.pairwise_cons.1 hl).1 v List.mem_cons_self
    have h2 := nonempty_homology_iteratedCone_swap l₀ h1.symm ((iteratedCone l).obj C) p
    rw [iteratedCone_append, iteratedCone_append]
    exact h2
  | trans h₁ h₂ ih₁ ih₂ =>
    have h1 := hl.perm h₁ fun h => h.symm
    exact ⟨(ih₁ hl l₀).some ≪≫ (ih₂ h1 l₀).some⟩

/-- **The functors `Tor_p` do not depend on the order of the vertices**, if these have different
ends. -/
theorem nonempty_coneTor_iso_of_perm {l l' : List (ConeDatum X)} (h : l.Perm l')
    (hl : l.Pairwise fun v w => Disjoint v.ends w.ends) (M : LetterModule X I F) (p : ℕ) :
    Nonempty ((coneTor l p).obj M ≅ (coneTor l' p).obj M) :=
  nonempty_homology_iteratedCone_iso_of_perm h hl [] ((ChainComplex.single₀ _).obj M) p

end TopComb.GraphAsymptotics
