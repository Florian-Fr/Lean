module

public import TopComb.GraphAsymptotics.ConeTor
public import TopComb.GraphAsymptotics.VertexSwap

/-!
# The cone for a vertex with an injective vertex map

If the vertex map of `w` on a letter module `M` is injective with cokernel `N`, then the cone for
`w` can be formed first, in any iterated cone in which the ends of `w` are not ends of the vertices
that come before: the homology of the iterated cone of `M` is the homology of the iterated cone of
`N` for the list without `w`.

## Main results

* `TopComb.GraphAsymptotics.NatCommute.natConeIso_naturality`: the isomorphism between
  `cone ∘ R` and `R ∘ cone` is natural in the functor `R`.
* `TopComb.GraphAsymptotics.exists_iso_iteratedCone`: the vertex map of `w` on an iterated cone of
  `C` is isomorphic to the iterated cone of the vertex map of `w` on `C`.
* `TopComb.GraphAsymptotics.nonempty_coneTor_iso`: **the removal of a vertex with an injective
  vertex map.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex homotopyCofiber

universe v u

namespace TopComb.GraphAsymptotics

/-! ### Naturality in the functor -/

namespace NatCommute

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {T U : 𝒜 ⥤ 𝒜} {φ : T ⟶ U} {P Q : 𝒜 ⥤ 𝒜}
  [T.Additive] [U.Additive] [P.Additive] [Q.Additive] (h : NatCommute φ P) (h' : NatCommute φ Q)
  (C : ChainComplex 𝒜 ℕ)

omit [Abelian 𝒜] in
private theorem comp_comp_eq {K L L' N K' H Q' : 𝒜} {x : K ⟶ L} {a : L ⟶ L'} {t : K ⟶ K'}
    {x' : K' ⟶ L'} {b : L' ⟶ N} {s' : K' ⟶ H} {q : H ⟶ N} {s : K ⟶ Q'} {r : Q' ⟶ H} {P' : 𝒜}
    {p : Q' ⟶ P'} {r' : P' ⟶ N} {b' : L ⟶ P'} (h₁ : x ≫ a = t ≫ x') (h₂ : x' ≫ b = s' ≫ q)
    (h₃ : t ≫ s' = s ≫ r) (h₄ : r ≫ q = p ≫ r') (h₅ : x ≫ b' = s ≫ p) :
    x ≫ a ≫ b = x ≫ b' ≫ r' := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, h₄, reassoc_of% h₅]

theorem inlX_natConeIso_hom (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    inlX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) i j hij ≫ (h.natConeIso C).hom.f j =
      h.source.hom.app (C.X i) ≫ P.map (inlX (natChainMap φ C) i j hij) := by
  have h1 := inlX_mapHomologicalComplexObjXIso_inv (natChainMap φ C) P i j hij
  change inlX _ i j hij ≫ (coneMap _ _ _ _ _).f j ≫ (mapHomologicalComplexObjXIso _ P j).inv = _
  rw [← h1]
  simp

theorem inrX_natConeIso_hom (i : ℕ) :
    inrX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) i ≫ (h.natConeIso C).hom.f i =
      h.target.hom.app (C.X i) ≫ P.map (inrX (natChainMap φ C) i) := by
  have h1 := inrX_mapHomologicalComplexObjXIso_inv (natChainMap φ C) P i
  change inrX _ i ≫ (coneMap _ _ _ _ _).f i ≫ (mapHomologicalComplexObjXIso _ P i).inv = _
  rw [← h1]
  simp

/-- **Naturality in the functor**: the isomorphism between `cone ∘ R` and `R ∘ cone` is natural for
natural transformations that are compatible with the commutation isomorphisms. -/
theorem natConeIso_naturality (θ : P ⟶ Q)
    (hT : ∀ M, T.map (θ.app M) ≫ h'.source.hom.app M = h.source.hom.app M ≫ θ.app (T.obj M))
    (hU : ∀ M, U.map (θ.app M) ≫ h'.target.hom.app M = h.target.hom.app M ≫ θ.app (U.obj M)) :
    (natCone φ).map (natChainMap θ C) ≫ (h'.natConeIso C).hom =
      (h.natConeIso C).hom ≫ natChainMap θ ((natCone φ).obj C) := by
  ext j
  have h2 : inrX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) j ≫
      ((natCone φ).map (natChainMap θ C) ≫ (h'.natConeIso C).hom).f j =
      inrX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) j ≫
        ((h.natConeIso C).hom ≫ natChainMap θ ((natCone φ).obj C)).f j := by
    have e : inrX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) j ≫
      ((natCone φ).map (natChainMap θ C)).f j = U.map (θ.app (C.X j)) ≫
        inrX (natChainMap φ ((Q.mapHomologicalComplex _).obj C)) j := by
      change _ ≫ (coneMap _ _ _ _ _).f j = _
      simp
    exact comp_comp_eq e (h'.inrX_natConeIso_hom C j) (hU _) (θ.naturality _).symm
      (h.inrX_natConeIso_hom C j)
  by_cases hj : (ComplexShape.down ℕ).Rel j ((ComplexShape.down ℕ).next j)
  · refine ext_from_X _ _ j hj ?_ h2
    have e : inlX (natChainMap φ ((P.mapHomologicalComplex _).obj C)) _ j hj ≫
      ((natCone φ).map (natChainMap θ C)).f j = T.map (θ.app (C.X _)) ≫
        inlX (natChainMap φ ((Q.mapHomologicalComplex _).obj C)) _ j hj := by
      change _ ≫ (coneMap _ _ _ _ _).f j = _
      simp
    exact comp_comp_eq e (h'.inlX_natConeIso_hom C _ j hj) (hT _) (θ.naturality _).symm
      (h.inlX_natConeIso_hom C _ j hj)
  · exact ext_from_X' _ j hj h2
end NatCommute

/-! ### The vertex map on an iterated cone -/

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F] {w : ConeDatum X}

theorem vertexCone_map_natChainMap {v : ConeDatum X} (hv : Disjoint v.ends w.ends)
    (C : ChainComplex (LetterModule X I F) ℕ) :
    (vertexCone v).map (natChainMap (vertexMap w) C) ≫ ((killCommute hv).natConeIso C).hom =
      ((sourceCommute hv).natConeIso C).hom ≫ natChainMap (vertexMap w) ((vertexCone v).obj C) :=
  NatCommute.natConeIso_naturality (φ := vertexMap v) (P := vertexSource w) (Q := killEnds w.ends)
    (sourceCommute hv) (killCommute hv) C (vertexMap w) (map_vertexMap_killSourceIso hv)
    (map_vertexMap_killCommIso hv)

theorem exists_iso_vertexCone {v : ConeDatum X} (hv : Disjoint v.ends w.ends)
    {C D E : ChainComplex (LetterModule X I F) ℕ} (f : C ⟶ D)
    (e₁ : C ≅ ((vertexSource w).mapHomologicalComplex _).obj E)
    (e₂ : D ≅ ((killEnds w.ends).mapHomologicalComplex _).obj E)
    (he : f ≫ e₂.hom = e₁.hom ≫ natChainMap (vertexMap w) E) :
    ∃ (e₁ : (vertexCone v).obj C ≅
        ((vertexSource w).mapHomologicalComplex _).obj ((vertexCone v).obj E))
      (e₂ : (vertexCone v).obj D ≅
        ((killEnds w.ends).mapHomologicalComplex _).obj ((vertexCone v).obj E)),
      (vertexCone v).map f ≫ e₂.hom =
        e₁.hom ≫ natChainMap (vertexMap w) ((vertexCone v).obj E) := by
  refine ⟨(vertexCone v).mapIso e₁ ≪≫ (sourceCommute hv).natConeIso E,
    (vertexCone v).mapIso e₂ ≪≫ (killCommute hv).natConeIso E, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Category.assoc,
    ← vertexCone_map_natChainMap, ← Functor.map_comp_assoc, he, Functor.map_comp_assoc]

/-- **The vertex map of `w` on an iterated cone** of `C` for vertices with other ends is isomorphic
to the iterated cone of the vertex map of `w` on `C`. -/
theorem exists_iso_iteratedCone (l : List (ConeDatum X)) (hl : ∀ v ∈ l, Disjoint v.ends w.ends)
    (C : ChainComplex (LetterModule X I F) ℕ) :
    ∃ (e₁ : (iteratedCone l).obj (((vertexSource w).mapHomologicalComplex _).obj C) ≅
        ((vertexSource w).mapHomologicalComplex _).obj ((iteratedCone l).obj C))
      (e₂ : (iteratedCone l).obj (((killEnds w.ends).mapHomologicalComplex _).obj C) ≅
        ((killEnds w.ends).mapHomologicalComplex _).obj ((iteratedCone l).obj C)),
      (iteratedCone l).map (natChainMap (vertexMap w) C) ≫ e₂.hom =
        e₁.hom ≫ natChainMap (vertexMap w) ((iteratedCone l).obj C) := by
  induction l with
  | nil => exact ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | cons v l ih =>
    obtain ⟨e₁, e₂, he⟩ := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
    exact exists_iso_vertexCone (hl v List.mem_cons_self) _ _ _ he

/-! ### The removal of a vertex -/

variable {M N : LetterModule X I F}

/-- The map of the complex `M` in degree zero to the complex `N` in degree zero. -/
def singleKillMap (g : (killEnds w.ends).obj M ⟶ N) :
    ((killEnds w.ends).mapHomologicalComplex _).obj ((ChainComplex.single₀ _).obj M) ⟶
      (ChainComplex.single₀ _).obj N :=
  (singleMapHomologicalComplex (killEnds w.ends) (.down ℕ) 0).hom.app M ≫
    (ChainComplex.single₀ _).map g

variable {g : (killEnds w.ends).obj M ⟶ N} {hg : (vertexMap w).app M ≫ g = 0}

theorem natChainMap_singleKillMap (hg : (vertexMap w).app M ≫ g = 0) :
    natChainMap (vertexMap w) ((ChainComplex.single₀ _).obj M) ≫ singleKillMap g = 0 := by
  have h := natTransMapHomologicalComplex_app_single_obj (c := .down ℕ) (vertexMap w) 0 M
  refine (congrArg (· ≫ singleKillMap g) h).trans ?_
  simp [singleKillMap, ← Functor.map_comp, hg]

/-- A short exact sequence for the vertex map, as a sequence of chain complexes in degree zero. -/
theorem shortExact_singleKillMap (hS : (ShortComplex.mk _ g hg).ShortExact) :
    (ShortComplex.mk _ _ (natChainMap_singleKillMap hg)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (hS.map_of_exact (ChainComplex.single₀ _))
  refine Iso.symm (ShortComplex.isoMk
    ((singleMapHomologicalComplex (vertexSource w) (ComplexShape.down ℕ) 0).app M)
    ((singleMapHomologicalComplex (killEnds w.ends) (ComplexShape.down ℕ) 0).app M)
    (Iso.refl ((ChainComplex.single₀ _).obj N)) ?_ ?_)
  · have h := natTransMapHomologicalComplex_app_single_obj (c := .down ℕ) (vertexMap w) 0 M
    refine Eq.trans ?_ (congrArg (· ≫ _) h).symm
    simp
  · exact (Category.comp_id _).symm

/-- **The removal of a vertex with an injective vertex map.** Let `N` be the cokernel of the vertex
map of `w` on `M`, and let this map be injective. If the ends of `w` are not ends of the vertices in
`l₂`, then the homology of the iterated cone of `M` for the list `l₁ ++ w :: l₂` is the homology of
the iterated cone of `N` for the list `l₁ ++ l₂`. -/
theorem nonempty_coneTor_iso (hS : (ShortComplex.mk _ g hg).ShortExact)
    (l₁ : List (ConeDatum X)) {l₂ : List (ConeDatum X)} (hl : ∀ v ∈ l₂, Disjoint v.ends w.ends)
    (p : ℕ) : Nonempty ((coneTor (l₁ ++ w :: l₂) p).obj M ≅ (coneTor (l₁ ++ l₂) p).obj N) := by
  obtain ⟨e₁, e₂, he⟩ := exists_iso_iteratedCone l₂ hl ((ChainComplex.single₀ _).obj M)
  let S := (ShortComplex.mk _ _ (natChainMap_singleKillMap hg)).map (iteratedCone l₂)
  have h : S.ShortExact := shortExact_iteratedCone l₂ (shortExact_singleKillMap hS)
  let e : homotopyCofiber S.f ≅
      (vertexCone w).obj ((iteratedCone l₂).obj ((ChainComplex.single₀ _).obj M)) :=
    mapArrowIso S.f _ chainRel (Arrow.isoMk e₁ e₂ he.symm)
  let d : homotopyCofiber S.f ⟶ (iteratedCone l₂).obj ((ChainComplex.single₀ _).obj N) :=
    homotopyCofiber.desc S.f S.g (Homotopy.ofEq S.zero)
  have hd : QuasiIso d := h.quasiIso_homotopyCofiberDesc chainRel
  have hf := quasiIso_iteratedCone_map l₁ (e.inv ≫ d) inferInstance
  change Nonempty (((iteratedCone (l₁ ++ w :: l₂)).obj _).homology p ≅
    ((iteratedCone (l₁ ++ l₂)).obj _).homology p)
  rw [iteratedCone_append, iteratedCone_append]
  exact ⟨@asIso _ _ _ _ (homologyMap ((iteratedCone l₁).map (e.inv ≫ d)) p)
    ((quasiIsoAt_iff_isIso_homologyMap _ _).1 (hf.quasiIsoAt p))⟩

end TopComb.GraphAsymptotics
