module

public import TopComb.AdditiveInvariant.ProjectiveInjectivity.ConeExtension

/-!
# The boundary homomorphism of a mapping cone

For a pointed `G`-map `f : X → Y` and an equivariant homology theory `h` the reduced groups have the
boundary homomorphism `d_f : h̃_{q+1}(C(f)) → h̃_q(X)` of the exact sequence of the mapping cone.
The library contains its existence; here it is a definition, so that one can state its naturality.

* `TopComb.PointedGSpace.coneBoundary h f`: the boundary homomorphism, with
  `TopComb.PointedGSpace.exact_map_coneBoundary`, `TopComb.PointedGSpace.exact_coneBoundary_map`.
* `TopComb.PointedGSpace.coneBoundary_naturality`: the naturality for maps of mapping cones.
* `TopComb.PointedGSpace.suspEquiv`: the suspension isomorphism `h̃_{q+1}(ΣX) ≅ h̃_q(X)`, and its
  naturality `TopComb.PointedGSpace.suspEquiv_map`.
* `TopComb.PointedGSpace.collapse f : C(f) → ΣX` and `TopComb.PointedGSpace.suspEquiv_collapse`: the
  boundary homomorphism is the map of the collapse followed by the suspension isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

attribute [local instance] continuousSMul_cone

/-- The reduced group `h̃_q(X) = h_q(X, *)` of a homology theory. -/
abbrev red (h : GHomologyTheory.{0} G) (q : ℤ) (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    AddCommGrpCat.{0} := (h.h q).obj (⟨X, ptSub X⟩ : GTopPair G)

variable (h : GHomologyTheory.{0} G) {X Y X' Y' Z : PointedGSpace.{0} G} [ContinuousSMul G X]
  [ContinuousSMul G Y] [ContinuousSMul G X'] [ContinuousSMul G Y'] [ContinuousSMul G Z]

/-- The homomorphism of the reduced groups of a pointed `G`-map. -/
def redMap (q : ℤ) (f : X ⟶ Y) : red h q X →+ red h q Y := h.map q (pointPairMap f)

omit [LocallyCompactSpace G] in
theorem redMap_comp (q : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) (x : red h q X) :
    redMap h q (f ≫ g) x = redMap h q g (redMap h q f x) :=
  (h.map_map q (pointPairMap f) (pointPairMap g) x).symm

omit [LocallyCompactSpace G] in
theorem redMap_id (q : ℤ) (x : red h q X) : redMap h q (𝟙 X) x = x := h.map_id q _ x

omit [LocallyCompactSpace G] in
theorem redMap_homotopic (q : ℤ) {f g : X ⟶ Y} (H : Homotopic f g) :
    redMap h q f = redMap h q g := by
  obtain ⟨K, hK⟩ := H
  exact h.map_eq_of_gHomotopic q
    ⟨⟨K, K.continuous⟩, K.apply_zero, K.apply_one, K.map_smul, by rintro t _ rfl; exact hK t⟩

omit [LocallyCompactSpace G] in
theorem subsingleton_red_point (q : ℤ) : Subsingleton (red h q (point.{0} G)) :=
  h.subsingleton_of_sub_eq_top _ (fun x ↦ Subsingleton.elim (α := point.{0} G) x _) q

omit [LocallyCompactSpace G] in
theorem redMap_constHom (q : ℤ) (x : red h q X) : redMap h q (constHom X Y) x = 0 := by
  have h1 : constHom X Y = constHom X (point G) ≫ constHom (point G) Y := rfl
  have := subsingleton_red_point h q
  rw [h1, redMap_comp, Subsingleton.elim (redMap h q (constHom X (point G)) x) 0, map_zero]

section Boundary

variable (f : X ⟶ Y)

/-- The identification of `h̃_q(X)` with the group of the base of the cone `C(1_X)`. -/
def baseEquiv (hpc : IsClosed ({X.pt} : Set X)) (q : ℤ) : red h q X ≃+
    (h.h q).obj (within (coneBase (𝟙 X)) (ptSub (cone (𝟙 X)))) :=
  AddEquiv.ofBijective _ (bijective_map_toConeBase h (𝟙 X) hpc q)

/-- The boundary homomorphism of the triple `(C(1_X), X, *)`. -/
def idBoundary (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℤ) :
    (h.h (q + 1)).obj (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G) →+
      (h.h q).obj (within (coneBase (𝟙 X)) (ptSub (cone (𝟙 X)))) :=
  h.tripleδ (ptSub (cone (𝟙 X))) (coneBase (𝟙 X)) q

theorem bijective_idBoundary (q : ℤ) : Bijective (idBoundary h X q) := by
  have hz (r : ℤ) := subsingleton_theory_cone_id h X r
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (h.exact_proj_tripleδ (ptSub_le_coneBase (𝟙 X)) q x).1 hx
    rw [(hz (q + 1)).elim z 0, map_zero]
  · exact (h.exact_tripleδ_incl (ptSub_le_coneBase (𝟙 X)) q y).1 ((hz q).elim _ _)

variable (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
  (hcof' : IsGCofibration G (ConeCylinder.ends X'.pt : Set (ConeCylinder X')))

/-- The excision isomorphism of the pairs `(C(1_X), X)` and `(C(f), Y)`. -/
def pairEquiv (q : ℤ) : (h.h q).obj (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G) ≃+
    (h.h q).obj (⟨cone f, coneBase f⟩ : GTopPair G) :=
  AddEquiv.ofBijective (h.map q (conePairMap f)) (bijective_map_conePairMap (h := h) f hcof q)

/-- **The boundary homomorphism** `h̃_{q+1}(C(f)) → h̃_q(X)` of a mapping cone. -/
def coneBoundary (q : ℤ) : red h (q + 1) (cone f) →+ red h q X :=
  ((baseEquiv h (isClosed_pt_of_isGCofibration hcof) q).symm.toAddMonoidHom.comp
    (idBoundary h X q)).comp
    ((pairEquiv h f hcof (q + 1)).symm.toAddMonoidHom.comp
      (h.map (q + 1) (changeSub (ptSub_le_coneBase f))))

theorem coneBoundary_apply (q : ℤ) (z : red h (q + 1) (cone f)) : coneBoundary h f hcof q z =
    (baseEquiv h (isClosed_pt_of_isGCofibration hcof) q).symm (idBoundary h X q
      ((pairEquiv h f hcof (q + 1)).symm (h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z))) :=
  rfl

/-- The boundary of `z` is determined by a class of the pair `(C(1_X), X)` which maps to `z`. -/
theorem coneBoundary_eq {q : ℤ} {z : red h (q + 1) (cone f)} {x : red h q X}
    (u : (h.h (q + 1)).obj (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G))
    (h₁ : h.map (q + 1) (conePairMap f) u = h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z)
    (h₂ : idBoundary h X q u = baseEquiv h (isClosed_pt_of_isGCofibration hcof) q x) :
    coneBoundary h f hcof q z = x := by
  rw [coneBoundary_apply, AddEquiv.symm_apply_eq, ← h₂]
  exact congrArg _ ((pairEquiv h f hcof (q + 1)).symm_apply_eq.2 h₁.symm)

theorem exists_coneBoundary (q : ℤ) (z : red h (q + 1) (cone f)) :
    ∃ u : (h.h (q + 1)).obj (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G),
      h.map (q + 1) (conePairMap f) u = h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z ∧
        idBoundary h X q u = baseEquiv h (isClosed_pt_of_isGCofibration hcof) q
          (coneBoundary h f hcof q z) :=
  ⟨_, (pairEquiv h f hcof (q + 1)).apply_symm_apply _, (AddEquiv.apply_symm_apply _ _).symm⟩

include hcof in
theorem exact_map_coneIncl (q : ℤ) :
    Function.Exact (redMap h q f) (redMap h q (coneIncl f)) :=
  (exists_cone_exact h f hcof q).1

/-- Exactness of `h̃_{q+1}(Y) → h̃_{q+1}(C(f)) → h̃_q(X)`. -/
theorem exact_map_coneBoundary (q : ℤ) :
    Function.Exact (redMap h (q + 1) (coneIncl f)) (coneBoundary h f hcof q) := by
  have hpc := isClosed_pt_of_isGCofibration hcof
  have hi (y : red h (q + 1) Y) : redMap h (q + 1) (coneIncl f) y =
      h.map (q + 1) (withinToPair (coneBase f) (ptSub (cone f)))
        (h.map (q + 1) (toConeBase f hpc) y) :=
    (h.map_map (q + 1) (toConeBase f hpc)
      (withinToPair (coneBase f) (ptSub (cone f))) y).symm
  intro z
  have h0 : coneBoundary h f hcof q z = 0 ↔
      h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z = 0 := by
    rw [coneBoundary_apply]
    exact (map_eq_zero_iff _ (AddEquiv.injective _)).trans
      ((map_eq_zero_iff _ (bijective_idBoundary h q).1).trans
        (map_eq_zero_iff _ (AddEquiv.injective _)))
  rw [h0, h.exact_incl_proj (ptSub_le_coneBase f) (q + 1) z]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := (bijective_map_toConeBase h f hpc (q + 1)).2 w
    exact ⟨y, hi y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hi y).symm⟩

/-- **Naturality of the boundary homomorphism.** -/
theorem coneBoundary_naturality {f' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y') (hs : α ≫ f' = f ≫ β)
    (q : ℤ) (z : red h (q + 1) (cone f)) :
    coneBoundary h f' hcof' q (redMap h (q + 1) (coneMap f f' α β hs) z) =
      redMap h q α (coneBoundary h f hcof q z) := by
  obtain ⟨u, h₁, h₂⟩ := exists_coneBoundary h f hcof q z
  -- the map of the pairs `(C(1), X) → (C(1), X')`
  let ψ := (PointedGSpace.map (coneMap (𝟙 X) (𝟙 X') α α rfl))
  have hψ : ∀ z ∈ ptSub (cone (𝟙 X)), ψ.1 z ∈ ptSub (cone (𝟙 X')) := by rintro _ rfl; exact ψ.2
  let Ψ : (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G) ⟶ ⟨cone (𝟙 X'), coneBase (𝟙 X')⟩ :=
    ⟨ψ.1, by
      intro z hz
      obtain ⟨x, rfl⟩ : z ∈ range (PointedGSpace.map (coneIncl (𝟙 X))).1 := hz
      exact mem_range_self (f := (PointedGSpace.map (coneIncl (𝟙 X'))).1)
        ((PointedGSpace.map α).1 x)⟩
  let Θ : (⟨cone f, coneBase f⟩ : GTopPair G) ⟶ ⟨cone f', coneBase f'⟩ :=
    ⟨(PointedGSpace.map (coneMap f f' α β hs)).1, by
      intro z hz
      obtain ⟨y, rfl⟩ : z ∈ range (PointedGSpace.map (coneIncl f)).1 := hz
      exact mem_range_self (f := (PointedGSpace.map (coneIncl f')).1)
        ((PointedGSpace.map β).1 y)⟩
  refine coneBoundary_eq h f' hcof' (h.map (q + 1) Ψ u) ?_ ?_
  · have hc : Ψ ≫ conePairMap f' = conePairMap f ≫ Θ := GTopPair.hom_ext fun w ↦ by
      have hh : coneMap (𝟙 X) (𝟙 X') α α rfl ≫ coneMap (𝟙 X') f' (𝟙 X') f' rfl =
          coneMap (𝟙 X) f (𝟙 X) f rfl ≫ coneMap f f' α β hs :=
        cone_hom_ext _ (fun _ _ ↦ rfl) fun x ↦
          congrArg (PointedGSpace.map (coneIncl f')).1
            (congrArg (fun k : X ⟶ Y' ↦ (PointedGSpace.map k).1 x) hs)
      exact congrArg (fun k : cone (𝟙 X) ⟶ cone f' ↦ (PointedGSpace.map k).1 w) hh
    refine (h.map_map (q + 1) Ψ (conePairMap f') u).trans ?_
    rw [hc]
    refine (h.map_map (q + 1) (conePairMap f) Θ u).symm.trans ?_
    rw [h₁]
    refine (h.map_map (q + 1) _ Θ z).trans ?_
    exact (h.map_map (q + 1) (pointPairMap (coneMap f f' α β hs))
      (changeSub (ptSub_le_coneBase f')) z).symm
  · refine (h.tripleδ_naturality ψ.1 hψ Ψ.mapsTo q u).trans ?_
    refine (congrArg _ h₂).trans ?_
    exact (h.map_map q (toConeBase (𝟙 X) (isClosed_pt_of_isGCofibration hcof)) _ _).trans
      (h.map_map q (pointPairMap α)
        (toConeBase (𝟙 X') (isClosed_pt_of_isGCofibration hcof')) _).symm

/-- Exactness of `h̃_{q+1}(C(f)) → h̃_q(X) → h̃_q(Y)`. -/
theorem exact_coneBoundary_map (q : ℤ) :
    Function.Exact (coneBoundary h f hcof q) (redMap h q f) := by
  have hpc := isClosed_pt_of_isGCofibration hcof
  let D := h.tripleδ (ptSub (cone f)) (coneBase f) q
  let ψ := (PointedGSpace.map (coneMap (𝟙 X) f (𝟙 X) f rfl))
  have hψ : ∀ z ∈ ptSub (cone (𝟙 X)), ψ.1 z ∈ ptSub (cone f) := by rintro _ rfl; exact ψ.2
  let W := h.map q (withinMap ψ.1 (conePairMap f).mapsTo fun z _ hz ↦ hψ z hz)
  have hW (x) : D (h.map (q + 1) (conePairMap f) x) = W (idBoundary h X q x) :=
    h.tripleδ_naturality ψ.1 hψ (conePairMap f).mapsTo q x
  have ht (x) : W (baseEquiv h hpc q x) = h.map q (toConeBase f hpc) (redMap h q f x) :=
    ((h.map_map q (toConeBase (𝟙 X) hpc) _ x).trans
      (h.map_map q (pointPairMap f) (toConeBase f hpc) x).symm)
  have key (u) (x) (hu : idBoundary h X q u = baseEquiv h hpc q x) : redMap h q f x = 0 ↔
      D (h.map (q + 1) (conePairMap f) u) = 0 := by
    rw [hW, hu, ht]
    exact (map_eq_zero_iff _ (bijective_map_toConeBase h f hpc q).1).symm
  intro x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := (bijective_idBoundary h q).2 (baseEquiv h hpc q x)
    obtain ⟨z, hz⟩ := (h.exact_proj_tripleδ (ptSub_le_coneBase f) q _).1 ((key u x hu).1 hx)
    exact ⟨z, coneBoundary_eq h f hcof u hz.symm hu⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨u, h₁, h₂⟩ := exists_coneBoundary h f hcof q z
    refine (key u _ h₂).2 ?_
    rw [h₁]
    exact (h.exact_proj_tripleδ (ptSub_le_coneBase f) q _).2 ⟨z, rfl⟩

/-! ### Suspensions -/

include hcof in
theorem bijective_coneBoundary_susp (q : ℤ) :
    Bijective (coneBoundary h (constHom X (point G)) hcof q) := by
  have hp (r : ℤ) := subsingleton_red_point h r
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (exact_map_coneBoundary h _ hcof q z).1 hz
    rw [(hp (q + 1)).elim y 0, map_zero]
  · exact (exact_coneBoundary_map h _ hcof q x).1 ((hp q).elim _ _)

/-- **The suspension isomorphism** `h̃_{q+1}(ΣX) ≅ h̃_q(X)`. -/
def suspEquiv (q : ℤ) : red h (q + 1) (coneSusp.obj X) ≃+ red h q X :=
  AddEquiv.ofBijective _ (bijective_coneBoundary_susp h hcof q)

theorem suspEquiv_map (α : X ⟶ X') (q : ℤ) (z : red h (q + 1) (coneSusp.obj X)) :
    suspEquiv h hcof' q (redMap h (q + 1) (coneSusp.map α) z) =
      redMap h q α (suspEquiv h hcof q z) :=
  coneBoundary_naturality h _ hcof hcof' α (𝟙 (point G)) rfl q z

/-- **The collapse** `C(f) → ΣX` of the subspace `Y`. -/
def collapse : cone f ⟶ coneSusp.obj X :=
  coneMap f (constHom X (point G)) (𝟙 X) (constHom Y (point G)) rfl

/-- The map of the collapse followed by the suspension isomorphism is the boundary homomorphism. -/
theorem suspEquiv_collapse (q : ℤ) (z : red h (q + 1) (cone f)) :
    suspEquiv h hcof q (redMap h (q + 1) (collapse f) z) = coneBoundary h f hcof q z :=
  (coneBoundary_naturality h f hcof hcof (𝟙 X) (constHom Y (point G)) rfl q z).trans
    (redMap_id h q _)

end Boundary

end TopComb.PointedGSpace
