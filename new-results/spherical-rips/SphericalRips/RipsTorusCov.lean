import TopComb.MetricThickening.CriticalSphere.RotationQuotientGroupHomology

/-!
# Naturality of the comparison between a covered space and its deck group

Let `q : E → B` be a quotient covering map with deck group `G` and `i`-connected total space `E`.
The balanced products of `E` and of Milnor's universal `G`-space `EG` give maps

`B ← E ×_G EG ≅ EG ×_G E → EG / G = BG`,

the first with contractible fibres `EG` and the last with `i`-connected fibres `E`. For `j ≤ i` they
identify `H_j(B; R)` with the group homology `H_j(G; R)` (`coverHomologyIso`). This is the
comparison behind the Hopf isomorphism `H₂(Q_d) ≅ H₂(Γ)` of the proof of Lemma `lem:Qhom` of
the manuscript, for the Spin cover `Spin(d) → Q_d = SO(d)/A_{d+1}` with deck group `Γ`.

The identification is natural (`coverHomologyIso_naturality`): for a second such covering
`q' : E' → B'` with deck group `G'`, a homomorphism `φ : G →* G'`, a `φ`-equivariant map
`F : E → E'` and the induced map `f : B → B'`, the map `f_*` on homology corresponds to
`φ_*` on group homology. This is used for maps from tori into `Q_d`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti TopologicalSpace
open scoped ContinuousMap

namespace SphericalRips.Torus

section Balanced

variable {G E X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X] [MulAction G E]
  [MulAction G X]

/-- The swap `E ×_G X ≅ X ×_G E`. -/
def balancedSwap : BalancedProduct G E X ≃ₜ BalancedProduct G X E where
  toFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  invFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _
  continuous_invFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _

theorem balancedSwap_mk (e : E) (x : X) :
    balancedSwap (BalancedProduct.mk G e x) = BalancedProduct.mk G x e := rfl

variable {G' E' X' : Type} [Group G'] [TopologicalSpace E'] [TopologicalSpace X'] [MulAction G' E']
  [MulAction G' X']

/-- The map of balanced products induced by maps that are equivariant along `φ : G →* G'`. -/
def balancedMap (φ : G →* G') (F : C(E, E')) (hF : ∀ (g : G) x, F (g • x) = φ g • F x)
    (K : C(X, X')) (hK : ∀ (g : G) x, K (g • x) = φ g • K x) :
    C(BalancedProduct G E X, BalancedProduct G' E' X') where
  toFun := Quotient.map (fun p => (F p.1, K p.2)) fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    refine ⟨φ g, ?_⟩
    rw [← hg]
    change (φ g • F b.1, φ g • K b.2) = (F (g • b.1), K (g • b.2))
    rw [hF, hK]
  continuous_toFun :=
    (continuous_quot_mk.comp ((F.continuous.comp continuous_fst).prodMk
      (K.continuous.comp continuous_snd))).quotient_lift _

theorem balancedMap_mk (φ : G →* G') (F : C(E, E')) (hF : ∀ (g : G) x, F (g • x) = φ g • F x)
    (K : C(X, X')) (hK : ∀ (g : G) x, K (g • x) = φ g • K x) (e : E) (x : X) :
    balancedMap φ F hF K hK (BalancedProduct.mk G e x) = BalancedProduct.mk G' (F e) (K x) := rfl

end Balanced

section Cover

variable {G E B : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
  {q : E → B}

/-- The projection `E ×_G X → B`, `[e, x] ↦ q e`. -/
def coverProj (c : IsQuotientCoveringMap q G) (X : Type) [TopologicalSpace X] [MulAction G X] :
    TopCat.of (BalancedProduct G E X) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨BalancedProduct.proj X (fun g _ => c.map_smul g),
    BalancedProduct.continuous_proj X _ c.continuous⟩

theorem coverProj_mk (c : IsQuotientCoveringMap q G) (X : Type) [TopologicalSpace X]
    [MulAction G X] (e : E) (x : X) :
    (coverProj c X) (BalancedProduct.mk G e x) = q e := rfl

theorem isWeakHomotopyEquivalence_coverProj (c : IsQuotientCoveringMap q G) :
    (coverProj c (universalGSpace G)).hom.IsWeakHomotopyEquivalence := by
  apply TauCeti.TopCat.isWeakHomotopyEquivalence_of_contractible_fiber
    (c.mem_serreFibrations_balancedProductProj (universalGSpace G))
  intro b
  obtain ⟨e, rfl⟩ := c.surjective b
  have h := (c.balancedProductFiberHomeomorph (universalGSpace G) e).symm.toHomotopyEquiv
  exact h.contractibleSpace

theorem coverProj_isNConnected (c : IsQuotientCoveringMap q G) {X : Type} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {i : ℕ} (hX : IsNConnected i X) :
    (coverProj c X).hom.IsNConnected (i + 1) := by
  apply (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
    (c.mem_serreFibrations_balancedProductProj X) (i + 1)).mpr
  intro b
  obtain ⟨e, rfl⟩ := c.surjective b
  let h := c.balancedProductFiberHomeomorph X e
  have hF := h.isNConnected_space_iff.mp hX
  exact ⟨hF.nonempty, fun x k hk => (isNConnected_iff.mp hF).2 k (by omega) x⟩

/-- The map induced on homology by a map of spaces. -/
abbrev hmap (R : Type) [CommRing R] (j : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((singularChains R).obj X).homology j ⟶ ((singularChains R).obj Y).homology j :=
  HomologicalComplex.homologyMap ((singularChains R).map f) j

theorem hmap_comp (R : Type) [CommRing R] (j : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y)
    (g : Y ⟶ Z) : hmap R j (f ≫ g) = hmap R j f ≫ hmap R j g := by
  rw [hmap, Functor.map_comp, HomologicalComplex.homologyMap_comp]

instance isIso_hmap_coverProj (c : IsQuotientCoveringMap q G) (R : Type) [CommRing R] (j : ℕ) :
    IsIso (hmap R j (coverProj c (universalGSpace G))) :=
  (isWeakHomotopyEquivalence_coverProj c).isIso_singularHomologyMap (ModuleCat.of R R) j

/-- The projection `EG ×_G E → BG`. -/
abbrev coverBase (G E : Type) [Group G] [TopologicalSpace E] [MulAction G E] :
    TopCat.of (BalancedProduct G (universalGSpace G) E) ⟶ TopCat.of (classifyingSpace G) :=
  coverProj (isQuotientCoveringMap_classifyingSpaceProj G) E

theorem isIso_hmap_coverBase (c : IsQuotientCoveringMap q G) (R : Type) [CommRing R] {i j : ℕ}
    (hE : IsNConnected i E) (hj : j ≤ i) : IsIso (hmap R j (coverBase G E)) := by
  let : ContinuousConstSMul G E := c.toContinuousConstSMul
  have h := coverProj_isNConnected (isQuotientCoveringMap_classifyingSpaceProj G) hE
  exact h.isIso_singularHomologyMap R (by omega)

/-- The swap `E ×_G EG ≅ EG ×_G E` as an isomorphism of spaces. -/
abbrev swapIso (G E : Type) [Group G] [TopologicalSpace E] [MulAction G E] :
    TopCat.of (BalancedProduct G E (universalGSpace G)) ≅
      TopCat.of (BalancedProduct G (universalGSpace G) E) :=
  TopCat.isoOfHomeo (X := TopCat.of (BalancedProduct G E (universalGSpace G)))
    (Y := TopCat.of (BalancedProduct G (universalGSpace G) E)) balancedSwap

/-- **Below the connectivity of the total space plus one, the homology of the base of a quotient
covering is the group homology of the deck group**: `H_j(B; R) ≅ H_j(G; R)` for `j ≤ i` if `E` is
`i`-connected. -/
def coverHomologyIso (c : IsQuotientCoveringMap q G) (R : Type) [CommRing R] {i j : ℕ}
    (hE : IsNConnected i E) (hj : j ≤ i) :
    ((singularChains R).obj (TopCat.of B)).homology j ≅ groupHomology (Rep.trivial R G R) j :=
  let : IsIso (hmap R j (coverBase G E)) := isIso_hmap_coverBase c R hE hj
  (asIso (hmap R j (coverProj c (universalGSpace G)))).symm ≪≫
    ((singularChains R ⋙ HomologicalComplex.homologyFunctor _ _ j).mapIso (swapIso G E)) ≪≫
    asIso (hmap R j (coverBase G E)) ≪≫ classifyingSpaceSingularHomologyIsoGroupHomology R G j

theorem coverHomologyIso_hom (c : IsQuotientCoveringMap q G) (R : Type) [CommRing R] {i j : ℕ}
    (hE : IsNConnected i E) (hj : j ≤ i) :
    (coverHomologyIso c R hE hj).hom =
      inv (hmap R j (coverProj c (universalGSpace G))) ≫
        hmap R j (swapIso G E).hom ≫
        hmap R j (coverBase G E) ≫ (classifyingSpaceSingularHomologyIsoGroupHomology R G j).hom :=
  rfl

variable {G' E' B' : Type} [Group G'] [TopologicalSpace E'] [TopologicalSpace B'] [MulAction G' E']
  {q' : E' → B'}

/-- **Naturality of the comparison.** A map `f : B → B'` covered by a map `F : E → E'` that is
equivariant along `φ : G →* G'` induces on homology, under `coverHomologyIso`, the map `φ_*` of
group homology. -/
theorem coverHomologyIso_naturality (c : IsQuotientCoveringMap q G)
    (c' : IsQuotientCoveringMap q' G') (φ : G →* G') (F : C(E, E'))
    (hF : ∀ (g : G) x, F (g • x) = φ g • F x) (f : C(B, B')) (hf : ∀ x, f (q x) = q' (F x))
    (R : Type) [CommRing R] {i i' j : ℕ} (hE : IsNConnected i E) (hj : j ≤ i)
    (hE' : IsNConnected i' E') (hj' : j ≤ i') :
    hmap R j (TopCat.ofHom f) ≫ (coverHomologyIso c' R hE' hj').hom =
      (coverHomologyIso c R hE hj).hom ≫
        groupHomology.map φ (A := Rep.trivial R G R) (B := Rep.trivial R G' R)
          (𝟙 (Rep.trivial R G R)) j := by
  let : IsIso (hmap R j (coverBase G E)) := isIso_hmap_coverBase c R hE hj
  let : IsIso (hmap R j (coverBase G' E')) := isIso_hmap_coverBase c' R hE' hj'
  let U := φ.universalGSpaceMap
  have hU : ∀ (g : G) x, U (g • x) = φ g • U x := φ.universalGSpaceMap_smul
  let M : TopCat.of (BalancedProduct G E (universalGSpace G)) ⟶
      TopCat.of (BalancedProduct G' E' (universalGSpace G')) :=
    TopCat.ofHom (balancedMap φ F hF U hU)
  let M' : TopCat.of (BalancedProduct G (universalGSpace G) E) ⟶
      TopCat.of (BalancedProduct G' (universalGSpace G') E') :=
    TopCat.ofHom (balancedMap φ U hU F hF)
  let sw := (swapIso G E).hom
  let sw' := (swapIso G' E').hom
  have h1 : coverProj c (universalGSpace G) ≫ TopCat.ofHom f =
      M ≫ coverProj c' (universalGSpace G') := by
    ext z
    induction z using Quotient.ind with
    | _ p => exact hf p.1
  have h2 : sw ≫ M' = M ≫ sw' := by
    ext z
    induction z using Quotient.ind with
    | _ p => rfl
  have h3 : coverBase G E ≫ TopCat.ofHom φ.classifyingSpaceMap = M' ≫ coverBase G' E' := by
    ext z
    induction z using Quotient.ind with
    | _ p => exact φ.classifyingSpaceMap_proj p.1
  have k1 : hmap R j (TopCat.ofHom f) ≫ inv (hmap R j (coverProj c' (universalGSpace G'))) =
      inv (hmap R j (coverProj c (universalGSpace G))) ≫ hmap R j M := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← hmap_comp, h1, hmap_comp]
  have k2 : hmap R j M ≫ hmap R j sw' = hmap R j sw ≫ hmap R j M' := by
    rw [← hmap_comp, ← hmap_comp, h2]
  have k3 : hmap R j M' ≫ hmap R j (coverBase G' E') =
      hmap R j (coverBase G E) ≫ hmap R j (TopCat.ofHom φ.classifyingSpaceMap) := by
    rw [← hmap_comp, ← hmap_comp, h3]
  have k4 := φ.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality R j
  rw [coverHomologyIso_hom, coverHomologyIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k2, reassoc_of% k3]
  exact congrArg (fun t => _ ≫ _ ≫ _ ≫ t) k4

end Cover

end SphericalRips.Torus
