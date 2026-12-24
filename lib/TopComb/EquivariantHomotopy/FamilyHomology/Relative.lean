module

public import TopComb.EquivariantHomotopy.FamilyHomology.Halo

/-!
# The homology theory `h_q(E × (X, A))` of a pair `E`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7. Let `h` be an equivariant
homology theory for the topological group `G` and `E = (E₁, E₂)` a pair of `G`-spaces such that
`E₂` is a halo retract of `E₁`, for example a closed `G`-cofibration. Then
`(X, A) ↦ h_q((E₁, E₂) × (X, A)) = h_q(E₁ × X, E₁ × A ∪ E₂ × X)` is an equivariant homology theory.

* `GTopPair.prodPair E P`, `GTopPair.prodRight E`: the product of pairs, as a functor of `P`;
* `GHomologyTheory.relative h E hE`: the homology theory `h_q(E × -)`. Its long exact sequence is
  that of the triple `(E₁ × X, E₁ × A ∪ E₂ × X, E₂ × X)`;
* `GHomologyTheory.Hom.relative`: a natural transformation `h → k` induces one of the theories
  `h_q(E × -) → k_q(E × -)`; `GHomologyTheory.relativeMap`: a `G`-map of pairs `E → E'` induces a
  natural transformation `h_q(E × -) → h_q(E' × -)`;
* `GHomologyTheory.boundary` and `exact_boundary_map`, `exact_map_map_relative`,
  `exact_map_boundary`: the long exact sequence
  `⋯ → h_q(E₂ × (X, A)) → h_q(E₁ × (X, A)) → h_q((E₁, E₂) × (X, A)) → h_{q-1}(E₂ × (X, A)) → ⋯`,
  natural in `(X, A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace GTopPair

/-- The `G`-subspace `E₁ × A ∪ E₂ × X` of `E₁ × X`. -/
def prodSub (E P : GTopPair G) : SubMulAction G (E.carrier × P.carrier) where
  carrier := {p | p.1 ∈ E.sub ∨ p.2 ∈ P.sub}
  smul_mem' g _ hp := hp.imp (fun h => E.sub.smul_mem g h) fun h => P.sub.smul_mem g h

theorem mem_prodSub {E P : GTopPair G} {p : E.carrier × P.carrier} :
    p ∈ prodSub E P ↔ p.1 ∈ E.sub ∨ p.2 ∈ P.sub :=
  Iff.rfl

/-- The **product of pairs** `(E₁, E₂) × (X, A) = (E₁ × X, E₁ × A ∪ E₂ × X)`. -/
abbrev prodPair (E P : GTopPair G) : GTopPair G where
  carrier := E.carrier × P.carrier
  sub := prodSub E P

/-- The product of two maps of pairs. -/
abbrev prodMap {E E' P P' : GTopPair G} (e : E ⟶ E') (f : P ⟶ P') :
    prodPair E P ⟶ prodPair E' P' where
  toMap :=
    { toFun := fun p => (e.toMap p.1, f.toMap p.2)
      continuous_toFun := (e.toMap.continuous.comp continuous_fst).prodMk
        (f.toMap.continuous.comp continuous_snd)
      map_smul' := fun g p => Prod.ext (e.toMap.map_smul g p.1) (f.toMap.map_smul g p.2) }
  mapsTo p hp := (mem_prodSub.1 hp).imp (fun h => e.mapsTo p.1 h) fun h => f.mapsTo p.2 h

/-- The functor `P ↦ E × P`. -/
def prodRight (E : GTopPair G) : GTopPair G ⥤ GTopPair G where
  obj P := prodPair E P
  map f := prodMap (𝟙 E) f

theorem GHomotopic.prodMap_right (E : GTopPair G) {P P' : GTopPair G} {f₀ f₁ : P ⟶ P'}
    (H : GHomotopic f₀ f₁) : GHomotopic (prodMap (𝟙 E) f₀) (prodMap (𝟙 E) f₁) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := H
  exact ⟨⟨fun p => (p.2.1, F (p.1, p.2.2)), by fun_prop⟩, fun x => Prod.ext rfl (h0 x.2),
    fun x => Prod.ext rfl (h1 x.2), fun t g x => Prod.ext rfl (hG t g x.2),
    fun t x hx => hx.imp id fun h => hs t x.2 h⟩

theorem GHomotopic.prodMap_left {E E' : GTopPair G} {e₀ e₁ : E ⟶ E'} (H : GHomotopic e₀ e₁)
    (P : GTopPair G) : GHomotopic (prodMap e₀ (𝟙 P)) (prodMap e₁ (𝟙 P)) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := H
  exact ⟨⟨fun p => (F (p.1, p.2.1), p.2.2), by fun_prop⟩, fun x => Prod.ext (h0 x.1) rfl,
    fun x => Prod.ext (h1 x.1) rfl, fun t g x => Prod.ext (hG t g x.1) rfl,
    fun t x hx => hx.imp (fun h => hs t x.1 h) id⟩

/-- `E₂ × X ⊆ E₁ × X`. -/
abbrev leftSub (E P : GTopPair G) : SubMulAction G (E.carrier × P.carrier) :=
  prodSub E (ofSpace P.carrier)

/-- `E₁ × A ⊆ E₁ × X`. -/
abbrev rightSub (E P : GTopPair G) : SubMulAction G (E.carrier × P.carrier) :=
  prodSub (ofSpace E.carrier) P

theorem leftSub_le (E P : GTopPair G) : leftSub E P ≤ (prodSub E P) :=
  fun _ hp => Or.inl (hp.resolve_right fun h => h)

theorem rightSub_le (E P : GTopPair G) : rightSub E P ≤ (prodSub E P) :=
  fun _ hp => Or.inr (hp.resolve_left fun h => h)

/-- The map `(E₁, E₂) × A → (E₁ × A ∪ E₂ × X, E₂ × X)`. -/
abbrev leftExcision (E P : GTopPair G) :
    prodPair E (ofSpace P.sub) ⟶ within (prodSub E P) (leftSub E P) where
  toMap :=
    { toFun := fun p => ⟨(p.1, p.2.1), Or.inr p.2.2⟩
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_smul' := fun _ _ => rfl }
  mapsTo _ hp := Or.inl (hp.resolve_right fun h => h)

/-- The map `E₂ × (X, A) → (E₁ × A ∪ E₂ × X, E₁ × A)`. -/
abbrev rightExcision (E P : GTopPair G) :
    prodPair (ofSpace E.sub) P ⟶ within (prodSub E P) (rightSub E P) where
  toMap :=
    { toFun := fun p => ⟨(p.1.1, p.2), Or.inl p.1.2⟩
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      map_smul' := fun _ _ => rfl }
  mapsTo _ hp := Or.inr (hp.resolve_left fun h => h)

end GTopPair

namespace GHomologyTheory

open GTopPair

variable (h : GHomologyTheory.{v} G)

section Excision

variable {E : GTopPair G} (hE : IsGHaloRetract E.sub) (P : GTopPair G)
include hE

/-- `h_q((E₁, E₂) × A) ≅ h_q(E₁ × A ∪ E₂ × X, E₂ × X)` and
`h_q(E₂ × (X, A)) ≅ h_q(E₁ × A ∪ E₂ × X, E₁ × A)`. -/
theorem bijective_map_excision (q : ℤ) :
    Bijective (h.map q (leftExcision E P)) ∧ Bijective (h.map q (rightExcision E P)) := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hE
  let W := (prodSub E P)
  let B : SubMulAction G W := preimageSub (inclMap W) (rightSub E P)
  let C : SubMulAction G W := preimageSub (inclMap W) (leftSub E P)
  have hB : ∀ x : W, x ∈ B ↔ x.1.2 ∈ P.sub := fun x => ⟨fun h => h.resolve_left id, Or.inr⟩
  have hC : ∀ x : W, x ∈ C ↔ x.1.1 ∈ E.sub := fun x => ⟨fun h => h.resolve_right id, Or.inl⟩
  let u' : C(W, ℝ) := u.comp ⟨fun x => x.1.1, by fun_prop⟩
  let R' : C(I × W, W) := ⟨fun p => ⟨(R (p.1, p.2.1.1), p.2.1.2),
    p.2.2.imp (fun h => hRA _ _ h) id⟩, by fun_prop⟩
  have hBC : ∀ x : W, x ∈ B ∨ x ∈ C := fun x => by
    rw [hB, hC]
    exact x.2.symm
  have hu' : ∀ (g : G) (x : W), u' (g • x) = u' x := fun g x => hu g x.1.1
  have hu0' : ∀ x ∈ C, u' x = 0 := fun x hx => hu0 _ ((hC x).1 hx)
  have hRG' : ∀ t (g : G) (x : W), R' (t, g • x) = g • R' (t, x) := fun t g x =>
    Subtype.ext (Prod.ext (hRG t g x.1.1) rfl)
  have hR0' : ∀ x : W, R' (0, x) = x := fun x => Subtype.ext (Prod.ext (hR0 x.1.1) rfl)
  have hRB' : ∀ t, ∀ x ∈ B, R' (t, x) ∈ B := fun t x hx => (hB _).2 ((hB x).1 hx)
  have hRC' : ∀ t, ∀ x ∈ C, R' (t, x) ∈ C := fun t x hx => (hC _).2 (hRA t _ ((hC x).1 hx))
  have hR1' : ∀ x, u' x < 1 → R' (1, x) ∈ C := fun x hx => (hC _).2 (hR1 _ hx)
  constructor
  · have key := h.bijective_map_within_of_halo hBC u' R' hu' hu0' hRG' hR0' hRB' hRC' hR1' q
    let a : prodPair E (ofSpace P.sub) ⟶ within B C :=
      ⟨⟨⟨fun p => ⟨⟨(p.1, p.2.1), Or.inr p.2.2⟩, Or.inr p.2.2⟩, by fun_prop⟩, fun _ _ => rfl⟩,
        fun p hp => Or.inl (hp.resolve_right fun h => h)⟩
    let b : within B C ⟶ prodPair E (ofSpace P.sub) :=
      ⟨⟨⟨fun x => (x.1.1.1, ⟨x.1.1.2, (hB _).1 x.2⟩), by fun_prop⟩, fun _ _ => rfl⟩,
        fun x hx => Or.inl ((hC x.1).1 hx)⟩
    have ha := h.bijective_map_of_inverse q a b (fun _ => rfl) fun _ => rfl
    have e : ⇑(h.map q (leftExcision E P)) = h.map q (withinToPair B C) ∘ h.map q a :=
      funext fun z => (h.map_map q a (withinToPair B C) z).symm
    rw [e]
    exact key.comp ha
  · have key := h.bijective_map_within_of_halo' hBC u' R' hu' hu0' hRG' hR0' hRB' hRC' hR1' q
    let a : prodPair (ofSpace E.sub) P ⟶ within C B :=
      ⟨⟨⟨fun p => ⟨⟨(p.1.1, p.2), Or.inl p.1.2⟩, Or.inl p.1.2⟩, by fun_prop⟩, fun _ _ => rfl⟩,
        fun p hp => Or.inr (hp.resolve_left fun h => h)⟩
    let b : within C B ⟶ prodPair (ofSpace E.sub) P :=
      ⟨⟨⟨fun x => (⟨x.1.1.1, (hC _).1 x.2⟩, x.1.1.2), by fun_prop⟩, fun _ _ => rfl⟩,
        fun x hx => Or.inr ((hB x.1).1 hx)⟩
    have ha := h.bijective_map_of_inverse q a b (fun _ => rfl) fun _ => rfl
    have e : ⇑(h.map q (rightExcision E P)) = h.map q (withinToPair C B) ∘ h.map q a :=
      funext fun z => (h.map_map q a (withinToPair C B) z).symm
    rw [e]
    exact key.comp ha

/-- The excision isomorphism `h_q((E₁, E₂) × A) ≅ h_q(E₁ × A ∪ E₂ × X, E₂ × X)`. -/
def leftExcisionEquiv (q : ℤ) : (h.h q).obj (prodPair E (ofSpace P.sub)) ≃+
    (h.h q).obj (within (prodSub E P) (leftSub E P)) :=
  AddEquiv.ofBijective _ (h.bijective_map_excision hE P q).1

/-- The excision isomorphism `h_q(E₂ × (X, A)) ≅ h_q(E₁ × A ∪ E₂ × X, E₁ × A)`. -/
def rightExcisionEquiv (q : ℤ) : (h.h q).obj (prodPair (ofSpace E.sub) P) ≃+
    (h.h q).obj (within (prodSub E P) (rightSub E P)) :=
  AddEquiv.ofBijective _ (h.bijective_map_excision hE P q).2

/-- The connecting homomorphism `h_{q+1}(E × (X, A)) → h_q(E × A)` of the pair `(X, A)`. -/
def relativeD (q : ℤ) :
    (h.h (q + 1)).obj (prodPair E P) →+ (h.h q).obj (prodPair E (ofSpace P.sub)) :=
  (h.leftExcisionEquiv hE P q).symm.toAddMonoidHom.comp (h.tripleδ (leftSub E P) _ q)

/-- **The boundary homomorphism** `h_{q+1}((E₁, E₂) × (X, A)) → h_q(E₂ × (X, A))` of the pair
`(E₁, E₂)`. -/
def boundary (q : ℤ) :
    (h.h (q + 1)).obj (prodPair E P) →+ (h.h q).obj (prodPair (ofSpace E.sub) P) :=
  (h.rightExcisionEquiv hE P q).symm.toAddMonoidHom.comp (h.tripleδ (rightSub E P) _ q)

theorem map_leftExcision_relativeD (q : ℤ) (z : (h.h (q + 1)).obj (prodPair E P)) :
    h.map q (leftExcision E P) (h.relativeD hE P q z) = h.tripleδ (leftSub E P) _ q z :=
  (h.leftExcisionEquiv hE P q).apply_symm_apply _

theorem map_rightExcision_boundary (q : ℤ) (z : (h.h (q + 1)).obj (prodPair E P)) :
    h.map q (rightExcision E P) (h.boundary hE P q z) = h.tripleδ (rightSub E P) _ q z :=
  (h.rightExcisionEquiv hE P q).apply_symm_apply _

variable {P}

theorem relativeD_naturality {E' P' : GTopPair G} (hE' : IsGHaloRetract E'.sub) (e : E ⟶ E')
    (f : P ⟶ P') (q : ℤ) (z : (h.h (q + 1)).obj (prodPair E P)) :
    h.relativeD hE' P' q (h.map (q + 1) (prodMap e f) z) =
      h.map q (prodMap e (ofMap (subMap f))) (h.relativeD hE P q z) := by
  apply (h.leftExcisionEquiv hE' P' q).injective
  refine (h.map_leftExcision_relativeD hE' P' q _).trans ?_
  have hA : ∀ p ∈ leftSub E P, (prodMap e f).toMap p ∈ leftSub E' P' := fun p hp =>
    Or.inl (e.mapsTo _ (hp.resolve_right fun h => h))
  refine (h.tripleδ_naturality (prodMap e f).toMap hA (prodMap e f).mapsTo q z).trans ?_
  rw [← h.map_leftExcision_relativeD hE P q z, map_map]
  exact (h.map_map q (prodMap e (ofMap (subMap f))) (leftExcision E' P') _).symm

/-- The boundary homomorphism is natural in `(X, A)` and in `(E₁, E₂)`. -/
theorem boundary_naturality {E' P' : GTopPair G} (hE' : IsGHaloRetract E'.sub) (e : E ⟶ E')
    (f : P ⟶ P') (q : ℤ) (z : (h.h (q + 1)).obj (prodPair E P)) :
    h.boundary hE' P' q (h.map (q + 1) (prodMap e f) z) =
      h.map q (prodMap (ofMap (subMap e)) f) (h.boundary hE P q z) := by
  apply (h.rightExcisionEquiv hE' P' q).injective
  refine (h.map_rightExcision_boundary hE' P' q _).trans ?_
  have hA : ∀ p ∈ rightSub E P, (prodMap e f).toMap p ∈ rightSub E' P' := fun p hp =>
    Or.inr (f.mapsTo _ (hp.resolve_left fun h => h))
  refine (h.tripleδ_naturality (prodMap e f).toMap hA (prodMap e f).mapsTo q z).trans ?_
  rw [← h.map_rightExcision_boundary hE P q z, map_map]
  exact (h.map_map q (prodMap (ofMap (subMap e)) f) (rightExcision E' P') _).symm

variable (P)

/-- Exactness of `h_{q+1}(E × (X, A)) → h_q(E₂ × (X, A)) → h_q(E₁ × (X, A))`. -/
theorem exact_boundary_map (q : ℤ) :
    Exact (h.boundary hE P q) (h.map q (prodMap (fromSub E) (𝟙 P))) := by
  intro z
  have h1 := h.exact_tripleδ_incl (rightSub_le E P) q (h.map q (rightExcision E P) z)
  rw [map_map] at h1
  refine h1.trans ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩
  · exact (h.rightExcisionEquiv hE P q).injective ((h.map_rightExcision_boundary hE P q y).trans hy)
  · rw [← hy]
    exact (h.map_rightExcision_boundary hE P q y).symm

/-- Exactness of `h_q(E₂ × (X, A)) → h_q(E₁ × (X, A)) → h_q((E₁, E₂) × (X, A))`. -/
theorem exact_map_map_relative (q : ℤ) :
    Exact (h.map q (prodMap (fromSub E) (𝟙 P))) (h.map q (prodMap (toPair E) (𝟙 P))) := by
  intro z
  refine (h.exact_incl_proj (rightSub_le E P) q z).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := (h.rightExcisionEquiv hE P q).surjective y
    refine ⟨y, Eq.trans ?_ hy⟩
    exact (h.map_map q (rightExcision E P) (withinToPair (prodSub E P) (rightSub E P)) y).symm
  · refine ⟨h.map q (rightExcision E P) y, Eq.trans ?_ hy⟩
    exact h.map_map q (rightExcision E P) (withinToPair (prodSub E P) (rightSub E P)) y

/-- Exactness of
`h_{q+1}(E₁ × (X, A)) → h_{q+1}((E₁, E₂) × (X, A)) → h_q(E₂ × (X, A))`. -/
theorem exact_map_boundary (q : ℤ) :
    Exact (h.map (q + 1) (prodMap (toPair E) (𝟙 P))) (h.boundary hE P q) := by
  intro z
  refine Iff.trans ?_ (h.exact_proj_tripleδ (rightSub_le E P) q z)
  rw [← h.map_rightExcision_boundary hE P q z]
  exact ((h.rightExcisionEquiv hE P q).map_eq_zero_iff (x := h.boundary hE P q z)).symm

/-- Exactness of `h_{q+1}(E × (X, A)) → h_q(E × A) → h_q(E × X)`. -/
theorem exact_relativeD_map (q : ℤ) :
    Exact (h.relativeD hE P q) (h.map q (prodMap (𝟙 E) (fromSub P))) := by
  intro z
  have h1 := h.exact_tripleδ_incl (leftSub_le E P) q (h.map q (leftExcision E P) z)
  rw [map_map] at h1
  refine h1.trans ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩
  · exact (h.leftExcisionEquiv hE P q).injective ((h.map_leftExcision_relativeD hE P q y).trans hy)
  · rw [← hy]
    exact (h.map_leftExcision_relativeD hE P q y).symm

/-- Exactness of `h_q(E × A) → h_q(E × X) → h_q(E × (X, A))`. -/
theorem exact_map_map_right (q : ℤ) :
    Exact (h.map q (prodMap (𝟙 E) (fromSub P))) (h.map q (prodMap (𝟙 E) (toPair P))) := by
  intro z
  refine (h.exact_incl_proj (leftSub_le E P) q z).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := (h.leftExcisionEquiv hE P q).surjective y
    refine ⟨y, Eq.trans ?_ hy⟩
    exact (h.map_map q (leftExcision E P) (withinToPair (prodSub E P) (leftSub E P)) y).symm
  · refine ⟨h.map q (leftExcision E P) y, Eq.trans ?_ hy⟩
    exact h.map_map q (leftExcision E P) (withinToPair (prodSub E P) (leftSub E P)) y

/-- Exactness of `h_{q+1}(E × X) → h_{q+1}(E × (X, A)) → h_q(E × A)`. -/
theorem exact_map_relativeD (q : ℤ) :
    Exact (h.map (q + 1) (prodMap (𝟙 E) (toPair P))) (h.relativeD hE P q) := by
  intro z
  refine Iff.trans ?_ (h.exact_proj_tripleδ (leftSub_le E P) q z)
  rw [← h.map_leftExcision_relativeD hE P q z]
  exact ((h.leftExcisionEquiv hE P q).map_eq_zero_iff (x := h.relativeD hE P q z)).symm

end Excision

/-- **The homology theory `h_q(E × (X, A))`** of a pair `E = (E₁, E₂)` for which `E₂` is a halo
retract of `E₁`, for example a closed `G`-cofibration (tom Dieck, *Transformation Groups*,
p. 150). -/
def relative (E : GTopPair G) (hE : IsGHaloRetract E.sub) : GHomologyTheory.{v} G where
  h q := prodRight E ⋙ h.h q
  δ q :=
    { app := fun P => AddCommGrpCat.ofHom (h.relativeD hE P q)
      naturality := fun P P' f => by
        ext z
        exact h.relativeD_naturality hE hE (𝟙 E) f q z }
  exact_sub q P := h.exact_relativeD_map hE P q
  exact_space q P := h.exact_map_map_right hE P q
  exact_pair q P := h.exact_map_relativeD hE P q
  homotopy q _ _ _ _ H := h.homotopy q (H.prodMap_right E)
  excision q P S hS := by
    let S' : SubMulAction G (E.carrier × P.carrier) :=
      { carrier := {p | p.2 ∈ S}, smul_mem' := fun g _ hp => S.smul_mem g hp }
    have key : Bijective (h.map q (withinToPair S' (prodSub E P))) := by
      refine h.excision q (prodPair E P) S' ?_
      have h1 : closure (S' : Set (E.carrier × P.carrier))ᶜ ⊆
          Prod.snd ⁻¹' closure (S : Set P.carrier)ᶜ :=
        closure_minimal (fun p hp => subset_closure hp) (isClosed_closure.preimage continuous_snd)
      refine h1.trans ((preimage_mono hS).trans ?_)
      exact interior_maximal (fun p hp => Or.inr (interior_subset hp))
        (isOpen_interior.preimage continuous_snd)
    let a : prodPair E (within S P.sub) ⟶ within S' (prodSub E P) :=
      ⟨⟨⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, by fun_prop⟩, fun _ _ => rfl⟩, fun _ hp => hp⟩
    let b : within S' (prodSub E P) ⟶ prodPair E (within S P.sub) :=
      ⟨⟨⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), by fun_prop⟩, fun _ _ => rfl⟩, fun _ hp => hp⟩
    have ha := h.bijective_map_of_inverse q a b (fun _ => rfl) fun _ => rfl
    have e : ⇑(h.map q (prodMap (𝟙 E) (withinToPair S P.sub))) =
        h.map q (withinToPair S' (prodSub E P)) ∘ h.map q a :=
      funext fun z => (h.map_map q a (withinToPair S' (prodSub E P)) z).symm
    change Bijective (h.map q (prodMap (𝟙 E) (withinToPair S P.sub)))
    rw [e]
    exact key.comp ha

/-- A `G`-map of pairs `e : E → E'` induces a natural transformation of homology theories
`h_q(E × -) → h_q(E' × -)`. -/
def relativeMap {E E' : GTopPair G} (hE : IsGHaloRetract E.sub) (hE' : IsGHaloRetract E'.sub)
    (e : E ⟶ E') : Hom (h.relative E hE) (h.relative E' hE') where
  app q :=
    { app := fun P => (h.h q).map (prodMap e (𝟙 P))
      naturality := fun P P' f => by
        ext z
        exact (h.map_map q (prodMap (𝟙 E) f) (prodMap e (𝟙 P')) z).trans
          (h.map_map q (prodMap e (𝟙 P)) (prodMap (𝟙 E') f) z).symm }
  comm q P := by
    ext z
    exact h.relativeD_naturality hE hE' e (𝟙 P) q z

/-- `G`-homotopic maps of pairs `E → E'` induce the same natural transformation. -/
theorem relativeMap_eq_of_gHomotopic {E E' : GTopPair G} (hE : IsGHaloRetract E.sub)
    (hE' : IsGHaloRetract E'.sub) {e₀ e₁ : E ⟶ E'} (H : GHomotopic e₀ e₁) (q : ℤ)
    (P : GTopPair G) : ((h.relativeMap hE hE' e₀).app q).app P =
      ((h.relativeMap hE hE' e₁).app q).app P :=
  h.homotopy q (H.prodMap_left P)

variable {h} {k : GHomologyTheory.{v} G} (t : Hom h k)

namespace Hom

/-- The transformation `t` in terms of the homomorphisms `h_q(f)`. -/
theorem app_map (q : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) (z : (h.h q).obj P) :
    (t.app q).app Q (h.map q f z) = k.map q f ((t.app q).app P z) :=
  t.naturality_apply q f z

theorem app_tripleδ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A B : SubMulAction G Z) (q : ℤ) (z : (h.h (q + 1)).obj (⟨Z, B⟩ : GTopPair G)) :
    (t.app q).app _ (h.tripleδ A B q z) = k.tripleδ A B q ((t.app (q + 1)).app _ z) := by
  rw [tripleδ, tripleδ, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, app_map]
  exact congrArg _ (ConcreteCategory.congr_hom (t.comm q ⟨Z, B⟩) z).symm

/-- A natural transformation `t : h → k` of homology theories induces a natural transformation of
the theories `h_q(E × -) → k_q(E × -)`. -/
def relative (E : GTopPair G) (hE : IsGHaloRetract E.sub) :
    Hom (h.relative E hE) (k.relative E hE) where
  app q := Functor.whiskerLeft (prodRight E) (t.app q)
  comm q P := by
    ext z
    apply (k.leftExcisionEquiv hE P q).injective
    refine (k.map_leftExcision_relativeD hE P q _).trans ?_
    refine Eq.trans ?_ (t.app_map q (leftExcision E P) (h.relativeD hE P q z))
    rw [h.map_leftExcision_relativeD hE P q z]
    exact (t.app_tripleδ _ _ q z).symm

theorem relative_isIsoOn_iff {E : GTopPair G} (hE : IsGHaloRetract E.sub) (P : GTopPair G) :
    (t.relative E hE).IsIsoOn P ↔ t.IsIsoOn (prodPair E P) :=
  Iff.rfl

end Hom

end GHomologyTheory

end TopComb
