module

public import TopComb.Mackey.BredonHomology.Pairs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Classes of pairs of `G`-spaces closed under homotopy, excision and exact sequences

A natural transformation of equivariant homology or cohomology theories in the sense of T. tom
Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1), is an isomorphism on a class of pairs of
`G`-spaces with the closure properties of `TopComb.ExcisiveClass`: it is invariant under
`G`-homotopy equivalence of pairs and excision, contains with two of `(A, ∅)`, `(X, ∅)`, `(X, A)`
the third, and contains `(X, A)` if it contains `(X, B)` and `(B, A)`. All geometric arguments
for the uniqueness of ordinary theories use only these properties, so that they apply to homology
and cohomology at the same time.

* `GSpacePair.ofSets X B A`: the pair `(B, A ∩ B)` of invariant subsets of a `G`-space `X`;
* `ExcisiveClass.iff_of_deform`: invariance under equivariant deformations;
* `ExcisiveClass.union`: the Mayer–Vietoris argument for two open invariant sets;
* `ExcisiveClass.puncturedDisk`, `ExcisiveClass.openDiskShell`: if the class contains `(Z, ∅)`,
  then it contains `Z × (ℝⁿ ∖ 0)`, and `Z × (int Dⁿ, shell)`, with the trivial action on `ℝⁿ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

namespace TopComb

universe u

variable {G : Type u} [Group G]

namespace GSpacePair

/-- The action on an invariant subset. -/
abbrev subsetAction {X : Type u} [MulAction G X] (B : Set X)
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) : MulAction G B where
  smul g x := ⟨g • x.1, hB g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- The pair `(B, A ∩ B)`, for invariant subsets `A`, `B` of a `G`-space `X`. -/
def ofSets {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (B A : Set X) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) :
    GSpacePair G :=
  letI := subsetAction B hB
  { carrier := B
    continuousAction :=
      ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
    sub := {x | x.1 ∈ A}
    smul_mem := fun g x hx => hA g x.1 hx }

/-- A `G`-map of pairs of invariant subsets. -/
def ofSetsMap {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {B A : Set X} {B' A' : Set Y}
    {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B} {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A}
    {hB' : ∀ (g : G), ∀ x ∈ B', g • x ∈ B'} {hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A'}
    (f : B → B') (hf : Continuous f)
    (hfG : ∀ (g : G) (x : B), (f ⟨g • x.1, hB g x.1 x.2⟩ : Y) = g • (f x : Y))
    (hfA : ∀ x : B, x.1 ∈ A → (f x).1 ∈ A') : ofSets B A hB hA ⟶ ofSets B' A' hB' hA' :=
  ⟨⟨f, hf⟩, fun g x => Subtype.ext (hfG g x), fun {x} hx => hfA x hx⟩

/-- The pair `(X, B)` for an invariant subset `B` of the space of `P = (X, A)`. -/
def replaceSub (P : GSpacePair G) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) :
    GSpacePair G :=
  { carrier := P.carrier, sub := B, smul_mem := fun g x hx => hB g x hx }

/-- The inclusion `(X, A) → (X, B)` for `A ⊆ B`. -/
def toReplaceSub (P : GSpacePair G) (B : Set P.carrier)
    (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (h : P.sub ⊆ B) : P ⟶ P.replaceSub B hB :=
  ⟨ContinuousMap.id _, fun _ _ => rfl, fun hx => h hx⟩

/-- The inclusion `(B, A) → (X, A)`. -/
def ofSetsIncl (P : GSpacePair G) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) :
    ofSets B P.sub hB (fun g _ hx => P.smul_mem g hx) ⟶ P :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun hx => hx⟩

theorem GHomotopic.refl {P Q : GSpacePair G} (f : P ⟶ Q) : GHomotopic f f :=
  ⟨P.cylinderProj ≫ f, rfl, rfl⟩

theorem GHomotopic.symm {P Q : GSpacePair G} {f g : P ⟶ Q} (h : GHomotopic f g) :
    GHomotopic g f := by
  obtain ⟨F, h0, h1⟩ := h
  let τ : P.cylinder ⟶ P.cylinder :=
    ⟨⟨fun x => (x.1, unitInterval.symm x.2), by fun_prop⟩, fun _ _ => rfl, fun hx => hx⟩
  have e0 : P.cylinderIncl 0 ≫ τ = P.cylinderIncl 1 :=
    hom_ext fun x => Prod.ext rfl unitInterval.symm_zero
  have e1 : P.cylinderIncl 1 ≫ τ = P.cylinderIncl 0 :=
    hom_ext fun x => Prod.ext rfl unitInterval.symm_one
  exact ⟨τ ≫ F, by rw [← Category.assoc, e0, h1], by rw [← Category.assoc, e1, h0]⟩

theorem GHomotopic.of_eq {P Q : GSpacePair G} {f g : P ⟶ Q} (h : f = g) : GHomotopic f g :=
  h ▸ GHomotopic.refl f

end GSpacePair

open GSpacePair

/-- **A class of pairs of `G`-spaces closed under homotopy equivalence, excision and exact
sequences.** The pairs on which a natural transformation of equivariant (co)homology theories is
an isomorphism form such a class. -/
structure ExcisiveClass (𝒬 : GSpacePair G → Prop) : Prop where
  /-- The pairs `(X, X)` belong to the class. -/
  refl : ∀ P : GSpacePair G, P.sub = univ → 𝒬 P
  /-- Invariance under homotopy equivalence of pairs. -/
  homotopy : ∀ {P Q : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ P), GHomotopic (f ≫ h) (𝟙 P) →
    GHomotopic (h ≫ f) (𝟙 Q) → 𝒬 P → 𝒬 Q
  /-- Excision. -/
  excision : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub → (𝒬 (P.excise A hA) ↔ 𝒬 P)
  /-- `(A, ∅)` and `(X, ∅)` give `(X, A)`. -/
  pair : ∀ P : GSpacePair G, 𝒬 ((absSub G).obj P) → 𝒬 ((absSpace G).obj P) → 𝒬 P
  /-- `(A, ∅)` and `(X, A)` give `(X, ∅)`. -/
  space : ∀ P : GSpacePair G, 𝒬 ((absSub G).obj P) → 𝒬 P → 𝒬 ((absSpace G).obj P)
  /-- `(B, A)` and `(X, B)` give `(X, A)`. -/
  triple : ∀ (P : GSpacePair G) (B : Set P.carrier) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B),
    P.sub ⊆ B → 𝒬 (ofSets B P.sub hB fun g _ hx => P.smul_mem g hx) →
      𝒬 (P.replaceSub B hB) → 𝒬 P

namespace ExcisiveClass

variable {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)

include h𝒬

theorem iff_of_iso {P Q : GSpacePair G} (e : P ≅ Q) : 𝒬 P ↔ 𝒬 Q :=
  ⟨h𝒬.homotopy e.hom e.inv (.of_eq e.hom_inv_id) (.of_eq e.inv_hom_id),
    h𝒬.homotopy e.inv e.hom (.of_eq e.inv_hom_id) (.of_eq e.hom_inv_id)⟩

section Sets

variable {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- Equivariantly homeomorphic pairs of subsets. -/
theorem iff_of_homeomorph {B A : Set X} {B' A' : Set Y}
    {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B} {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A}
    {hB' : ∀ (g : G), ∀ x ∈ B', g • x ∈ B'} {hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A'}
    (e : B ≃ₜ B') (heG : ∀ (g : G) (x : B), (e ⟨g • x.1, hB g x.1 x.2⟩ : Y) = g • (e x : Y))
    (heA : ∀ x : B, x.1 ∈ A ↔ (e x).1 ∈ A') :
    𝒬 (ofSets B A hB hA) ↔ 𝒬 (ofSets B' A' hB' hA') :=
  h𝒬.iff_of_iso
    { hom := ofSetsMap e e.continuous heG fun x => (heA x).1
      inv := ofSetsMap e.symm e.symm.continuous
        (fun g y => congrArg Subtype.val (show e.symm ⟨g • y.1, hB' g y.1 y.2⟩ =
          ⟨g • (e.symm y).1, hB g _ (e.symm y).2⟩ from e.symm_apply_eq.2 (Subtype.ext
          (((congrArg (fun z : B' => g • (z : Y)) (e.apply_symm_apply y)).symm).trans
            (heG g (e.symm y)).symm))))
        fun y hy => (heA _).2 (by rwa [e.apply_symm_apply])
      hom_inv_id := hom_ext fun x => e.symm_apply_apply x
      inv_hom_id := hom_ext fun x => e.apply_symm_apply x }

/-- The pair depends only on the trace of the subspace. -/
theorem iff_congr_sub {B A A' : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} {hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A'}
    (h : ∀ x ∈ B, x ∈ A ↔ x ∈ A') : 𝒬 (ofSets B A hB hA) ↔ 𝒬 (ofSets B A' hB hA') :=
  h𝒬.iff_of_homeomorph (Homeomorph.refl B) (fun _ _ => rfl) fun x => h x.1 x.2

theorem of_subset {B A : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} (h : B ⊆ A) : 𝒬 (ofSets B A hB hA) :=
  h𝒬.refl _ (eq_univ_of_forall fun x => h x.2)

theorem absSub_iff {B A : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} (h : A ⊆ B) :
    𝒬 ((absSub G).obj (ofSets B A hB hA)) ↔ 𝒬 (ofSets A ∅ hA fun _ _ hx => hx.elim) :=
  h𝒬.iff_of_iso
    { hom := ⟨⟨fun x => ⟨x.1.1, x.2⟩, continuous_induced_rng.2 (Continuous.comp
          (g := (Subtype.val : B → X)) continuous_subtype_val
          (continuous_subtype_val (X := B)))⟩, fun _ _ => rfl, fun hx => hx.elim⟩
      inv := ⟨⟨fun x => ⟨⟨x.1, h x.2⟩, x.2⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx.elim⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

theorem pair_sets {B A : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} (h : A ⊆ B)
    (h1 : 𝒬 (ofSets A ∅ hA fun _ _ hx => hx.elim)) (h2 : 𝒬 (ofSets B ∅ hB fun _ _ hx => hx.elim)) :
    𝒬 (ofSets B A hB hA) :=
  h𝒬.pair _ ((h𝒬.absSub_iff h).2 h1) h2

theorem space_sets {B A : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} (h : A ⊆ B)
    (h1 : 𝒬 (ofSets A ∅ hA fun _ _ hx => hx.elim)) (h2 : 𝒬 (ofSets B A hB hA)) :
    𝒬 (ofSets B ∅ hB fun _ _ hx => hx.elim) :=
  h𝒬.space _ ((h𝒬.absSub_iff h).2 h1) h2

theorem triple_sets {C B A : Set X} {hC : ∀ (g : G), ∀ x ∈ C, g • x ∈ C}
    {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B} {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (h1 : 𝒬 (ofSets B A hB hA)) (h2 : 𝒬 (ofSets C B hC hB)) :
    𝒬 (ofSets C A hC hA) := by
  refine h𝒬.triple (ofSets C A hC hA) {x : C | x.1 ∈ B} (fun g x hx => hB g x.1 hx)
    (fun x hx => hAB hx) ((h𝒬.iff_of_iso ?_).2 h1) h2
  exact
    { hom := ⟨⟨fun x => ⟨x.1.1, x.2⟩, continuous_induced_rng.2 (Continuous.comp
          (g := (Subtype.val : C → X)) continuous_subtype_val
          (continuous_subtype_val (X := C)))⟩, fun _ _ => rfl, fun hx => hx⟩
      inv := ⟨⟨fun x => ⟨⟨x.1, hBC x.2⟩, x.2⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- **Invariance under deformation.** If a `G`-homotopy starting at the identity deforms the pair
`(B, A)` within itself into the subset `V ⊆ B`, preserving `V`, then `(V, A ∩ V)` and `(B, A)` are
equivalent. -/
theorem iff_of_deform {B A V : Set X} {hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B}
    {hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A} {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} (hVB : V ⊆ B)
    (H : unitInterval × B → X) (hH : Continuous H) (h0 : ∀ x, H (0, x) = x.1)
    (hHG : ∀ t (g : G) (x : B), H (t, ⟨g • x.1, hB g x.1 x.2⟩) = g • H (t, x))
    (hHB : ∀ t x, H (t, x) ∈ B) (hHA : ∀ t (x : B), x.1 ∈ A → H (t, x) ∈ A)
    (hHV : ∀ t (x : B), x.1 ∈ V → H (t, x) ∈ V) (h1 : ∀ x, H (1, x) ∈ V) :
    𝒬 (ofSets V A hV hA) ↔ 𝒬 (ofSets B A hB hA) := by
  let i : ofSets V A hV hA ⟶ ofSets B A hB hA :=
    ofSetsMap (inclusion hVB) (continuous_inclusion hVB) (fun _ _ => rfl) fun _ hx => hx
  let r : ofSets B A hB hA ⟶ ofSets V A hV hA :=
    ofSetsMap (fun x => ⟨H (1, x), h1 x⟩) (by fun_prop) (hHG 1) (hHA 1)
  have H1 : GHomotopic (𝟙 _) (r ≫ i) :=
    ⟨⟨⟨fun p : B × unitInterval => (⟨H (p.2, p.1), hHB p.2 p.1⟩ : B),
        (hH.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _⟩,
      fun g x => Subtype.ext (hHG x.2 g x.1), fun {x} hx => hHA x.2 x.1 hx⟩,
      hom_ext fun x => Subtype.ext (h0 x), hom_ext fun x => rfl⟩
  have H2 : GHomotopic (𝟙 _) (i ≫ r) :=
    ⟨⟨⟨fun p : V × unitInterval => (⟨H (p.2, inclusion hVB p.1), hHV p.2 _ p.1.2⟩ : V),
        (hH.comp (continuous_snd.prodMk ((continuous_inclusion hVB).comp
          continuous_fst))).subtype_mk _⟩,
      fun g x => Subtype.ext (hHG x.2 g (inclusion hVB x.1)), fun {x} hx => hHA x.2 _ hx⟩,
      hom_ext fun x => Subtype.ext (h0 _), hom_ext fun x => rfl⟩
  exact ⟨h𝒬.homotopy i r H2.symm H1.symm, h𝒬.homotopy r i H1.symm H2.symm⟩

/-- Excision for two invariant sets, open in the ambient space: `(U, U ∩ V)` and `(U ∪ V, V)` are
equivalent. -/
theorem excision_open {U V : Set X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {hUV : ∀ (g : G), ∀ x ∈ U ∪ V, g • x ∈ U ∪ V}
    (hUo : IsOpen U) (hVo : IsOpen V) :
    𝒬 (ofSets U V hU hV) ↔ 𝒬 (ofSets (U ∪ V) V hUV hV) := by
  let P := ofSets (U ∪ V) V hUV hV
  let A : Set P.carrier := {x | x.1 ∉ U}
  have hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A := fun g x hx hgx => hx (by
    simpa using hU g⁻¹ _ (show g • x.1 ∈ U from hgx))
  have hAc : IsClosed A := (hUo.preimage continuous_subtype_val).isClosed_compl
  have hPo : IsOpen P.sub := hVo.preimage continuous_subtype_val
  refine Iff.trans (h𝒬.iff_of_iso ?_) (h𝒬.excision P A hA ?_)
  · exact
      { hom := ⟨⟨fun x => ⟨⟨x.1, .inl x.2⟩, fun h => h x.2⟩,
            (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx⟩
        inv := ⟨⟨fun x => ⟨x.1.1, not_not.1 x.2⟩, continuous_induced_rng.2 (Continuous.comp
            (g := (Subtype.val : ↥(U ∪ V) → X)) continuous_subtype_val
            (continuous_subtype_val (X := ↥(U ∪ V))))⟩, fun _ _ => rfl, fun hx => hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  · rw [hAc.closure_eq, hPo.interior_eq]
    exact fun x hx => x.2.resolve_left hx

/-- **The Mayer–Vietoris argument**: a class containing the open invariant sets `U`, `V` and
`U ∩ V` contains `U ∪ V`. -/
theorem union {U V : Set X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {hUV : ∀ (g : G), ∀ x ∈ U ∪ V, g • x ∈ U ∪ V}
    {hI : ∀ (g : G), ∀ x ∈ U ∩ V, g • x ∈ U ∩ V}
    (hUo : IsOpen U) (hVo : IsOpen V) (h1 : 𝒬 (ofSets U ∅ hU fun _ _ hx => hx.elim))
    (h2 : 𝒬 (ofSets V ∅ hV fun _ _ hx => hx.elim))
    (h12 : 𝒬 (ofSets (U ∩ V) ∅ hI fun _ _ hx => hx.elim)) :
    𝒬 (ofSets (U ∪ V) ∅ hUV fun _ _ hx => hx.elim) := by
  refine h𝒬.space_sets subset_union_right h2 ((h𝒬.excision_open hUo hVo (hU := hU)).1 ?_)
  exact (h𝒬.iff_congr_sub (A := U ∩ V) (hA := hI) fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩).1
    (h𝒬.pair_sets inter_subset_left h12 h1)

end Sets

end ExcisiveClass

end TopComb
