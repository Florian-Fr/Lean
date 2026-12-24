module

public import TopComb.Mackey.OrdinaryTheory.ExcisiveClass
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Products with a fixed `G`-space in excisive classes

Let `𝒬` be a class of pairs of `G`-spaces closed under homotopy equivalence, excision and exact
sequences (`TopComb.ExcisiveClass`), and let `Z` be a `G`-space. The pairs `(X, A)` for which
`(X × Z, A × Z)` belongs to `𝒬` form such a class again (`ExcisiveClass.productWith`).

* `GSpacePair.prodSpace Z P`: the pair `(X × Z, A × Z)` with the diagonal action, functorial in `P`
  (`GSpacePair.prodSpaceMap`) and in `Z` (`GSpacePair.prodSpaceMapRight`);
* `ExcisiveClass.productWith`: the class of pairs whose product with `Z` lies in a given class;
* `ExcisiveClass.prodSpace_iff`: equivariantly homotopy equivalent factors `Z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

namespace TopComb

universe u

variable {G : Type u} [Group G]

namespace GSpacePair

section Product

variable (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]

/-- The pair `(X × Z, A × Z)` with the diagonal action. -/
def prodSpace (P : GSpacePair G) : GSpacePair G where
  carrier := P.carrier × Z
  sub := {x | x.1 ∈ P.sub}
  smul_mem g _ hx := P.smul_mem g hx

variable {P Q : GSpacePair G}

/-- The map `(X × Z, A × Z) → (Y × Z, B × Z)` induced by a map of pairs. -/
def prodSpaceMap (f : P ⟶ Q) : prodSpace Z P ⟶ prodSpace Z Q :=
  ⟨⟨fun x => (f.toMap x.1, x.2), by fun_prop⟩, fun g x => Prod.ext (f.map_smul g x.1) rfl,
    fun hx => f.mapsTo hx⟩

variable {Z} {W : Type u} [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W]

variable (P) in
/-- The map `(X × Z, A × Z) → (X × W, A × W)` induced by a `G`-map `Z → W`. -/
def prodSpaceMapRight (f : C(Z, W)) (hf : ∀ (g : G) z, f (g • z) = g • f z) :
    prodSpace Z P ⟶ prodSpace W P :=
  ⟨⟨fun x => (x.1, f x.2), by fun_prop⟩, fun g x => Prod.ext rfl (hf g x.2), fun hx => hx⟩

theorem GHomotopic.prodSpaceMap {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    GHomotopic (prodSpaceMap Z f₀) (prodSpaceMap Z f₁) := by
  obtain ⟨F, rfl, rfl⟩ := h
  refine ⟨⟨⟨fun x => (F.toMap (x.1.1, x.2), x.1.2), ?_⟩, fun g x => ?_, fun hx => ?_⟩, rfl, rfl⟩
  · exact (F.toMap.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd)).prodMk (continuous_snd.comp continuous_fst)
  · exact Prod.ext (F.map_smul g (x.1.1, x.2)) rfl
  · exact F.mapsTo (x := (_, _)) hx

theorem GHomotopic.prodSpaceMapRight (P : GSpacePair G) {f₀ f₁ : C(Z, W)}
    (hf₀ : ∀ (g : G) z, f₀ (g • z) = g • f₀ z) (hf₁ : ∀ (g : G) z, f₁ (g • z) = g • f₁ z)
    (F : f₀.Homotopy f₁) (hF : ∀ (g : G) t z, F (t, g • z) = g • F (t, z)) :
    GHomotopic (P.prodSpaceMapRight f₀ hf₀) (P.prodSpaceMapRight f₁ hf₁) := by
  refine ⟨⟨⟨fun x => (x.1.1, F (x.2, x.1.2)), ?_⟩, fun g x => ?_, fun hx => hx⟩, ?_, ?_⟩
  · exact (continuous_fst.comp continuous_fst).prodMk
      (F.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  · exact Prod.ext rfl (hF g x.2 x.1.2)
  · exact hom_ext fun x => Prod.ext rfl (F.apply_zero x.2)
  · exact hom_ext fun x => Prod.ext rfl (F.apply_one x.2)

end Product

theorem continuous_prodSubtype {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (p : X → Prop) :
    Continuous fun x : {x // p x} × Z => (⟨(x.1.1, x.2), x.1.2⟩ : {y : X × Z // p y.1}) := by
  fun_prop

theorem continuous_subtypeProd {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (p : X → Prop) :
    Continuous fun x : {y : X × Z // p y.1} => ((⟨x.1.1, x.2⟩, x.1.2) : {x // p x} × Z) := by
  fun_prop

end GSpacePair

open GSpacePair

namespace ExcisiveClass

variable {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬) {Z W : Type u} [TopologicalSpace Z]
  [MulAction G Z] [ContinuousConstSMul G Z] [TopologicalSpace W] [MulAction G W]
  [ContinuousConstSMul G W]

include h𝒬

/-- **Products with a fixed `G`-space**: the pairs `(X, A)` such that `(X × Z, A × Z)` belongs to
a class closed under homotopy equivalence, excision and exact sequences form such a class. -/
theorem productWith (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] :
    ExcisiveClass fun P : GSpacePair G => 𝒬 (prodSpace Z P) := by
  have hs (P : GSpacePair G) :
      𝒬 (prodSpace Z ((absSub G).obj P)) ↔ 𝒬 ((absSub G).obj (prodSpace Z P)) :=
    h𝒬.iff_of_iso
      { hom := ⟨⟨fun x => ⟨(x.1.1, x.2), x.1.2⟩, continuous_prodSubtype _⟩,
          fun _ _ => rfl, fun h => h.elim⟩
        inv := ⟨⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), continuous_subtypeProd _⟩,
          fun _ _ => rfl, fun h => h.elim⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  have hx (P : GSpacePair G) :
      𝒬 (prodSpace Z ((absSpace G).obj P)) ↔ 𝒬 ((absSpace G).obj (prodSpace Z P)) :=
    h𝒬.iff_of_iso
      { hom := ⟨ContinuousMap.id (P.carrier × Z), fun _ _ => rfl, fun h => h.elim⟩
        inv := ⟨ContinuousMap.id (P.carrier × Z), fun _ _ => rfl, fun h => h.elim⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  refine ⟨fun P hP => h𝒬.refl _ (eq_univ_of_forall fun x => by
      have h : x.1 ∈ P.sub := by rw [hP]; trivial
      exact h),
    fun f h h1 h2 hP => h𝒬.homotopy (prodSpaceMap Z f) (prodSpaceMap Z h) h1.prodSpaceMap
      h2.prodSpaceMap hP, fun P A hA hAU => ?_,
        fun P h1 h2 => h𝒬.pair _ ((hs P).1 h1) ((hx P).1 h2),
    fun P h1 h2 => (hx P).2 (h𝒬.space _ ((hs P).1 h1) h2), fun P B hB hAB h1 h2 => ?_⟩
  · let A' : Set (prodSpace Z P).carrier := {x | x.1 ∈ A}
    have hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A' := fun g x hx => hA g x.1 hx
    refine Iff.trans (h𝒬.iff_of_iso ?_) (h𝒬.excision (prodSpace Z P) A' hA' ?_)
    · exact
        { hom := ⟨⟨fun x => ⟨(x.1.1, x.2), x.1.2⟩, continuous_prodSubtype _⟩,
            fun _ _ => rfl, fun h => h⟩
          inv := ⟨⟨fun x => (⟨x.1.1, x.2⟩, x.1.2),
            continuous_subtypeProd (fun x : P.carrier => x ∉ A)⟩,
            fun _ _ => rfl, fun h => h⟩
          hom_inv_id := rfl
          inv_hom_id := rfl }
    · refine (continuous_fst.closure_preimage_subset A).trans ((preimage_mono hAU).trans ?_)
      exact preimage_interior_subset_interior_preimage (f := Prod.fst) continuous_fst
  · refine h𝒬.triple (prodSpace Z P) {x | x.1 ∈ B} (fun g x hx => hB g x.1 hx)
      (fun x hx => hAB hx) ((h𝒬.iff_of_iso ?_).1 h1) h2
    exact
      { hom := ⟨⟨fun x => ⟨(x.1.1, x.2), x.1.2⟩, continuous_prodSubtype _⟩,
          fun _ _ => rfl, fun h => h⟩
        inv := ⟨⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), continuous_subtypeProd _⟩,
          fun _ _ => rfl, fun h => h⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }

/-- Equivariantly homotopy equivalent factors. -/
theorem prodSpace_iff (P : GSpacePair G) (f : C(Z, W)) (h : C(W, Z))
    (hf : ∀ (g : G) z, f (g • z) = g • f z) (hh : ∀ (g : G) w, h (g • w) = g • h w)
    (F : (h.comp f).Homotopy (ContinuousMap.id Z)) (hF : ∀ (g : G) t z, F (t, g • z) = g • F (t, z))
    (H : (f.comp h).Homotopy (ContinuousMap.id W))
    (hH : ∀ (g : G) t w, H (t, g • w) = g • H (t, w)) :
    𝒬 (prodSpace Z P) ↔ 𝒬 (prodSpace W P) := by
  have h1 := GHomotopic.prodSpaceMapRight P (f₀ := h.comp f) (f₁ := ContinuousMap.id Z)
    (fun g z => (congrArg h (hf g z)).trans (hh g _)) (fun _ _ => rfl) F hF
  have h2 := GHomotopic.prodSpaceMapRight P (f₀ := f.comp h) (f₁ := ContinuousMap.id W)
    (fun g z => (congrArg f (hh g z)).trans (hf g _)) (fun _ _ => rfl) H hH
  exact ⟨h𝒬.homotopy (P.prodSpaceMapRight f hf) (P.prodSpaceMapRight h hh) h1 h2,
    h𝒬.homotopy (P.prodSpaceMapRight h hh) (P.prodSpaceMapRight f hf) h2 h1⟩

end ExcisiveClass

end TopComb
