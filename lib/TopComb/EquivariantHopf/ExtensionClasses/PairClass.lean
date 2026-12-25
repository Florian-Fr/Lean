module

public import TopComb.EquivariantHopf.CircleTargets.FreePair

/-!
# The relative class of two maps that agree on a subspace

Let `B` be a subspace of `U` and let `f, g : U → V` agree on `B`. The difference of the induced maps
of singular chains factors through the chains of the pair `(U, B)`. Hence every class
`v ∈ Hⁿ(V; ℤ)` has a relative pullback `(f - g)^* v ∈ Hⁿ(U, B; ℤ)`. For `(n - 1)`-connected `V` with
`πₙ V ≅ ℤ` and a generator `v`, this is the class `ωⁿ(f, g)` of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer,
1996, p. 102.

* `TopComb.integralPairCohomology`, `TopComb.pairToSpace`, `TopComb.pairPullback`: the groups
  `Hⁿ(U, B; ℤ)`, the map `j^* : Hⁿ(U, B) → Hⁿ(U)` and the pullbacks.
* `TopComb.differenceClass`: the relative class.
* `TopComb.pairToSpace_differenceClass`: `j^* (f - g)^* v = f^* v - g^* v`
  (Proposition 5.3, p. 102).
* `TopComb.differenceClass_add`, `TopComb.differenceClass_transport`,
  `TopComb.differenceClass_comp`, `TopComb.differenceClass_postcomp`: additivity, invariance under
  homotopies that agree on `B`, and naturality.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex.PairDifference

attribute [local instance 2000] ModuleCat.instLinear

/-! ### Pairs -/

namespace Fundamental

variable {Y : Type} [TopologicalSpace Y] {P Q : TopPair.{0}} {n : ℕ}

/-- The pullback of a class along the difference of two maps that agree on the subspace of a
pair. -/
def differencePull (f g : P.fst ⟶ TopCat.of Y) (h : P.map ≫ f = P.map ≫ g) (n : ℕ) :
    integralCohomology Y n →ₗ[ℤ] P.singularCohomology Z ℤ Z n :=
  (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ Z).map (chains ℤ P f g h).op) n).hom

theorem differencePull_classOf (e : homology Z (TopCat.of Y) n ⟶ Z)
    {f g : P.fst ⟶ TopCat.of Y} (h : P.map ≫ f = P.map ≫ g) :
    differencePull f g h n (classOf (n := n) (T := TopCat.of Y) (R := Z) e) =
      relativePull (n := n) e h :=
  rfl

/-- In absolute cohomology the relative pullback is the difference of the pullbacks. -/
theorem π_differencePull {f g : P.fst ⟶ TopCat.of Y} (h : P.map ≫ f = P.map ≫ g)
    (v : integralCohomology Y n) :
    P.singularCohomologyπ Z ℤ Z n (differencePull f g h n v) =
      TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) f n v -
        TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) g n v := by
  have he := congrArg (HomologicalComplex.homologyMap · n) (difference_cochains Z h)
  rw [HomologicalComplex.homologyMap_comp] at he
  have hs := HomologicalComplex.homologyMap_sub
    (TopCat.singularCochainComplexMap (R := Z) (k := ℤ) (M := Z) f)
    (TopCat.singularCochainComplexMap g) n
  exact ConcreteCategory.congr_hom (he.trans hs) v

/-- Naturality of the relative pullback in the pair. -/
theorem differencePull_precomp (φ : P ⟶ Q) {f g : Q.fst ⟶ TopCat.of Y}
    (h : Q.map ≫ f = Q.map ≫ g) {a b : P.fst ⟶ TopCat.of Y} (e : P.map ≫ a = P.map ≫ b)
    (ha : TopPair.Hom.fst φ ≫ f = a) (hb : TopPair.Hom.fst φ ≫ g = b)
    (v : integralCohomology Y n) :
    TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) φ n (differencePull f g h n v) =
      differencePull a b e n v := by
  have h1 := congrArg (fun c ↦ HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ Z).map (Quiver.Hom.op c)) n)
    (precomp ℤ φ f g h a b e ha hb)
  rw [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp] at h1
  exact ConcreteCategory.congr_hom h1 v

/-- Naturality of the relative pullback in the target. -/
theorem differencePull_postcomp {Y' : Type} [TopologicalSpace Y'] (ψ : C(Y, Y'))
    {f g : P.fst ⟶ TopCat.of Y} (h : P.map ≫ f = P.map ≫ g)
    (h' : P.map ≫ f ≫ TopCat.ofHom ψ = P.map ≫ g ≫ TopCat.ofHom ψ)
    (v : integralCohomology Y' n) :
    differencePull (f ≫ TopCat.ofHom ψ) (g ≫ TopCat.ofHom ψ) h' n v =
      differencePull f g h n (integralPullback ψ n v) := by
  have h0 : chains ℤ P (f ≫ TopCat.ofHom ψ) (g ≫ TopCat.ofHom ψ) h' =
      chains ℤ P f g h ≫ SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ψ)) Z := by
    erw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ ℤ)), ← Category.assoc, π_chains,
      π_chains, Preadditive.sub_comp, RelGCWComplex.chainComplexMap_comp_chainComplexMap,
      RelGCWComplex.chainComplexMap_comp_chainComplexMap]
    rfl
  have h1 := congrArg (fun c ↦ HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ Z).map (Quiver.Hom.op c)) n) h0
  rw [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp] at h1
  exact ConcreteCategory.congr_hom h1 v

/-- The relative pullbacks of three maps that agree on the subspace add up. -/
theorem differencePull_add {f g k : P.fst ⟶ TopCat.of Y} (h : P.map ≫ f = P.map ≫ g)
    (h' : P.map ≫ g = P.map ≫ k) (v : integralCohomology Y n) :
    differencePull f k (h.trans h') n v = differencePull f g h n v + differencePull g k h' n v := by
  have h0 : chains ℤ P f k (h.trans h') = chains ℤ P f g h + chains ℤ P g k h' := by
    erw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of ℤ ℤ)), Preadditive.comp_add,
      π_chains, π_chains, π_chains]
    exact (sub_add_sub_cancel _ _ _).symm
  have h1 := congrArg (fun c ↦ HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ Z).map (Quiver.Hom.op c)) n) h0
  rw [op_add, Functor.map_add, HomologicalComplex.homologyMap_add] at h1
  exact ConcreteCategory.congr_hom h1 v

/-- Two homotopies with the same restriction to the subspace preserve the relative pullback. -/
theorem differencePull_transport {f g f' g' : P.fst ⟶ TopCat.of Y}
    (he : P.map ≫ f = P.map ≫ g) (he' : P.map ≫ f' = P.map ≫ g')
    (F : f.hom.Homotopy f'.hom) (H : g.hom.Homotopy g'.hom)
    (h : ∀ t (x : P.snd), F (t, P.map x) = H (t, P.map x)) (v : integralCohomology Y n) :
    differencePull f g he n v = differencePull f' g' he' n v := by
  let a : (productPair P).fst ⟶ TopCat.of Y := TopCat.ofHom F.toContinuousMap
  let b : (productPair P).fst ⟶ TopCat.of Y := TopCat.ofHom H.toContinuousMap
  have e : (productPair P).map ≫ a = (productPair P).map ≫ b := by
    ext z
    rcases z with ⟨⟨t, y⟩, x, hx⟩
    change P.map x = y at hx
    subst y
    exact h t x
  rw [← differencePull_precomp (endAt P 0) e he (by ext x; exact F.map_zero_left x)
      (by ext x; exact H.map_zero_left x) v,
    ← differencePull_precomp (endAt P 1) e he' (by ext x; exact F.map_one_left x)
      (by ext x; exact H.map_one_left x) v]
  exact ConcreteCategory.congr_hom ((endsHomotopy P).congr_singularCohomologyMap Z ℤ Z (n := n)) _

end Fundamental

/-! ### Subspaces -/

section Subspace

variable {U U' U'' V V' : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace U'']
  [TopologicalSpace V] [TopologicalSpace V'] {B : Set U} {B' : Set U'} {B'' : Set U''} {n : ℕ}

/-- The integral cohomology group `Hⁿ(U, B; ℤ)` of a space and a subspace. -/
abbrev integralPairCohomology (B : Set U) (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopPair.ofSubset (X := TopCat.of U) B).singularCohomology Z ℤ Z n

/-- The map `j^* : Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)`. -/
def pairToSpace (B : Set U) (n : ℕ) : integralPairCohomology B n →ₗ[ℤ] integralCohomology U n :=
  ((TopPair.ofSubset (X := TopCat.of U) B).singularCohomologyπ Z ℤ Z n).hom

/-- The pullback `f^* : Hⁿ(U, B; ℤ) → Hⁿ(U', B'; ℤ)` along a map of pairs. -/
def pairPullback (f : C(U', U)) (hf : MapsTo f B' B) (n : ℕ) :
    integralPairCohomology B n →ₗ[ℤ] integralPairCohomology B' n :=
  (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
    (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n).hom

theorem pairPullback_id (h : MapsTo (ContinuousMap.id U) B B) (u : integralPairCohomology B n) :
    pairPullback (ContinuousMap.id U) h n u = u := by
  have h1 := TopPair.singularCohomologyMap_id (R := Z) (k := ℤ) (M := Z)
    (TopPair.ofSubset (X := TopCat.of U) B) n
  rw [← TopPair.ofSubsetMap_id h] at h1
  exact ConcreteCategory.congr_hom h1 u

theorem pairPullback_comp (f : C(U', U)) (hf : MapsTo f B' B) (g : C(U'', U'))
    (hg : MapsTo g B'' B') (u : integralPairCohomology B n) :
    pairPullback (f.comp g) (hf.comp hg) n u = pairPullback g hg n (pairPullback f hf n u) := by
  have h1 := TopPair.singularCohomologyMap_comp (R := Z) (k := ℤ) (M := Z)
    (TopPair.ofSubsetMap (TopCat.ofHom g) hg) (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n
  rw [← TopPair.ofSubsetMap_comp (TopCat.ofHom g) (TopCat.ofHom f) hg hf (hf.comp hg)] at h1
  exact ConcreteCategory.congr_hom h1 u

theorem pairToSpace_pairPullback (f : C(U', U)) (hf : MapsTo f B' B)
    (u : integralPairCohomology B n) :
    pairToSpace B' n (pairPullback f hf n u) = integralPullback f n (pairToSpace B n u) := by
  have h1 := TopPair.singularCohomologyπ_naturality (R := Z) (k := ℤ) (M := Z)
    (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n
  rw [TopPair.ofSubsetMap_fst] at h1
  exact (ConcreteCategory.congr_hom h1 u).symm

/-- If `Hⁿ(B; ℤ) = 0`, the map `j^* : Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)` is onto. -/
theorem pairToSpace_surjective (h : IsZero (integralCohomology B n)) :
    Function.Surjective (pairToSpace B n) := by
  intro u
  have hx := (TopPair.ofSubset (X := TopCat.of U) B).singularCohomology_exact_space Z ℤ Z n
  refine (ShortComplex.moduleCat_exact_iff _).1 hx u ?_
  have := ModuleCat.subsingleton_of_isZero h
  exact Subsingleton.elim (α := integralCohomology B n) _ _

variable {f g k : C(U, V)}

theorem subset_map_eq (h : EqOn f g B) :
    (TopPair.ofSubset (X := TopCat.of U) B).map ≫ TopCat.ofHom f =
      (TopPair.ofSubset (X := TopCat.of U) B).map ≫ TopCat.ofHom g := by
  ext x
  exact h x.2

/-- The **relative class** `(f - g)^* v ∈ Hⁿ(U, B; ℤ)` of two maps `f, g : U → V` that agree on `B`,
for `v ∈ Hⁿ(V; ℤ)`. -/
def differenceClass (h : EqOn f g B) (v : integralCohomology V n) : integralPairCohomology B n :=
  differencePull (P := TopPair.ofSubset (X := TopCat.of U) B) (TopCat.ofHom f) (TopCat.ofHom g)
    (subset_map_eq h) n v

/-- **Proposition 5.3, p. 102.** `f^* v - g^* v = j^* (f - g)^* v`. -/
theorem pairToSpace_differenceClass (h : EqOn f g B) (v : integralCohomology V n) :
    pairToSpace B n (differenceClass h v) = integralPullback f n v - integralPullback g n v :=
  π_differencePull (subset_map_eq h) v

theorem differenceClass_add (h : EqOn f g B) (h' : EqOn g k B) (v : integralCohomology V n) :
    differenceClass (h.trans h') v = differenceClass h v + differenceClass h' v :=
  differencePull_add (subset_map_eq h) (subset_map_eq h') v

theorem differenceClass_self (f : C(U, V)) (v : integralCohomology V n) :
    differenceClass (B := B) (fun _ _ ↦ rfl : EqOn f f B) v = 0 :=
  left_eq_add.1 (differenceClass_add (B := B) (fun _ _ ↦ rfl : EqOn f f B)
    (fun _ _ ↦ rfl : EqOn f f B) v)

theorem differenceClass_symm (h : EqOn f g B) (v : integralCohomology V n) :
    differenceClass h.symm v = -differenceClass h v :=
  eq_neg_of_add_eq_zero_left ((differenceClass_add h.symm h v).symm.trans
    (differenceClass_self g v))

/-- Two homotopies that agree on `B` preserve the relative class. -/
theorem differenceClass_transport {f' g' : C(U, V)} (h : EqOn f g B) (h' : EqOn f' g' B)
    (F : f.Homotopy f') (H : g.Homotopy g') (hFH : ∀ t, ∀ x ∈ B, F (t, x) = H (t, x))
    (v : integralCohomology V n) : differenceClass h v = differenceClass h' v :=
  differencePull_transport (P := TopPair.ofSubset (X := TopCat.of U) B) (subset_map_eq h)
    (subset_map_eq h') F H (fun t x ↦ hFH t x.1 x.2) v

/-- The relative class vanishes for maps that are homotopic relative to `B`. -/
theorem differenceClass_eq_zero_of_homotopicRel (h : EqOn f g B) (hr : f.HomotopicRel g B)
    (v : integralCohomology V n) : differenceClass h v = 0 := by
  obtain ⟨F⟩ := hr
  rw [← differenceClass_self (B := B) g v]
  exact differenceClass_transport h _ F.toHomotopy (.refl g)
    (fun t x hx ↦ (F.eq_fst t hx).trans (h hx)) v

/-- Naturality of the relative class in the pair. -/
theorem differenceClass_comp (φ : C(U', U)) (hφ : MapsTo φ B' B) (h : EqOn f g B)
    (h' : EqOn (f.comp φ) (g.comp φ) B') (v : integralCohomology V n) :
    differenceClass h' v = pairPullback φ hφ n (differenceClass h v) :=
  (differencePull_precomp (TopPair.ofSubsetMap (TopCat.ofHom φ) hφ) (subset_map_eq h)
    (subset_map_eq h') (by rw [TopPair.ofSubsetMap_fst]; rfl)
    (by rw [TopPair.ofSubsetMap_fst]; rfl) v).symm

/-- Naturality of the relative class in the target. -/
theorem differenceClass_postcomp (ψ : C(V, V')) (h : EqOn f g B)
    (h' : EqOn (ψ.comp f) (ψ.comp g) B) (v : integralCohomology V' n) :
    differenceClass h' v = differenceClass h (integralPullback ψ n v) :=
  differencePull_postcomp (P := TopPair.ofSubset (X := TopCat.of U) B) ψ (subset_map_eq h)
    (subset_map_eq h') v

end Subspace

end TopComb
