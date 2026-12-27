module

public import TopComb.Arrangement.StrataCohomology
public import TopComb.Cech.ManifoldSingularLadder

/-!
# Maps of pairs in Čech cohomology

* `TopComb.EquivariantGM.pairPull`: the linear map `Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` of a continuous map
  `f : (X, A) → (Y, B)`, with the rules for compositions.
* `TopComb.Cech.bijective_pairRestrict_pi`: for finitely many disjoint closed sets `F j` that cover
  `X`, the restrictions `Ȟⁿ(X, A; M) → ∏ Ȟⁿ(F j, A ∩ F j; M)` form a bijection.
* `TopComb.EquivariantGM.pairPull_eq_of_eqOn`: two maps `f₀, f₁ : (X, A) → (Y, B)` that agree on the
  part of `A` outside a closed set `D ⊆ A` and map `D` to `B' ⊆ B` induce the same map on the
  classes of `Ȟⁿ(Y, B; M)` that vanish in `Ȟⁿ(Y, B'; M)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

namespace TopComb.EquivariantGM

open Cech

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The map of a map of pairs** `f : (X, A) → (Y, B)` in Čech cohomology, as a linear map
`Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)`. -/
def pairPull (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) :
    cohomology PUnit.{1} Y B M n →ₗ[R] cohomology PUnit.{1} X A M n :=
  (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (punit_equivariant _) h).hom

variable {M n}

/-- Compositions of maps of pairs. -/
theorem pairPull_pairPull {f : C(X, Y)} {g : C(Y, Z)} {k : C(X, Z)} (hk : ∀ x, g (f x) = k x)
    {A : Set X} {B : Set Y} {C : Set Z} (hf : MapsTo f A B) (hg : MapsTo g B C)
    (hk' : MapsTo k A C) (z : cohomology PUnit.{1} Z C M n) :
    pairPull M n f hf (pairPull M n g hg z) = pairPull M n k hk' z :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_eq (G := PUnit.{1})
    (k := .rel) (M := M) (n := n) f.continuous (punit_equivariant _) g.continuous
    (punit_equivariant _) k.continuous (punit_equivariant _) hk hf hg hk')) z).symm

/-- A map of pairs that is the identity induces the identity. -/
theorem pairPull_id {f : C(X, X)} (hf : ∀ x, f x = x) {A : Set X} (h : MapsTo f A A)
    (z : cohomology PUnit.{1} X A M n) : pairPull M n f h z = z := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext hf
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id (G := PUnit.{1})
    (k := .rel) (M := M) (n := n) continuous_id (punit_equivariant _) h)) z

/-- The restriction from a larger to a smaller subspace is the map of the identity. -/
theorem restrictMap_eq_pairPull {A B : Set X} (h : A ⊆ B) (z : cohomology PUnit.{1} X B M n) :
    (restrictMap M n h).hom z = pairPull M n (ContinuousMap.id X) h z :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_id_eq_cohomologyMapOfSubset M n _ _)).symm z

/-- A homeomorphism of pairs induces a bijection. -/
theorem bijective_pairPull_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : MapsTo e A B) (h' : MapsTo e.symm B A) :
    Function.Bijective (pairPull M n (e : C(X, Y)) h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨pairPull M n (e.symm : C(Y, X)) h', fun z => ?_,
    fun z => ?_⟩
  · exact (pairPull_pairPull (k := ContinuousMap.id Y) (fun y => e.apply_symm_apply y) _ _
      (mapsTo_id B) z).trans (pairPull_id (fun _ => rfl) _ z)
  · exact (pairPull_pairPull (k := ContinuousMap.id X) (fun y => e.symm_apply_apply y) _ _
      (mapsTo_id A) z).trans (pairPull_id (fun _ => rfl) _ z)

variable (M n) in
/-- The restriction `Ȟⁿ(X, A; M) → Ȟⁿ(F, A ∩ F; M)` to a subset `F`. -/
def pairRestrict (F A : Set X) : cohomology PUnit.{1} X A M n →ₗ[R]
    cohomology PUnit.{1} F (Subtype.val ⁻¹' A) M n :=
  pairPull M n ⟨Subtype.val, continuous_subtype_val⟩ fun _ h => h

/-! ### Pairs of subspaces -/

variable (M n) in
/-- The map of a map of triples `f : (X, A, A') → (Y, B, B')` on the groups of the pairs
`Ȟⁿ_Y(B, B'; M) → Ȟⁿ_X(A, A'; M)`. -/
def innerPull (f : C(X, Y)) {A A' : Set X} {B B' : Set Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : MapsTo f A B) (h' : MapsTo f A' B') :
    cohomologyIn PUnit.{1} Y hB M n →ₗ[R] cohomologyIn PUnit.{1} X hA M n :=
  (cohomologyInMap (G := PUnit.{1}) .rel M n f.continuous (punit_equivariant _) hA hB h h').hom

/-- Compositions of maps of triples. -/
theorem innerPull_innerPull {f : C(X, Y)} {g : C(Y, Z)} {k : C(X, Z)} (hk : ∀ x, g (f x) = k x)
    {A A' : Set X} {B B' : Set Y} {C C' : Set Z} {hA : A' ⊆ A} {hB : B' ⊆ B} {hC : C' ⊆ C}
    (hf : MapsTo f A B) (hf' : MapsTo f A' B') (hg : MapsTo g B C) (hg' : MapsTo g B' C')
    (h₁ : MapsTo k A C) (h₂ : MapsTo k A' C') (z : cohomologyIn PUnit.{1} Z hC M n) :
    innerPull M n f hA hB hf hf' (innerPull M n g hB hC hg hg' z) =
      innerPull M n k hA hC h₁ h₂ z :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp_eq (G := PUnit.{1})
    (k := .rel) (M := M) (n := n) f.continuous (punit_equivariant _) g.continuous
    (punit_equivariant _) k.continuous (punit_equivariant _) hk hA hB hC hf hf' hg hg' h₁ h₂))
    z).symm

/-- Maps of triples commute with the connecting maps. -/
theorem pairPull_connecting (f : C(X, Y)) {A A' : Set X} {B B' : Set Y} (hA : A' ⊆ A)
    (hB : B' ⊆ B) (h : MapsTo f A B) (h' : MapsTo f A' B') (y : cohomologyIn PUnit.{1} Y hB M n) :
    pairPull M (n + 1) f h ((cohomologyInConnecting PUnit.{1} .rel hB M n).hom y) =
      (cohomologyInConnecting PUnit.{1} .rel hA M n).hom (innerPull M n f hA hB h h' y) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
      (hBA := hA) (hBA' := hB) f.continuous (punit_equivariant _) h h')) y).symm

/-! ### Finite disjoint unions -/

/-- For `F ⊆ C ⊆ X` the restriction to `F` is the restriction to `C`, followed by the restriction to
the subset `F` of `C`. -/
theorem exists_equiv_pairRestrict {F C A : Set X} (h : F ⊆ C) :
    ∃ e : cohomology PUnit.{1} F (Subtype.val ⁻¹' A) M n ≃ₗ[R] cohomology PUnit.{1}
        ↥(Subtype.val ⁻¹' F : Set ↥C) (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C)) M n,
      ∀ x : cohomology PUnit.{1} X A M n, e (pairRestrict M n F A x) =
        pairRestrict M n (Subtype.val ⁻¹' F : Set ↥C) (Subtype.val ⁻¹' A)
          (pairRestrict M n C A x) := by
  let e := preimageValHomeomorphOfSubset h
  have h₁ : MapsTo e (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C)) (Subtype.val ⁻¹' A) :=
    fun _ h => h
  have h₂ : MapsTo e.symm (Subtype.val ⁻¹' A)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C)) := fun _ h => h
  refine ⟨LinearEquiv.ofBijective _ (bijective_pairPull_homeomorph e h₁ h₂), fun x => ?_⟩
  let k : C(↥(Subtype.val ⁻¹' F : Set ↥C), X) := ⟨fun y => y.1.1, by fun_prop⟩
  have hk : MapsTo k (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C)) A := fun _ h => h
  exact (pairPull_pairPull (k := k) (fun _ => rfl) _ _ hk x).trans
    (pairPull_pairPull (k := k) (fun _ => rfl) _ _ hk x).symm

/-- **Finite disjoint unions of closed sets**: for finitely many pairwise disjoint closed sets `F j`
that cover the paracompact Hausdorff space `X`, and `A` closed, the restrictions
`Ȟⁿ(X, A; M) → ∏ Ȟⁿ(F j, A ∩ F j; M)` form a bijection. -/
theorem bijective_pairRestrict_pi {ι : Type*} (s : Finset ι) :
    ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (F : ι → Set X) {A : Set X},
      IsClosed A → (∀ j ∈ s, IsClosed (F j)) → (s : Set ι).PairwiseDisjoint F →
      (⋃ j ∈ s, F j) = univ → Function.Bijective
        (LinearMap.pi fun j : s => pairRestrict M n (F j) A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro X _ _ _ F A _ _ _ hcov
    have : IsEmpty X := ⟨fun y => by simpa using (hcov.symm ▸ mem_univ y : y ∈ ⋃ j ∈ (∅ :
      Finset ι), F j)⟩
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) A .rel M n
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun f => ⟨0, funext fun j => absurd j.2 (Finset.notMem_empty _)⟩⟩
  | insert a s ha ih =>
    intro X _ _ _ F A hA hF hdisj hcov
    set C : Set X := ⋃ j ∈ s, F j with hCdef
    have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
    have hC : IsClosed C :=
      isClosed_biUnion_finset fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hcov' : F a ∪ C = univ := by
      rw [← hcov, Finset.set_biUnion_insert]
    have hdisj' : F a ∩ C = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hya, hyC⟩ => ?_
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyC
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact (hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) hne).le_bot
        ⟨hya, hyj⟩
    have : ParacompactSpace ↥C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
    have hi := ih (X := ↥C) (fun j => Subtype.val ⁻¹' F j)
      (hA.preimage continuous_subtype_val)
      (fun j hj => (hF j (Finset.mem_insert_of_mem hj)).preimage continuous_subtype_val)
      (fun i hi j hj hij => ((hdisj (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_of_mem hj) hij).preimage _))
      (by
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 y.2
        exact mem_iUnion₂.2 ⟨j, hj, hy⟩)
    have hm := bijective_mvToProd_of_disjoint hA hFa hC hcov' M hdisj' n
    have hjC : ∀ j : s, F j ⊆ C := fun j => subset_biUnion_of_mem (u := F) j.2
    choose e he using fun j : s => exists_equiv_pairRestrict (M := M) (n := n) (A := A) (hjC j)
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have hx' : ∀ j : ↥(insert a s), pairRestrict M n (F j) A x = 0 := fun j => congrFun hx j
      refine (injective_iff_map_eq_zero _).1 hm.1 x (Prod.ext
        (hx' ⟨a, Finset.mem_insert_self a s⟩) ?_)
      refine (injective_iff_map_eq_zero _).1 hi.1 _ (funext fun j => ?_)
      refine (he j x).symm.trans ?_
      rw [hx' ⟨j, Finset.mem_insert_of_mem j.2⟩, map_zero]
      rfl
    · intro f
      obtain ⟨y, hy⟩ := hi.2 fun j => e j
        (f ⟨j, Finset.mem_insert_of_mem j.2⟩)
      obtain ⟨x, hx⟩ := hm.2 (f ⟨a, Finset.mem_insert_self a s⟩, y)
      refine ⟨x, funext fun j => ?_⟩
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact congrArg Prod.fst hx
      · refine (e ⟨j, hj'⟩).injective ((he ⟨j, hj'⟩ x).trans ?_)
        have h₂ : pairRestrict M n C A x = y := congrArg Prod.snd hx
        rw [h₂]
        exact congrFun hy ⟨j, hj'⟩

/-! ### Maps that agree on a part of the subspace -/

section Agree

variable [T2Space X] [ParacompactSpace X] {A D N : Set X} {B B' : Set Y}

/-- **Two maps of pairs that agree on a part of the subspace.** Let `f₀, f₁ : (X, A) → (Y, B)` be
maps, `B' ⊆ B`, and let `D ⊆ A` and `N` be closed with `A ⊆ D ∪ N`, such that `f₀` and `f₁` map `D`
to `B'` and agree on `N`. Then `f₀^* w = f₁^* w` for all `w ∈ Ȟⁿ(Y, B; M)` that vanish in
`Ȟⁿ(Y, B'; M)`. -/
theorem pairPull_eq_of_eqOn (f₀ f₁ : C(X, Y)) (hB : B' ⊆ B) (hD : IsClosed D) (hN : IsClosed N)
    (hA : IsClosed A) (hDA : D ⊆ A) (hAN : A ⊆ D ∪ N) (h₀ : MapsTo f₀ A B) (h₁ : MapsTo f₁ A B)
    (hD₀ : MapsTo f₀ D B') (hD₁ : MapsTo f₁ D B') (h : EqOn f₀ f₁ N)
    (w : cohomology PUnit.{1} Y B M n)
    (hw : pairPull M n (ContinuousMap.id Y) (A := B') hB w = 0) :
    pairPull M n f₀ h₀ w = pairPull M n f₁ h₁ w := by
  have hw' : (cohomologyMapOfSubset PUnit.{1} .rel hB M n).hom w = 0 :=
    (restrictMap_eq_pairPull hB w).trans hw
  cases n with
  | zero =>
    have : w = 0 := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel hB M
      (hw'.trans (map_zero _).symm)
    rw [this, map_zero, map_zero]
  | succ m =>
    obtain ⟨y, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hB M m w).1 hw'
    rw [pairPull_connecting f₀ hDA hB h₀ hD₀, pairPull_connecting f₁ hDA hB h₁ hD₁]
    congr 1
    have hcl : IsClosed (A ∩ N) := hA.inter hN
    have h₃ : (A ∩ N) ∩ D ⊆ A ∩ N := inter_subset_left
    -- excision for `A = (A ∩ N) ∪ D`
    have i₁ : MapsTo (ContinuousMap.id X) (A ∩ N) A := inter_subset_left
    have i₂ : MapsTo (ContinuousMap.id X) ((A ∩ N) ∩ D) D := inter_subset_right
    have hex : Function.Injective (innerPull M m (ContinuousMap.id X) h₃ hDA i₁ i₂) :=
      (bijective_cohomologyInMap_excision M m (A₁ := A) (B₁ := D) (A₂ := A ∩ N)
        (B₂ := (A ∩ N) ∩ D) hcl hD hDA inter_subset_left inter_subset_left inter_subset_right
        (fun x hx => (hAN hx).elim Or.inr fun h => Or.inl ⟨hx, h⟩) subset_rfl).1
    -- after a further restriction to the closed subspace `A ∩ N` the maps agree
    let j : C(↥(A ∩ N), X) := ⟨Subtype.val, continuous_subtype_val⟩
    let S : Set ↥(A ∩ N) := j ⁻¹' ((A ∩ N) ∩ D)
    have j₁ : MapsTo j univ (A ∩ N) := fun y _ => y.2
    have j₂ : MapsTo j S ((A ∩ N) ∩ D) := fun _ h => h
    have hj : Function.Injective (innerPull M m j (subset_univ S) h₃ j₁ j₂) :=
      (bijective_cohomologyInMap_of_isClosedEmbedding M m (g := j)
        hcl.isClosedEmbedding_subtypeVal (S := A ∩ N) (B := (A ∩ N) ∩ D)
        Subtype.range_coe h₃ (B' := S) rfl).1
    refine hex (hj ?_)
    let k : C(↥(A ∩ N), Y) := f₀.comp j
    have k₁ : MapsTo k univ B := fun y _ => h₀ y.2.1
    have k₂ : MapsTo k S B' := fun y hy => hD₀ hy.2
    have key : ∀ (f : C(X, Y)) (hf : MapsTo f A B) (hf' : MapsTo f D B') (_ : ∀ y, f (j y) = k y),
        innerPull M m j (subset_univ S) h₃ j₁ j₂ (innerPull M m (ContinuousMap.id X) h₃ hDA i₁ i₂
          (innerPull M m f hDA hB hf hf' y)) = innerPull M m k (subset_univ S) hB k₁ k₂ y := by
      intro f hf hf' hk
      exact (congrArg _ (innerPull_innerPull (k := f) (fun _ => rfl) i₁ i₂ hf hf' (hf.comp i₁)
        (hf'.comp i₂) y)).trans (innerPull_innerPull (k := k) hk j₁ j₂ (hf.comp i₁) (hf'.comp i₂)
          k₁ k₂ y)
    exact (key f₀ h₀ hD₀ fun _ => rfl).trans (key f₁ h₁ hD₁ fun y => (h y.2.2).symm).symm

end Agree

end TopComb.EquivariantGM
