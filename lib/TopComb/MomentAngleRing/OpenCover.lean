module

public import TopComb.MomentAngleRing.SetGrading
public import TopComb.PolyhedralProducts.FaceRingCohomology

/-!
# The Mayer–Vietoris sequence of open subsets

For open subsets `U`, `V` of a space and `W = U ∪ V`, `I = U ∩ V`, the file states the exact
Mayer–Vietoris sequence of the cohomology groups of the subspaces, with coefficients in any
commutative ring, together with the naturality of the connecting maps for maps that respect the two
subsets.

## Main definitions and statements

* `TopComb.MomentAngleRing.degPull R f n`: the map of a continuous map in the cohomology of degree
  `n`.
* `TopComb.MomentAngleRing.connectingMap`: the connecting maps, with exactness
  (`TopComb.MomentAngleRing.connectingMap_eq_zero_iff`,
  `TopComb.MomentAngleRing.exists_connectingMap_eq_iff`) and naturality
  (`TopComb.MomentAngleRing.connectingMap_degPull`).
* `TopComb.MomentAngleRing.eq_zero_of_degPull_eq_zero`: the start of the sequence.
* `TopComb.MomentAngleRing.exists_mem_setPart_eq`: a linear map that commutes with commuting
  idempotents maps the part of the source for a set of indices onto the part of its range.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

/-! ### Linear maps and parts -/

/-- If a linear map commutes with families of commuting idempotents, then an element of the range
that lies in the part for `J` is the image of an element of the part for `J`. -/
theorem exists_mem_setPart_eq {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] {e : ι → Module.End R M}
    {e' : ι → Module.End R N} (hidem : ∀ i, e i * e i = e i) (hcomm : ∀ i j, Commute (e i) (e j))
    (hidem' : ∀ i, e' i * e' i = e' i) (hcomm' : ∀ i j, Commute (e' i) (e' j)) (f : M →ₗ[R] N)
    (hf : ∀ i x, f (e i x) = e' i (f x)) {J : Finset ι} (x : M) (hx : f x ∈ setPart e' J) :
    ∃ y ∈ setPart e J, f y = f x := by
  obtain ⟨p, h₁, h₂, -, -⟩ := exists_projection hidem hcomm
  obtain ⟨q, -, -, h₃, h₄⟩ := exists_projection hidem' hcomm'
  refine ⟨p J x, h₂ J x, ?_⟩
  have h : f x = ∑ J', f (p J' x) := by
    rw [← map_sum, ← LinearMap.sum_apply, h₁]
    rfl
  have h' : q J (f x) = f (p J x) := by
    rw [h, map_sum, Finset.sum_eq_single J (fun J' _ hJ => h₄ J J' hJ.symm _
      (map_mem_setPart f hf (h₂ J' x))) fun hJ => absurd (Finset.mem_univ J) hJ]
    exact h₃ J _ (map_mem_setPart f hf (h₂ J x))
  rw [← h', h₃ J _ hx]

variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! ### Maps in a fixed degree -/

/-- The linear map of a continuous map in the cohomology of degree `n`. -/
abbrev degPull (f : C(X, Y)) (n : ℕ) :
    CohomologyGroup R (TopCat.of Y) n →ₗ[R] CohomologyGroup R (TopCat.of X) n :=
  cohomologyMap (TopCat.ofHom f) n

theorem degPull_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (z : CohomologyGroup R (TopCat.of Z) n) :
    degPull R (g.comp f) n z = degPull R f n (degPull R g n z) :=
  cohomologyMap_comp (TopCat.ofHom f) (TopCat.ofHom g) n z

theorem degPull_id (n : ℕ) (z : CohomologyGroup R (TopCat.of X) n) :
    degPull R (.id X) n z = z :=
  cohomologyMap_id n z

theorem degPull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    degPull R f n = degPull R g n :=
  congrArg (fun u => u.hom) (Postnikov.pull_homotopic h (ModuleCat.of R R) n)

theorem ringPull_cohomologyOf (f : C(X, Y)) (n : ℕ) (z : CohomologyGroup R (TopCat.of Y) n) :
    ringPull R f (cohomologyOf n z) = cohomologyOf n (degPull R f n z) :=
  cohomologyRingMap_of (TopCat.ofHom f) n z

theorem ringPull_apply_degree (f : C(X, Y)) (z : CohomologyRing R (TopCat.of Y)) (n : ℕ) :
    ringPull R f z n = degPull R f n (z n) :=
  cohomologyRingMap_apply (TopCat.ofHom f) z n

theorem degPull_invFun_toFun (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (z : CohomologyGroup R (TopCat.of X) n) :
    degPull R e.toFun n (degPull R e.invFun n z) = z := by
  rw [← degPull_comp, degPull_homotopic R e.left_inv, degPull_id]

/-- A homotopy equivalence induces an isomorphism of the cohomology groups. -/
def degPullEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    CohomologyGroup R (TopCat.of Y) n ≃ₗ[R] CohomologyGroup R (TopCat.of X) n where
  toLinearMap := degPull R e.toFun n
  invFun := degPull R e.invFun n
  left_inv := degPull_invFun_toFun R e.symm n
  right_inv := degPull_invFun_toFun R e n

theorem degPullEquiv_apply (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (z : CohomologyGroup R (TopCat.of Y) n) : degPullEquiv R e n z = degPull R e.toFun n z := rfl

theorem subsingleton_cohomologyGroup_of_isEmpty [IsEmpty X] (n : ℕ) :
    Subsingleton (CohomologyGroup R (TopCat.of X) n) :=
  have : IsEmpty (TopCat.of X) := ‹IsEmpty X›
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ (TopCat.of X) n)

theorem subsingleton_cohomologyRing_of_isEmpty [IsEmpty X] :
    Subsingleton (CohomologyRing R (TopCat.of X)) :=
  ⟨fun _ _ => DFinsupp.ext fun n => (subsingleton_cohomologyGroup_of_isEmpty R n).elim _ _⟩

/-! ### The sequence -/

variable {U V W I : Set Z}

/-- The part of a subset `A ⊆ W` in the subspace `W` is homeomorphic to `A`. -/
def subsetHomeomorph (h : U ⊆ W) (A : Set W) (hA : ∀ x : W, x ∈ A ↔ x.1 ∈ U) : A ≃ₜ U where
  toFun x := ⟨x.1.1, (hA _).mp x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, (hA _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Connecting

variable (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W) (hVW : V ⊆ W) (hW : W ⊆ U ∪ V)
  (hIU : I ⊆ U) (hIV : I ⊆ V) (hI : U ∩ V ⊆ I)

/-- The intersection of two subsets, inside the subspace `W`. -/
def interHomeomorph (hUW : U ⊆ W) (hIU : I ⊆ U) (hIV : I ⊆ V) (hI : U ∩ V ⊆ I) :
    ↥({x : W | x.1 ∈ U} ∩ {x : W | x.1 ∈ V}) ≃ₜ I :=
  subsetHomeomorph (hIU.trans hUW) _ fun _ => ⟨fun h => hI h, fun h => ⟨hIU h, hIV h⟩⟩

/-- **The connecting maps of the Mayer–Vietoris sequence** of two open subsets `U`, `V` with the
union `W` and the intersection `I`. -/
def connectingMap (n : ℕ) :
    CohomologyGroup R (TopCat.of I) n →ₗ[R] CohomologyGroup R (TopCat.of W) (n + 1) :=
  (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of W) (U := {x | x.1 ∈ U})
    (V := {x | x.1 ∈ V}) (ModuleCat.of R R) R (ModuleCat.of R R)
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
        (eq_univ_of_forall fun x => hW x.2) n (n + 1) rfl).hom ∘ₗ
    (degPullEquiv R (interHomeomorph hUW hIU hIV hI).toHomotopyEquiv n).toLinearMap

include hVW in
/-- The kernel of the connecting map consists of the differences of restrictions of classes of `U`
and of `V`. -/
theorem connectingMap_eq_zero_iff (n : ℕ) (x : CohomologyGroup R (TopCat.of I) n) :
    connectingMap R hU hV hUW hW hIU hIV hI n x = 0 ↔ ∃ u v, x =
      degPull R (ContinuousMap.inclusion hIU) n u -
        degPull R (ContinuousMap.inclusion hIV) n v := by
  let U' : Set W := {x | x.1 ∈ U}
  let V' : Set W := {x | x.1 ∈ V}
  let eU := subsetHomeomorph hUW U' fun _ => Iff.rfl
  let eV := subsetHomeomorph hVW V' fun _ => Iff.rfl
  let eI := interHomeomorph hUW hIU hIV hI
  have e₁ (u : CohomologyGroup R (TopCat.of U) n) :
      degPull R (ContinuousMap.inclusion inter_subset_left) n
        (degPull R (eU : C(U', U)) n u) =
        degPull R (eI : C(↥(U' ∩ V'), I)) n (degPull R (ContinuousMap.inclusion hIU) n u) :=
    (degPull_comp R (eU : C(U', U)) (ContinuousMap.inclusion inter_subset_left) n u).symm.trans
      (degPull_comp R (ContinuousMap.inclusion hIU) (eI : C(↥(U' ∩ V'), I)) n u)
  have e₂ (v : CohomologyGroup R (TopCat.of V) n) :
      degPull R (ContinuousMap.inclusion inter_subset_right) n
        (degPull R (eV : C(V', V)) n v) =
        degPull R (eI : C(↥(U' ∩ V'), I)) n (degPull R (ContinuousMap.inclusion hIV) n v) :=
    (degPull_comp R (eV : C(V', V)) (ContinuousMap.inclusion inter_subset_right) n v).symm.trans
      (degPull_comp R (ContinuousMap.inclusion hIV) (eI : C(↥(U' ∩ V'), I)) n v)
  let EU := degPullEquiv R eU.toHomotopyEquiv
  let EV := degPullEquiv R eV.toHomotopyEquiv
  let EI := degPullEquiv R eI.toHomotopyEquiv
  refine Iff.trans (exact_baseFromProd_δ (Y := TopCat.of W) (M := ModuleCat.of R R)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => hW x.2) n (EI n x)) ⟨?_, ?_⟩
  · rintro ⟨⟨u, v⟩, h₁⟩
    obtain ⟨u, rfl⟩ := (EU n).surjective u
    obtain ⟨v, rfl⟩ := (EV n).surjective v
    refine ⟨u, v, (EI n).injective ?_⟩
    rw [map_sub, ← h₁]
    refine (LinearMap.coprod_apply _ _ _).trans ?_
    rw [LinearMap.neg_apply, ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) (e₁ u) (e₂ v)
  · rintro ⟨u, v, rfl⟩
    refine ⟨(EU n u, EV n v), ?_⟩
    refine (LinearMap.coprod_apply _ _ _).trans ?_
    rw [LinearMap.neg_apply, ← sub_eq_add_neg, map_sub]
    exact congrArg₂ (· - ·) (e₁ u) (e₂ v)

/-- The image of the connecting map consists of the classes that vanish on `U` and on `V`. -/
theorem exists_connectingMap_eq_iff (n : ℕ) (y : CohomologyGroup R (TopCat.of W) (n + 1)) :
    (∃ x, connectingMap R hU hV hUW hW hIU hIV hI n x = y) ↔
      degPull R (ContinuousMap.inclusion hUW) (n + 1) y = 0 ∧
        degPull R (ContinuousMap.inclusion hVW) (n + 1) y = 0 := by
  let U' : Set W := {x | x.1 ∈ U}
  let V' : Set W := {x | x.1 ∈ V}
  let eU := subsetHomeomorph hUW U' fun _ => Iff.rfl
  let eV := subsetHomeomorph hVW V' fun _ => Iff.rfl
  let EU := degPullEquiv R eU.toHomotopyEquiv
  let EV := degPullEquiv R eV.toHomotopyEquiv
  let EI := degPullEquiv R (interHomeomorph hUW hIU hIV hI).toHomotopyEquiv
  have h := exact_δ_baseToProd (Y := TopCat.of W) (M := ModuleCat.of R R)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => hW x.2) n y
  have h₁ : degPull R (ContinuousMap.subtypeVal U') (n + 1) y =
      EU (n + 1) (degPull R (ContinuousMap.inclusion hUW) (n + 1) y) :=
    degPull_comp R (ContinuousMap.inclusion hUW) (eU : C(U', U)) (n + 1) y
  have h₂ : degPull R (ContinuousMap.subtypeVal V') (n + 1) y =
      EV (n + 1) (degPull R (ContinuousMap.inclusion hVW) (n + 1) y) :=
    degPull_comp R (ContinuousMap.inclusion hVW) (eV : C(V', V)) (n + 1) y
  rw [← (EU (n + 1)).map_eq_zero_iff, ← (EV (n + 1)).map_eq_zero_iff, ← h₁, ← h₂]
  refine Iff.symm (Iff.trans ?_ (h.trans ⟨?_, ?_⟩))
  · exact (Prod.mk_eq_zero (x := degPull R (ContinuousMap.subtypeVal U') (n + 1) y)
      (y := degPull R (ContinuousMap.subtypeVal V') (n + 1) y)).symm
  · rintro ⟨x, rfl⟩
    refine ⟨(EI n).symm x, ?_⟩
    exact congrArg (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of W) (U := U')
      (V := V') (ModuleCat.of R R) R (ModuleCat.of R R) (hU.preimage continuous_subtype_val)
        (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => hW x.2) n (n + 1)
          rfl).hom ((EI n).apply_symm_apply x)
  · rintro ⟨x, rfl⟩
    exact ⟨EI n x, rfl⟩

variable {Z' : Type} [TopologicalSpace Z'] {U₁ V₁ W₁ I₁ : Set Z'} (hU₁ : IsOpen U₁)
  (hV₁ : IsOpen V₁) (hUW₁ : U₁ ⊆ W₁) (hW₁ : W₁ ⊆ U₁ ∪ V₁) (hIU₁ : I₁ ⊆ U₁) (hIV₁ : I₁ ⊆ V₁)
  (hI₁ : U₁ ∩ V₁ ⊆ I₁)

/-- **The connecting maps are natural** for maps of the unions that respect the two open sets. -/
theorem connectingMap_degPull (f : C(W₁, W)) (g : C(I₁, I)) (hfU : ∀ x : W₁, x.1 ∈ U₁ →
    (f x).1 ∈ U) (hfV : ∀ x : W₁, x.1 ∈ V₁ → (f x).1 ∈ V)
    (hg : ∀ x : I₁, (g x).1 = (f ⟨x.1, hUW₁ (hIU₁ x.2)⟩).1) (n : ℕ)
    (x : CohomologyGroup R (TopCat.of I) n) :
    connectingMap R hU₁ hV₁ hUW₁ hW₁ hIU₁ hIV₁ hI₁ n (degPull R g n x) =
      degPull R f (n + 1) (connectingMap R hU hV hUW hW hIU hIV hI n x) := by
  let EI := degPullEquiv R (interHomeomorph hUW hIU hIV hI).toHomotopyEquiv
  have h := ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisδ_naturality
    (ModuleCat.of R R) R (ModuleCat.of R R) (hU₁.preimage continuous_subtype_val)
      (hV₁.preimage continuous_subtype_val) (eq_univ_of_forall fun x : W₁ => hW₁ x.2)
        (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
          (eq_univ_of_forall fun x : W => hW x.2) (TopCat.ofHom f)
            (fun x hx => hfU x hx) (fun x hx => hfV x hx) n (n + 1) rfl) (EI n x)
  refine Eq.trans ?_ h.symm
  refine congrArg (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of W₁)
    (U := {x | x.1 ∈ U₁}) (V := {x | x.1 ∈ V₁}) (ModuleCat.of R R) R (ModuleCat.of R R)
      (hU₁.preimage continuous_subtype_val) (hV₁.preimage continuous_subtype_val)
        (eq_univ_of_forall fun x => hW₁ x.2) n (n + 1) rfl).hom ?_
  refine (degPull_comp R _ _ n x).symm.trans (Eq.trans ?_ (degPull_comp R _ _ n x))
  exact congrArg (fun k => degPull R k n x) (ContinuousMap.ext fun z => Subtype.ext
    (hg (interHomeomorph hUW₁ hIU₁ hIV₁ hI₁ z)))

end Connecting

/-- A class of degree `0` of the union of two open sets that vanishes on both sets is zero. -/
theorem eq_zero_of_degPull_eq_zero (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hW : W ⊆ U ∪ V) {y : CohomologyGroup R (TopCat.of W) 0}
    (h₁ : degPull R (ContinuousMap.inclusion hUW) 0 y = 0)
    (h₂ : degPull R (ContinuousMap.inclusion hVW) 0 y = 0) : y = 0 := by
  let U' : Set W := {x | x.1 ∈ U}
  let V' : Set W := {x | x.1 ∈ V}
  refine injective_baseToProd_zero (Y := TopCat.of W) (M := ModuleCat.of R R) (U := U') (V := V')
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => hW x.2) (Eq.trans (Prod.ext ?_ ?_) (map_zero _).symm)
  · refine (degPull_comp R (ContinuousMap.inclusion hUW)
      (subsetHomeomorph hUW U' fun _ => Iff.rfl : C(U', U)) 0 y).trans ?_
    rw [h₁, map_zero]
    rfl
  · refine (degPull_comp R (ContinuousMap.inclusion hVW)
      (subsetHomeomorph hVW V' fun _ => Iff.rfl : C(V', V)) 0 y).trans ?_
    rw [h₂, map_zero]
    rfl

variable {R} in
/-- A class of the union `W` of two open sets that vanishes on both sets is zero, if the restriction
from `V` to the intersection is surjective. -/
theorem eq_zero_of_ringPull_inclusion_eq_zero (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W)
    (hVW : V ⊆ W) (hW : W ⊆ U ∪ V) (hIV : I ⊆ V) (hI : ∀ x, x ∈ I ↔ x ∈ U ∧ x ∈ V)
    (hs : Function.Surjective (ringPull R (ContinuousMap.inclusion hIV)))
    {y : CohomologyRing R (TopCat.of W)} (h₁ : ringPull R (ContinuousMap.inclusion hUW) y = 0)
    (h₂ : ringPull R (ContinuousMap.inclusion hVW) y = 0) : y = 0 := by
  let U' : Set W := {x | x.1 ∈ U}
  let V' : Set W := {x | x.1 ∈ V}
  let eV : C(V', V) := subsetHomeomorph hVW V' fun _ => Iff.rfl
  let eI := subsetHomeomorph (hIV.trans hVW) (U' ∩ V') fun x => (hI x.1).symm
  refine eq_zero_of_ringPull_eq_zero (U := U') (V := V') (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => hW x.2) (fun z => ?_) ?_ ?_
  · obtain ⟨z', rfl⟩ := (bijective_ringPull R eI.toHomotopyEquiv).2 z
    obtain ⟨w, rfl⟩ := hs z'
    refine ⟨ringPull R eV w, ?_⟩
    exact (ringPull_comp R eV (ContinuousMap.inclusion inter_subset_right) w).symm.trans
      (ringPull_comp R (ContinuousMap.inclusion hIV) (eI : C(↥(U' ∩ V'), I)) w)
  · refine (ringPull_comp R (ContinuousMap.inclusion hUW)
      (subsetHomeomorph hUW U' fun _ => Iff.rfl : C(U', U)) y).trans ?_
    rw [h₁, map_zero]
  · refine (ringPull_comp R (ContinuousMap.inclusion hVW) eV y).trans ?_
    rw [h₂, map_zero]

end TopComb.MomentAngleRing
