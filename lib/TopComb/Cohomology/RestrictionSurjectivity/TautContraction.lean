module

public import TopComb.Cohomology.PeriodicExtensions.BorelPairLocalization
public import TopComb.Cohomology.Singular
public import TopComb.TransformationGroups.UniversalTwisted

/-!
# Tautness of invariant deformation retracts of neighbourhoods

Let `F` be an invariant subset of a `G`-space `X` and let `U` be an open invariant neighbourhood of
`F` with an equivariant strong deformation retraction of `U` to `F`. Then `F` is taut in `X` for the
Borel cohomology with any coefficients (T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.(3.5)). The invariant subsets of the empty space are taut as well.

* `TopComb.PeriodicExtensions.pull_eq_of_equivariantHomotopy`: equivariantly homotopic maps have the
  same pullback in Borel cohomology;
* `TopComb.PeriodicExtensions.isBorelTautSubset_of_deformation`: the criterion;
* `TopComb.PeriodicExtensions.isBorelTautSubset_of_isEmpty`: empty spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H pull)
open scoped unitInterval

namespace TopComb.PeriodicExtensions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- Equivariantly homotopic maps induce the same map in Borel cohomology. -/
theorem pull_eq_of_equivariantHomotopy {f g : C(X, Y)} (hf : ∀ (a : G) x, f (a • x) = a • f x)
    (hg : ∀ (a : G) x, g (a • x) = a • g x) (c : C(I × X, Y)) (h0 : ∀ x, c (0, x) = f x)
    (h1 : ∀ x, c (1, x) = g x) (hc : ∀ t (a : G) x, c (t, a • x) = a • c (t, x)) (n : ℕ) :
    pull M (TopCat.ofHom (borelOf f hf)) n = pull M (TopCat.ofHom (borelOf g hg)) n := by
  have h : (borelOf f hf).Homotopic (borelOf g hg) := by
    refine MilnorJoin.homotopy_onOrbits (G := G) (F₀ := (ContinuousMap.id (MilnorJoin G)).prodMap f)
      (F₁ := (ContinuousMap.id (MilnorJoin G)).prodMap g) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ⟨⟨⟨⟨fun z ↦ (z.2.1, c (z.1, z.2.2)), by fun_prop⟩, fun z ↦ ?_, fun z ↦ ?_⟩, fun t a z ↦ ?_⟩⟩
    · exact Prod.ext rfl (h0 z.2)
    · exact Prod.ext rfl (h1 z.2)
    · exact Prod.ext rfl (hc t a z.2)
  exact congrArg ModuleCat.Hom.hom (Postnikov.pull_homotopic h M n)

/-- The pullback along a composite of maps of Borel constructions. -/
theorem pull_pull {Z Z' Z'' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    [TopologicalSpace Z''] {f : C(Z, Z')} {g : C(Z', Z'')} {k : C(Z, Z'')} (h : g.comp f = k)
    (n : ℕ) (x : H M (TopCat.of Z'') n) :
    pull M (TopCat.ofHom f) n (pull M (TopCat.ofHom g) n x) = pull M (TopCat.ofHom k) n x :=
  h ▸ (Postnikov.pull_comp f g M n x).symm

/-- **Invariant deformation retracts of neighbourhoods are taut**: let `U` be an open invariant
neighbourhood of `F` and let `c : [0, 1] × U → U` be an equivariant homotopy from a map into `F` to
the identity which is stationary on `F`. Then `F` is taut in `X`. -/
theorem isBorelTautSubset_of_deformation (F U : SubMulAction G X) (hFU : F ≤ U)
    (hU : IsOpen (U : Set X)) (c : C(I × U, U)) (h0 : ∀ x, (c (0, x) : X) ∈ F)
    (h1 : ∀ x, c (1, x) = x) (hF : ∀ t (x : U), (x : X) ∈ F → c (t, x) = x)
    (hc : ∀ t (a : G) x, c (t, a • x) = a • c (t, x)) : IsBorelTautSubset M F := by
  let v : U → X := Subtype.val
  let r : C(U, F) := ⟨fun x ↦ ⟨c (0, x), h0 x⟩, by fun_prop⟩
  have hr : ∀ (a : G) x, r (a • x) = a • r x := fun a x ↦
    Subtype.ext (congrArg v (hc 0 a x))
  refine ⟨fun n y ↦ ⟨U, hFU, hU, pull M (TopCat.ofHom (borelOf r hr)) n y, ?_⟩,
    fun V hFV hV n x hx ↦ ?_⟩
  · refine (pull_pull M (k := .id _) ?_ n y).trans (Postnikov.pull_id y)
    refine ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun z ↦ congrArg (Quotient.mk _) ?_
    exact Prod.ext rfl (Subtype.ext (congrArg v (hF 0 ⟨z.2, hFU z.2.2⟩ z.2.2)))
  · let V' : SubMulAction G X :=
      { carrier := {x | ∃ h : x ∈ U, ∀ t, (c (t, ⟨x, h⟩) : X) ∈ V}
        smul_mem' := fun a x ⟨h, hx⟩ ↦ ⟨U.smul_mem a h, fun t ↦
          mem_of_eq_of_mem (congrArg v (hc t a ⟨x, h⟩)) (V.smul_mem a (hx t))⟩ }
    have hFV' : F ≤ V' := fun x hx ↦ ⟨hFU hx, fun t ↦
      mem_of_eq_of_mem (congrArg v (hF t ⟨x, hFU hx⟩ hx)) (hFV hx)⟩
    have hV'V : V' ≤ V := fun x ⟨h, hx⟩ ↦
      (show v (c (1, ⟨x, h⟩)) = x from congrArg v (h1 ⟨x, h⟩)) ▸ hx 1
    have ho : IsOpen (V' : Set X) := by
      have h2 : IsOpen {x : U | ∀ t, (c (t, x) : X) ∈ V} := by
        have h3 : {x : U | ∀ t, (c (t, x) : X) ∈ V} =
            (Prod.snd '' {z : I × U | (c z : X) ∉ V})ᶜ := by
          ext x
          simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, exists_eq_right,
            not_exists, not_not]
        rw [h3]
        refine (isClosedMap_snd_of_compactSpace _ ?_).isOpen_compl
        exact (hV.preimage (by fun_prop : Continuous fun z : I × U ↦ (c z : X))).isClosed_compl
      have h4 : (V' : Set X) = Subtype.val '' {x : U | ∀ t, (c (t, x) : X) ∈ V} := by
        ext x
        exact ⟨fun ⟨h, hx⟩ ↦ ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩⟩
      rw [h4]
      exact hU.isOpenMap_subtype_val _ h2
    refine ⟨V', hFV', hV'V, ho, ?_⟩
    let r' : C(V', F) := ⟨fun x ↦ ⟨c (0, ⟨x, x.2.choose⟩), h0 _⟩, by fun_prop⟩
    have hr' : ∀ (a : G) x, r' (a • x) = a • r' x := fun a x ↦
      Subtype.ext (congrArg v (hc 0 a ⟨x, x.2.choose⟩))
    let j : C(F, V) := ⟨fun x ↦ ⟨x, hFV x.2⟩, by fun_prop⟩
    have h2 := pull_eq_of_equivariantHomotopy M (G := G) (f := j.comp r')
      (g := (⟨fun a ↦ ⟨a, hV'V a.2⟩, by fun_prop⟩ : C(V', V)))
      (fun a x ↦ congrArg j (hr' a x)) (fun _ _ ↦ rfl)
      ⟨fun z ↦ ⟨c (z.1, ⟨z.2, z.2.2.choose⟩), z.2.2.choose_spec z.1⟩, by fun_prop⟩
      (fun _ ↦ rfl) (fun x ↦ Subtype.ext (congrArg v (h1 _)))
      (fun t a x ↦ Subtype.ext (congrArg v (hc t a ⟨x, x.2.choose⟩))) n
    refine (LinearMap.congr_fun h2 x).symm.trans ?_
    refine (pull_pull M (f := borelOf r' hr') (g := borelInclusionOfLE hFV) ?_ n x).symm.trans ?_
    · exact ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
    · exact (congrArg _ hx).trans (map_zero _)

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The invariant subsets of an empty space are taut. -/
theorem isBorelTautSubset_of_isEmpty [IsEmpty X] (F : SubMulAction G X) :
    IsBorelTautSubset M F := by
  have h (V : SubMulAction G X) (n : ℕ) : Subsingleton (H M (TopCat.of (BorelQuotient G V)) n) := by
    have : IsEmpty (TopCat.of (BorelQuotient G V)) :=
      ⟨fun z ↦ Quotient.inductionOn z fun z ↦ isEmptyElim (z.2 : X)⟩
    exact ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ n)
  exact ⟨fun n y ↦ ⟨F, le_rfl, isOpen_discrete _, 0, (h F n).elim _ _⟩,
    fun V hV hV' n x _ ↦ ⟨V, hV, le_rfl, hV', (h V n).elim _ _⟩⟩

end TopComb.PeriodicExtensions
