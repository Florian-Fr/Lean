module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin

/-!
# Pairs of orbit spaces

For a `G`-space `E` with an invariant subset `C` we consider the pair `(E/G, C/G)`. An equivariant
map of pairs induces a map of pairs of orbit spaces, and equivariantly homotopic maps of pairs
induce the same map in cohomology.

For `G`-spaces `Q` and `X` and an invariant subset `A ⊆ X`, the pair
`(Q ×_G X, Q ×_G A) = ((Q × X)/G, (Q × A)/G)` is used in T. tom Dieck, *Transformation Groups*
(de Gruyter 1987), III.6, p. 219, for `Q = S^q` and `Q = S^∞ = EG`.

* `TopComb.OrbitPairs.orbitPairMap`: the map of pairs of orbit spaces;
* `TopComb.OrbitPairs.rel_eq_of_homotopy`: homotopy invariance;
* `TopComb.OrbitPairs.balanced`: the pair `(Q ×_G X, Q ×_G A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet pairMap rel_rel mk_mem_orbitSet)
open scoped unitInterval

namespace TopComb.OrbitPairs

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {G : Type} [Group G]
  {E P Z : Type} [TopologicalSpace E] [TopologicalSpace P] [TopologicalSpace Z]
  [MulAction G E] [MulAction G P] [MulAction G Z]
  {C : SubMulAction G E} {B : SubMulAction G P} {D : SubMulAction G Z}

section Maps

variable (f : C(E, P)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (h : ∀ x ∈ C, f x ∈ B)

include h in
/-- The map of orbit spaces of an equivariant map of pairs. -/
theorem mapsTo_onOrbits : MapsTo (MilnorJoin.onOrbits f hf) (orbitSet C) (orbitSet B) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, h x hx, rfl⟩

/-- The map of pairs of orbit spaces of an equivariant map of pairs. -/
abbrev orbitPairMap : pair (orbitSet C) ⟶ pair (orbitSet B) :=
  pairMap (MilnorJoin.onOrbits f hf) (mapsTo_onOrbits f hf h)

/-- The maps of pairs of orbit spaces are functorial. -/
theorem rel_comp (f' : C(P, Z)) (hf' : ∀ (g : G) x, f' (g • x) = g • f' x)
    (h' : ∀ x ∈ B, f' x ∈ D) (k : C(E, Z)) (hk : ∀ (g : G) x, k (g • x) = g • k x)
    (hk' : ∀ x ∈ C, k x ∈ D) (hfk : ∀ x, f' (f x) = k x) (n : ℕ)
    (x : R M (pair (orbitSet D)) n) :
    rel M (orbitPairMap f hf h) n (rel M (orbitPairMap f' hf' h') n x) =
      rel M (orbitPairMap k hk hk') n x := by
  refine (rel_rel _ _ n x).trans (congrArg (fun φ ↦ rel M φ n x) ?_)
  refine TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  exact congrArg (Quotient.mk (orbitRel G Z)) (hfk b)

/-- The identity map induces the identity. -/
theorem rel_id (n : ℕ) (x : R M (pair (orbitSet C)) n) :
    rel M (orbitPairMap (C := C) (B := C) (ContinuousMap.id E) (fun _ _ ↦ rfl) fun _ h ↦ h) n x =
      x := by
  have h₁ : orbitPairMap (C := C) (B := C) (ContinuousMap.id E) (fun _ _ ↦ rfl) (fun _ h ↦ h) =
      𝟙 _ := by
    have key (φ : C(orbitRel.Quotient G E, orbitRel.Quotient G E))
        (hφ : MapsTo φ (orbitSet C) (orbitSet C)) (he : φ = ContinuousMap.id _) :
        pairMap φ hφ = 𝟙 _ := by
      subst he
      exact TopPair.ofSubsetMap_id _
    refine key _ _ (ContinuousMap.ext fun b ↦ ?_)
    induction b using Quotient.inductionOn with | _ b
    rfl
  exact (congrArg (fun φ ↦ rel M φ n x) h₁).trans (ConcreteCategory.congr_hom
    (TopPair.singularCohomologyMap_id (R := ModuleCat.of K K) (k := K) (M := M) _ n) x)

end Maps

section Homotopy

variable [ContinuousConstSMul G E] {f₀ f₁ : C(E, P)} (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x)
  (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) (h₀ : ∀ x ∈ C, f₀ x ∈ B) (h₁ : ∀ x ∈ C, f₁ x ∈ B)

/-- **Homotopy invariance.** Two equivariant maps of pairs that are homotopic through equivariant
maps of pairs induce the same map in the cohomology of the pairs of orbit spaces. -/
theorem rel_eq_of_homotopy (F : f₀.Homotopy f₁) (hF : ∀ t (g : G) x, F (t, g • x) = g • F (t, x))
    (hFC : ∀ t, ∀ x ∈ C, F (t, x) ∈ B) (n : ℕ) (x : R M (pair (orbitSet B)) n) :
    rel M (orbitPairMap f₀ hf₀ h₀) n x = rel M (orbitPairMap f₁ hf₁ h₁) n x := by
  let q := Quotient.mk (orbitRel G E)
  let r := Quotient.mk (orbitRel G P)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let Q : C(I × E, I × orbitRel.Quotient G E) :=
    ⟨Prod.map id q, continuous_id.prodMap hq.continuous⟩
  have hQ : IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  let u : C(I × E, orbitRel.Quotient G P) :=
    ⟨fun z => r (F z), continuous_quotient_mk'.comp F.continuous⟩
  have hu : Function.FactorsThrough u Q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ h
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj (show (t, q x) = (t', q y) from h)
    obtain ⟨g, rfl⟩ := Quotient.exact hxy
    exact Quotient.sound ⟨g, (hF t g y).symm⟩
  let k := hQ.lift u hu
  have hk (t x) : k (t, q x) = r (F (t, x)) :=
    ContinuousMap.congr_fun (hQ.lift_comp u hu) (t, x)
  let W : (MilnorJoin.onOrbits f₀ hf₀).Homotopy (MilnorJoin.onOrbits f₁ hf₁) :=
    { toContinuousMap := k
      map_zero_left := by
        rintro ⟨x⟩
        exact (hk 0 x).trans (congrArg r (F.map_zero_left x))
      map_one_left := by
        rintro ⟨x⟩
        exact (hk 1 x).trans (congrArg r (F.map_one_left x)) }
  have hW : ∀ t, ∀ b ∈ orbitSet C, W (t, b) ∈ orbitSet B := by
    rintro t _ ⟨x, hx, rfl⟩
    exact ⟨F (t, x), hFC t x hx, (hk t x).symm⟩
  exact ConcreteCategory.congr_hom ((TopPair.ofSubsetHomotopy
    (X := TopCat.of (orbitRel.Quotient G E)) (Y := TopCat.of (orbitRel.Quotient G P))
    (B := orbitSet C) (B' := orbitSet B) (g₀ := TopCat.ofHom (MilnorJoin.onOrbits f₀ hf₀))
    (g₁ := TopCat.ofHom (MilnorJoin.onOrbits f₁ hf₁)) W hW).congr_singularCohomologyMap
      (ModuleCat.of K K) K M n) x

end Homotopy

/-! ### Balanced products -/

section Balanced

variable (Q : Type) [TopologicalSpace Q] [MulAction G Q] {X Y : Type} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- The invariant subset `Q × A` of `Q × X`. -/
def prodRight (A : SubMulAction G X) : SubMulAction G (Q × X) where
  carrier := {z | z.2 ∈ A}
  smul_mem' g _ hz := A.smul_mem g hz

/-- **The pair** `(Q ×_G X, Q ×_G A)` of the orbit spaces of `Q × X` and `Q × A`. -/
abbrev balanced (A : SubMulAction G X) : TopPair := pair (orbitSet (prodRight Q A))

variable {Q} {Q' : Type} [TopologicalSpace Q'] [MulAction G Q'] {A : SubMulAction G X}
  {A' : SubMulAction G Y}

/-- The map of balanced products of two equivariant maps. -/
abbrev balancedMap (j : C(Q, Q')) (hj : ∀ (g : G) x, j (g • x) = g • j x) (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (h : ∀ x ∈ A, f x ∈ A') :
    balanced Q A ⟶ balanced Q' A' :=
  orbitPairMap (C := prodRight Q A) (B := prodRight Q' A') (j.prodMap f)
    (fun g x ↦ Prod.ext (hj g x.1) (hf g x.2)) fun x hx ↦ h x.2 hx

end Balanced

end TopComb.OrbitPairs
