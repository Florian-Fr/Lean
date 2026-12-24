module

public import TopComb.Mackey.RelativeThom.OrbitTriple

/-!
# The Gysin sequence for orbit spaces of pairs

Let `G` be a finite group, `V ≠ 0` a complex representation of real dimension `r`, `R` a commutative
ring in which `|G|` is invertible, `M` an `R`-module, and `(X, A)` a `G`-complex with a subcomplex.
The Thom isomorphism of `(X, A)` and the exact sequence of the triple
`(X × V, A × V ∪ X × V₀, A × V)` give the long exact sequence

`H^k(X/G, A/G) --e--> H^{k+r}(X/G, A/G) → H^{k+r}((X × V₀)/G, (A × V₀)/G) → H^{k+1}(X/G, A/G)`

(`exact_pairGysin`), the relative form of T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
II (9.15), p. 167. The homomorphism `e` is the multiplication with the Euler class
`e(X) ∈ H^r(X/G; R)` (`pairEuler_restrict`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopPair TauCeti Module Set Topology MonoidalCategory

universe u

namespace TopPair

variable {K : Type u} [CommRing K] {M : ModuleCat.{u} K} {E B : TopCat.{u}} {A : Set B} {r : ℕ}

variable (M) in
/-- The cup product `H^p(B, A; M) → H^m(B, A; M)`, `a ↦ a ⌣ e`, with a class `e ∈ H^r(B; K)`, for an
open subset `A` of `B`. -/
def cupRight (hA : IsOpen A) (e : B.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (p m : ℕ) (h : p + r = m) :
    (ofSubset A).singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
      (ofSubset A).singularCohomology (ModuleCat.of K K) K M m :=
  tripleRestrict M (A := (𝟙 B : B ⟶ B) ⁻¹' A ∪ ∅) (B := A) subset_union_left m ∘ₗ
    relativeThom M (𝟙 B) hA isOpen_empty ((LinearEquiv.ofBijective
      ((ofSubset (∅ : Set B)).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) r).hom
        (bijective_π_of_isEmpty _ rfl r)).symm e) p m h

/-- The relative cup product with a class of `B` is compatible with the absolute one. -/
theorem π_cupRight (hA : IsOpen A)
    (e : B.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) {p m : ℕ}
    (h : p + r = m) (a : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p) :
    (ofSubset A).singularCohomologyπ (ModuleCat.of K K) K M m (cupRight M hA e p m h a) =
      B.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (ρ_ M).hom p r m h
        ((ofSubset A).singularCohomologyπ (ModuleCat.of K K) K M p a) e := by
  let π₀ := LinearEquiv.ofBijective
    ((ofSubset (∅ : Set B)).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) r).hom
      (bijective_π_of_isEmpty _ rfl r)
  have h1 := π_tripleRestrict (M := M) (subset_union_left (s := (𝟙 B : B ⟶ B) ⁻¹' A) (t := ∅)) m
    (relativeThom M (𝟙 B) hA isOpen_empty (π₀.symm e) p m h a)
  have h2 := π_tripleRestrict (M := M) (subset_union_right (s := (𝟙 B : B ⟶ B) ⁻¹' A) (t := ∅)) m
    (relativeThom M (𝟙 B) hA isOpen_empty (π₀.symm e) p m h a)
  rw [tripleRestrict_relativeThom] at h2
  refine Eq.trans ?_ (h1.trans (h2.symm.trans ?_))
  · rfl
  refine (congrArg ((ofSubset (∅ : Set B)).singularCohomologyπ (ModuleCat.of K K) K M m)
    (pullbackCup_apply (P := ofSubset (∅ : Set B)) (𝟙 B) h (π₀.symm e) _)).trans ?_
  refine ((ofSubset (∅ : Set B)).singularCohomologyπ_singularCup K _ _ p r m h _ _).trans ?_
  refine congrArg₂ (fun x y => B.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (ρ_ M).hom p r m h
    x y) ?_ (π₀.apply_symm_apply e)
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id B p) _

/-- The restriction of `q^*a ⌣ t` along a section of `q` is the product of `a` with the restriction
of `t`. -/
theorem section_relativeThom (q : E ⟶ B) {E₀ : Set E} (hA : IsOpen A) (hE : IsOpen E₀)
    (t : (ofSubset E₀).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) {p m : ℕ}
    (h : p + r = m) (s : B ⟶ E) (hs : s ≫ q = 𝟙 B) (hsA : MapsTo s A (q ⁻¹' A ∪ E₀))
    (a : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p) :
    TopPair.singularCohomologyMap (ofSubsetMap s hsA) m (relativeThom M q hA hE t p m h a) =
      cupRight M hA (TopCat.singularCohomologyMap s r
        ((ofSubset E₀).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) r t)) p m h
          a := by
  let π₀ := LinearEquiv.ofBijective
    ((ofSubset (∅ : Set B)).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) r).hom
      (bijective_π_of_isEmpty _ rfl r)
  have h0 : MapsTo s ∅ E₀ := fun x hx => hx.elim
  have h1 : MapsTo s ((𝟙 B : B ⟶ B) ⁻¹' A ∪ ∅) (q ⁻¹' A ∪ E₀) :=
    fun x hx => hsA (hx.resolve_right id)
  have key := relativeThom_naturality q hA hE t h (𝟙 B) hA isOpen_empty s (𝟙 B)
    (hs.trans (Category.comp_id _).symm) h0 (mapsTo_id A) h1 a
  have ha : TopPair.singularCohomologyMap (ofSubsetMap (𝟙 B) (mapsTo_id A)) p a = a := by
    refine (congrArg (fun f => TopPair.singularCohomologyMap f p a) (ofSubsetMap_id _)).trans ?_
    exact ConcreteCategory.congr_hom (singularCohomologyMap_id _ p) a
  have ht : TopPair.singularCohomologyMap (ofSubsetMap s h0) r t =
      π₀.symm (TopCat.singularCohomologyMap s r
        ((ofSubset E₀).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) r t)) :=
    π₀.injective ((singularCohomologyπ_singularCohomologyMap_ofSubsetMap ..).trans
      (π₀.apply_symm_apply _).symm)
  rw [ha, ht] at key
  refine Eq.trans ?_ (congrArg (tripleRestrict M (A := (𝟙 B : B ⟶ B) ⁻¹' A ∪ ∅) (B := A)
    subset_union_left m) key).symm
  refine Eq.trans ?_ (singularCohomologyMap_comp_apply _ _ _ _)
  refine congrArg (fun f => TopPair.singularCohomologyMap f m _) ?_
  exact (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ h1 hsA (Category.id_comp s)).symm

end TopPair

namespace TopComb

open GSpacePair

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V]
  [DistribMulAction G V] [ContinuousConstSMul G V]

namespace GSpacePair

section Maps

variable (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
  (P : GSpacePair G)

/-- The projection `(X × Z, A × Z) → (X, A)`. -/
def prodSpaceProj : prodSpace Z P ⟶ P :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl, fun hx => hx⟩

variable (V)

/-- The zero section `(X, A) → (X × V, A × V)`. -/
def prodSpaceZero : P ⟶ prodSpace V P :=
  ⟨⟨fun x => (x, 0), by fun_prop⟩, fun g _ => Prod.ext rfl (smul_zero g).symm, fun hx => hx⟩

theorem prodSpaceZero_proj : P.prodSpaceZero V ≫ P.prodSpaceProj V = 𝟙 P :=
  rfl

theorem prodSpaceProj_zero [NormedSpace ℝ V] [SMulCommClass G ℝ V] :
    GHomotopic (P.prodSpaceProj V ≫ P.prodSpaceZero V) (𝟙 (prodSpace V P)) := by
  refine ⟨⟨⟨fun x => (x.1.1, (x.2 : ℝ) • x.1.2), ?_⟩, fun g x => ?_, fun hx => hx⟩, ?_, ?_⟩
  · exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
  · exact Prod.ext rfl (smul_comm g (x.2 : ℝ) x.1.2).symm
  · exact hom_ext fun x => Prod.ext rfl (zero_smul ℝ x.2)
  · exact hom_ext fun x => Prod.ext rfl (one_smul ℝ x.2)

end Maps

end GSpacePair

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [Finite G]
  {P : GSpacePair G} {R : Type u} [CommRing R] (hR : IsUnit (Nat.card G : R))
  (hP : OrbitComparable V P) (r : CollarRetraction P) {d : ℕ}
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d)
  (M : ModuleCat.{u} R)

/-- The zero section `(X, A) → (X × V, A × V ∪ X × V₀)`. -/
abbrev relThomZero (V : Type u) [NormedAddCommGroup V] [DistribMulAction G V]
    [ContinuousConstSMul G V] (P : GSpacePair G) : P ⟶ relThomPair V P :=
  P.prodSpaceZero V ≫ toRelThomPair V P

/-- **The first homomorphism of the Gysin sequence** `H^k(X/G, A/G; M) → H^m(X/G, A/G; M)`: the
Thom homomorphism, followed by the restriction to the zero section. -/
def pairEuler (k m : ℕ) (h : k + d = m) :
    ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M m :=
  (TopPair.singularCohomologyMap ((orbitPair G).map (relThomZero V P)) m).hom ∘ₗ
    pairThom hR hP r w M k m h

variable (P) in
/-- The second homomorphism of the Gysin sequence, induced by the projection
`((X × V₀)/G, (A × V₀)/G) → (X/G, A/G)`. -/
def pairGysinRestrict (V : Type u) [NormedAddCommGroup V] [DistribMulAction G V]
    [ContinuousConstSMul G V] (m : ℕ) :
    ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M m →ₗ[R]
      ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).singularCohomology (ModuleCat.of R R) R
        M m :=
  (TopPair.singularCohomologyMap ((orbitPair G).map (P.prodSpaceProj (PuncturedRep V))) m).hom

section Euler

variable (hT : QuasiIso ((orbitComparison G IntLift).app (thomPair V P)))

/-- The Euler class `e(X) ∈ H^r(X/G; R)`, the restriction of `t(X)` to the zero section. -/
def orbitEuler : P.orbitSpace.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d :=
  TopPair.eulerClass (orbitZero V P) (orbitThomClass hR hT w)

/-- The cup product `H^k(X/G, A/G; M) → H^m(X/G, A/G; M)`, `a ↦ a ⌣ e`, for `A` open in `X`. -/
def orbitCupRight (hA : IsOpen P.sub)
    (e : P.orbitSpace.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d) (k m : ℕ)
    (h : k + d = m) : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M m :=
  (TopPair.singularCohomologyMap P.orbitPairIso.hom m).hom ∘ₗ
    cupRight M (B := P.orbitSpace) (isOpen_orbitImage hA) e k m h ∘ₗ
      (TopPair.singularCohomologyMap P.orbitPairIso.inv k).hom

/-- For open pairs, the restriction of `q^*a ⌣ t(X)` to the zero section is `a ⌣ e(X)`. -/
theorem relThomZero_orbitRelThom (hA : IsOpen P.sub) {k m : ℕ} (h : k + d = m)
    (a : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k) :
    TopPair.singularCohomologyMap ((orbitPair G).map (relThomZero V P)) m
        (orbitRelThom hR hT w M hA k m h a) =
      orbitCupRight M hA (orbitEuler hR w hT) k m h a := by
  let s : P.orbitSpace ⟶ (thomPair V P).orbitSpace := orbitZero V P
  have hs : s ≫ orbitProj V P = 𝟙 _ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  have hsA : MapsTo s P.orbitImage
      (orbitProj V P ⁻¹' P.orbitImage ∪ (thomPair V P).orbitImage) := fun x hx => .inl (by
    change orbitProj V P (s x) ∈ P.orbitImage
    rw [show orbitProj V P (s x) = x from ConcreteCategory.congr_hom hs x]
    exact hx)
  have h1 : (orbitPair G).map (relThomZero V P) ≫ (relOrbitPairIso V P).hom =
      P.orbitPairIso.hom ≫ ofSubsetMap s hsA := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x => ?_)
    refine (fst_relOrbitPairIso_hom (P := P) (s x)).trans ?_
    exact ((ofSubsetMap_fst_apply s hsA _).trans (congrArg s (fst_orbitPairIso_hom x))).symm
  have h2 := section_relativeThom (M := M) (orbitProj V P) (E := (thomPair V P).orbitSpace)
    (isOpen_orbitImage hA) (isOpen_orbitImage isOpen_thomPair_sub) (orbitThomClass' hR hT w) h s hs
    hsA (TopPair.singularCohomologyMap P.orbitPairIso.inv k a)
  have h3 : (ofSubset (X := (thomPair V P).orbitSpace)
      (thomPair V P).orbitImage).singularCohomologyπ (ModuleCat.of R R) R (ModuleCat.of R R) d
        (orbitThomClass' hR hT w) =
      ((orbitPair G).obj (thomPair V P)).singularCohomologyπ (ModuleCat.of R R) R
        (ModuleCat.of R R) d (orbitThomClass hR hT w) := by
    refine (singularCohomologyπ_naturality_apply _ _).symm.trans ?_
    have h4 : TopPair.Hom.fst (thomPair V P).orbitPairIso.inv = 𝟙 (thomPair V P).orbitSpace :=
      TopCat.ext fun x => fst_orbitPairIso_inv (P := thomPair V P) x
    refine (congrArg (fun f => TopCat.singularCohomologyMap f d _) h4).trans ?_
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ d) _
  refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
  refine (congrArg (fun f => TopPair.singularCohomologyMap f m _) h1).trans ?_
  refine (singularCohomologyMap_comp_apply _ _ _ _).trans ?_
  refine congrArg (TopPair.singularCohomologyMap P.orbitPairIso.hom m) (h2.trans ?_)
  exact congrArg (fun e => cupRight M (B := P.orbitSpace) (isOpen_orbitImage hA) e k m h
    (TopPair.singularCohomologyMap P.orbitPairIso.inv k a))
      (congrArg (TopCat.singularCohomologyMap s d) h3)

end Euler

variable {k m : ℕ} (h : k + d = m)

/-- **The first homomorphism of the Gysin sequence is the multiplication with `e(X)`**: for an open
invariant set `U ⊇ A` and `b ∈ H^k(X/G, U/G; M)`, the value on the restriction of `b` is the
restriction of `b ⌣ e(X)`. Every class of `H^k(X/G, A/G; M)` is such a restriction by
`CollarRetraction.surjective_restrict_nhd`. -/
theorem pairEuler_restrict (U : Set P.carrier) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hUo : IsOpen U) (hPU : P.sub ⊆ U)
    (b : ((orbitPair G).obj (P.replaceSub U hU)).singularCohomology (ModuleCat.of R R) R M k) :
    pairEuler hR hP r w M k m h
        (TopPair.singularCohomologyMap ((orbitPair G).map (P.toReplaceSub U hU hPU)) k b) =
      TopPair.singularCohomologyMap ((orbitPair G).map (P.toReplaceSub U hU hPU)) m
        (orbitCupRight (P := P.replaceSub U hU) M hUo (orbitEuler hR w hP.thomPair) k m h b) := by
  refine (congrArg (TopPair.singularCohomologyMap ((orbitPair G).map (relThomZero V P)) m)
    (pairThom_restrict hR hP r w M h U hU hUo hPU b)).trans ?_
  refine (singularCohomologyMap_orbit_comp _ _ _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg (TopPair.singularCohomologyMap
    ((orbitPair G).map (P.toReplaceSub U hU hPU)) m)
      (relThomZero_orbitRelThom (P := P.replaceSub U hU) hR w M hP.thomPair hUo h b))
  exact singularCohomologyMap_orbit_comp (P.toReplaceSub U hU hPU)
    (relThomZero V (P.replaceSub U hU)) m _

section Sequence

variable (hΦ : ∀ k m (h : k + d = m), Function.Bijective (pairThom hR hP r w M k m h))

/-- The third homomorphism of the Gysin sequence
`H^n((X × V₀)/G, (A × V₀)/G; M) → H^k(X/G, A/G; M)`, `n + 1 = k + r`: the connecting homomorphism
of the triple, followed by the inverse of the Thom isomorphism. -/
def pairGysinMap (n k : ℕ) (h : n + 1 = k + d) :
    ((orbitPair G).obj (prodSpace (PuncturedRep V) P)).singularCohomology (ModuleCat.of R R) R
        M n →ₗ[R]
      ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k :=
  (LinearEquiv.ofBijective _ (hΦ k (n + 1) h.symm)).symm.toLinearMap ∘ₗ tripleHom V M r n

/-- **The Gysin sequence for orbit spaces of pairs** (relative form of tom Dieck, *Transformation
Groups*, II (9.15)). -/
theorem exact_pairGysin :
    (∀ k m (h : k + d = m), Function.Exact (pairEuler hR hP r w M k m h)
      (pairGysinRestrict P M V m)) ∧
    (∀ n k (h : n + 1 = k + d), Function.Exact (pairGysinRestrict P M V n)
      (pairGysinMap hR hP r w M hΦ n k h)) ∧
    ∀ n k (h : n + 1 = k + d), Function.Exact (pairGysinMap hR hP r w M hΦ n k h)
      (pairEuler hR hP r w M k (n + 1) h.symm) := by
  have := smulCommClass_real_of_complex (G := G) (V := V)
  have hS (n) := bijective_orbit_of_homotopy M (P.prodSpaceZero V) (P.prodSpaceProj V)
    (.of_eq (P.prodSpaceZero_proj V)) (P.prodSpaceProj_zero V) n
  have c0 (n) (y : ((orbitPair G).obj (prodSpace V P)).singularCohomology (ModuleCat.of R R) R
      M n) : pairGysinRestrict P M V n (TopPair.singularCohomologyMap
        ((orbitPair G).map (P.prodSpaceZero V)) n y) =
          TopPair.singularCohomologyMap ((orbitPair G).map (fromPunctured V P)) n y := by
    have h1 : P.prodSpaceProj (PuncturedRep V) = fromPunctured V P ≫ P.prodSpaceProj V := rfl
    change TopPair.singularCohomologyMap ((orbitPair G).map (P.prodSpaceProj (PuncturedRep V))) n
      _ = _
    rw [h1, singularCohomologyMap_orbit_comp, ← singularCohomologyMap_orbit_comp
      (P.prodSpaceProj V), (P.prodSpaceProj_zero V).orbit_congr, singularCohomologyMap_orbit_id]
  have c1 (k m h) (a) : pairEuler hR hP r w M k m h a = TopPair.singularCohomologyMap
      ((orbitPair G).map (P.prodSpaceZero V)) m (TopPair.singularCohomologyMap
        ((orbitPair G).map (toRelThomPair V P)) m (pairThom hR hP r w M k m h a)) :=
    singularCohomologyMap_orbit_comp _ _ _ _
  refine ⟨fun k m h => ?_, fun n k h => ?_, fun n k h => ?_⟩
  · let e := LinearEquiv.ofBijective _ (hΦ k m h)
    refine (exact_iff_of_bijective e.symm _ id e.symm.surjective (hS m) Function.injective_id rfl
      (fun x => (c1 k m h _).trans ?_) (c0 m)).1 (exact_triple (V := V) M r m).1
    exact congrArg (fun x => TopPair.singularCohomologyMap ((orbitPair G).map (P.prodSpaceZero V)) m
      (TopPair.singularCohomologyMap ((orbitPair G).map (toRelThomPair V P)) m x))
        (e.apply_symm_apply x)
  · let e := LinearEquiv.ofBijective _ (hΦ k (n + 1) h.symm)
    exact (exact_iff_of_bijective _ id e.symm (hS n).2 Function.bijective_id e.symm.injective
      (map_zero _) (c0 n) fun _ => rfl).1 (exact_triple (V := V) M r n).2.1
  · let e := LinearEquiv.ofBijective _ (hΦ k (n + 1) h.symm)
    refine (exact_iff_of_bijective (f := tripleHom V M r n)
      (f' := pairGysinMap hR hP r w M hΦ n k h)
      id e.symm _ Function.surjective_id e.symm.bijective
      (hS (n + 1)).1 (map_zero _) (fun _ => rfl) fun x => (c1 k _ h.symm _).trans ?_).1
        (exact_triple (V := V) M r n).2.2
    exact congrArg (fun x => TopPair.singularCohomologyMap ((orbitPair G).map (P.prodSpaceZero V))
      (n + 1) (TopPair.singularCohomologyMap ((orbitPair G).map (toRelThomPair V P)) (n + 1) x))
        (e.apply_symm_apply x)

end Sequence

end TopComb
