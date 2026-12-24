module

public import TopComb.Mackey.RelativeThom.OrbitRelativeThom

/-!
# The Thom isomorphism for orbit spaces of pairs

Let `G` be a finite group, `V ≠ 0` a complex representation of real dimension `r`, `R` a commutative
ring in which `|G|` is invertible, and `(X, A)` a `G`-complex with a subcomplex. There is exactly
one homomorphism

`Φ : H^k(X/G, A/G; M) → H^{k+r}((X × V)/G, (A × V ∪ X × V₀)/G; M)`

with `Φ(b|(X/G, A/G)) = (q^*b ⌣ t(X))|` for all open invariant sets `U ⊇ A` and all classes
`b ∈ H^k(X/G, U/G; M)`, and `Φ` is an isomorphism (`pairThom`, `pairThom_restrict`,
`existsUnique_pairThom`, `bijective_pairThom`). It is natural in `(X, A)` (`pairThom_naturality`).
This is the relative form of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.14),
p. 167, with `(V, V₀)` in place of `(DV, SV)`.

The proof replaces `(X, A)` by its open collar `(X × 0 ∪ A × [0, 1], A × (0, 1])`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopPair TauCeti Module Set Topology

namespace TopComb

universe u

open GSpacePair

section Homotopy

variable {G : Type u} [Group G] {P Q : GSpacePair G} {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

/-- `G`-homotopic maps of pairs induce the same homomorphism on the cohomology of the orbit
pairs. -/
theorem GSpacePair.GHomotopic.orbit_congr {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) (n : ℕ)
    (x : ((orbitPair G).obj Q).singularCohomology (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map f₀) n x =
      TopPair.singularCohomologyMap ((orbitPair G).map f₁) n x :=
  ConcreteCategory.congr_hom (h.orbitPair_homotopic.some.congr_singularCohomologyMap
    (ModuleCat.of R R) R M n) x

theorem singularCohomologyMap_orbit_comp {S : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ S) (n : ℕ)
    (x : ((orbitPair G).obj S).singularCohomology (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map (f ≫ h)) n x =
      TopPair.singularCohomologyMap ((orbitPair G).map f) n
        (TopPair.singularCohomologyMap ((orbitPair G).map h) n x) := by
  rw [Functor.map_comp, singularCohomologyMap_comp_apply]

theorem singularCohomologyMap_orbit_id (n : ℕ)
    (x : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((orbitPair G).map (𝟙 P)) n x = x := by
  rw [CategoryTheory.Functor.map_id, singularCohomologyMap_id]
  rfl

variable (M) in
/-- Equivariant homotopy equivalences of pairs induce isomorphisms on the cohomology of the orbit
pairs. -/
theorem bijective_orbit_of_homotopy (f : P ⟶ Q) (g : Q ⟶ P) (h : GHomotopic (f ≫ g) (𝟙 P))
    (h' : GHomotopic (g ≫ f) (𝟙 Q)) (n : ℕ) : Function.Bijective
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        ((orbitPair G).map f) n) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨TopPair.singularCohomologyMap ((orbitPair G).map g) n, fun x => ?_, fun x => ?_⟩
  · rw [← singularCohomologyMap_orbit_comp, h'.orbit_congr, singularCohomologyMap_orbit_id]
  · rw [← singularCohomologyMap_orbit_comp, h.orbit_congr, singularCohomologyMap_orbit_id]

end Homotopy

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousConstSMul G V]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
variable (V) in
/-- The comparison of the Bredon chains with the chains of the orbit spaces is a quasi-isomorphism
for `X`, `A`, `X × V₀` and `A × V₀`. -/
structure OrbitComparable [Finite G] (P : GSpacePair G) : Prop where
  space : QuasiIso ((orbitComparison G IntLift).app ((absSpace G).obj P))
  sub : QuasiIso ((orbitComparison G IntLift).app ((absSub G).obj P))
  space_punctured : QuasiIso ((orbitComparison G IntLift).app
    (prodSpace (PuncturedRep V) ((absSpace G).obj P)))
  sub_punctured : QuasiIso ((orbitComparison G IntLift).app
    (prodSpace (PuncturedRep V) ((absSub G).obj P)))

variable [Finite G] {P Q : GSpacePair G}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem OrbitComparable.pair (hP : OrbitComparable V P) :
    QuasiIso ((orbitComparison G IntLift).app P) :=
  (excisiveClass_orbitComparison IntLift).pair P hP.sub hP.space

omit [FiniteDimensional ℂ V] in
theorem OrbitComparable.collar (hP : OrbitComparable V P) (r : CollarRetraction P) :
    QuasiIso ((orbitComparison G IntLift).app P.collar) ∧
      QuasiIso ((orbitComparison G IntLift).app (P.collar.relThomPair V)) ∧
        QuasiIso ((orbitComparison G IntLift).app (P.collar.thomPair V)) := by
  have := smulCommClass_real_of_complex (G := G) (V := V)
  have h𝒬 := excisiveClass_orbitComparison (G := G) IntLift
  exact ⟨h𝒬.homotopy r.section' P.collarProj r.section_collarProj r.collarProj_section hP.pair,
    h𝒬.collarThom r (quasiIso_orbitComparison_prodSpace_rep IntLift _ hP.space)
      (quasiIso_orbitComparison_prodSpace_rep IntLift _ hP.sub) hP.space_punctured
        hP.sub_punctured⟩

omit [FiniteDimensional ℂ V] in
theorem OrbitComparable.thomPair (hP : OrbitComparable V P) :
    QuasiIso ((orbitComparison G IntLift).app (P.thomPair V)) := by
  have := smulCommClass_real_of_complex (G := G) (V := V)
  have h𝒬 := excisiveClass_orbitComparison (G := G) IntLift
  refine h𝒬.pair _ ((h𝒬.iff_of_iso ?_).1 hP.space_punctured) ((h𝒬.iff_of_iso ?_).1
    (quasiIso_orbitComparison_prodSpace_rep (V := V) IntLift _ hP.space))
  · exact
      { hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, PuncturedRep.continuous_prodMk⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        inv := ⟨⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), PuncturedRep.continuous_prodFst⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  · exact { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩
            hom_inv_id := rfl
            inv_hom_id := rfl }

section Thom

variable {R : Type u} [CommRing R] (hR : IsUnit (Nat.card G : R)) (hP : OrbitComparable V P)
  (hQ : OrbitComparable V Q) (r : CollarRetraction P) (rQ : CollarRetraction Q) {d : ℕ}
  (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) d)
  (M : ModuleCat.{u} R)

include r in
variable (V) in
omit [Finite G] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem bijective_relThomPairMap_collarProj (n : ℕ) : Function.Bijective
    (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) n) :=
  bijective_orbit_of_homotopy M _ (relThomPairMap r.section')
    (r.collarProj_section.relThomPairMap (V := V)) (r.section_collarProj.relThomPairMap (V := V)) n

/-- **The Thom homomorphism for orbit spaces of pairs**
`H^k(X/G, A/G; M) → H^m((X × V)/G, (A × V ∪ X × V₀)/G; M)`, for a pair with a collar retraction. -/
def pairThom (k m : ℕ) (h : k + d = m) :
    ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R M m :=
  (LinearEquiv.ofBijective (TopPair.singularCohomologyMap
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) m).hom
    (bijective_relThomPairMap_collarProj V r M m)).symm.toLinearMap ∘ₗ
    orbitRelThom hR (hP.collar r).2.2 w M P.isOpen_collar_sub k m h ∘ₗ
      (TopPair.singularCohomologyMap ((orbitPair G).map P.collarProj) k).hom

variable {k m : ℕ} (h : k + d = m)

theorem collarProj_pairThom
    (a : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k) :
    TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) m
        (pairThom hR hP r w M k m h a) =
      orbitRelThom hR (hP.collar r).2.2 w M P.isOpen_collar_sub k m h
        (TopPair.singularCohomologyMap ((orbitPair G).map P.collarProj) k a) :=
  LinearEquiv.apply_ofBijective_symm_apply (TopPair.singularCohomologyMap
      ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) m).hom
    (h := bijective_relThomPairMap_collarProj V r M m) _

/-- **The Thom homomorphism of a pair is the multiplication with `t(Y)`**: for a map
`f : (X, A) → (Y, B)` with `B` open in `Y` and a class `b ∈ H^k(Y/G, B/G; M)`, the value on
`f^*b` is the image of `q^*b ⌣ t(Y)`. -/
theorem pairThom_map_open (hB : IsOpen Q.sub)
    (hT : QuasiIso ((orbitComparison G IntLift).app (Q.thomPair V))) (f : P ⟶ Q)
    (b : ((orbitPair G).obj Q).singularCohomology (ModuleCat.of R R) R M k) :
    pairThom hR hP r w M k m h (TopPair.singularCohomologyMap ((orbitPair G).map f) k b) =
      TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) f)) m
        (orbitRelThom hR hT w M hB k m h b) := by
  refine (bijective_relThomPairMap_collarProj V r M m).1 ?_
  rw [collarProj_pairThom, ← singularCohomologyMap_orbit_comp, ← singularCohomologyMap_orbit_comp,
    ← relThomPairMap_comp]
  exact orbitRelThom_naturality hR (hP.collar r).2.2 hT w M P.isOpen_collar_sub hB h
    (P.collarProj ≫ f) b

/-- **The defining property of the Thom homomorphism of a pair**: for an open invariant set
`U ⊇ A` and `b ∈ H^k(X/G, U/G; M)` the value on the restriction of `b` to `(X/G, A/G)` is the
restriction of `q^*b ⌣ t(X)`. -/
theorem pairThom_restrict (U : Set P.carrier) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hUo : IsOpen U) (hPU : P.sub ⊆ U)
    (b : ((orbitPair G).obj (P.replaceSub U hU)).singularCohomology (ModuleCat.of R R) R M k) :
    pairThom hR hP r w M k m h
        (TopPair.singularCohomologyMap ((orbitPair G).map (P.toReplaceSub U hU hPU)) k b) =
      TopPair.singularCohomologyMap ((orbitPair G).map
        (relThomPairMap (V := V) (P.toReplaceSub U hU hPU))) m
          (orbitRelThom (P := P.replaceSub U hU) hR hP.thomPair w M hUo k m h b) :=
  pairThom_map_open (Q := P.replaceSub U hU) hR hP r w M h hUo hP.thomPair _ b

omit [Finite G] in
/-- Every class of `H^k(X/G, A/G; M)` is the restriction of a class of `H^k(X/G, N/G; M)`, for the
open neighbourhood `N` of `A` given by a collar retraction. -/
theorem _root_.TopComb.GSpacePair.CollarRetraction.surjective_restrict_nhd (k : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      ((orbitPair G).map (P.toReplaceSub r.nhd r.smul_mem_nhd r.subset_nhd)) k) := by
  let s : P.replaceSub r.nhd r.smul_mem_nhd ⟶ P.collar :=
    ⟨r.section'.toMap, r.section'.map_smul, fun hx => hx⟩
  have hs : P.toReplaceSub r.nhd r.smul_mem_nhd r.subset_nhd ≫ s = r.section' := rfl
  intro a
  obtain ⟨c, rfl⟩ := (bijective_orbit_of_homotopy M r.section' P.collarProj r.section_collarProj
    r.collarProj_section k).2 a
  exact ⟨TopPair.singularCohomologyMap ((orbitPair G).map s) k c, by
    rw [← singularCohomologyMap_orbit_comp, hs]⟩

include r in
/-- **The Thom homomorphism of a pair is determined by the multiplication with `t(X)`.** -/
theorem existsUnique_pairThom :
    ∃! Φ : ((orbitPair G).obj P).singularCohomology (ModuleCat.of R R) R M k →ₗ[R]
      ((orbitPair G).obj (relThomPair V P)).singularCohomology (ModuleCat.of R R) R M m,
      ∀ (U : Set P.carrier) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUo : IsOpen U)
        (hPU : P.sub ⊆ U)
        (b : ((orbitPair G).obj (P.replaceSub U hU)).singularCohomology (ModuleCat.of R R) R M k),
        Φ (TopPair.singularCohomologyMap ((orbitPair G).map (P.toReplaceSub U hU hPU)) k b) =
          TopPair.singularCohomologyMap ((orbitPair G).map
            (relThomPairMap (V := V) (P.toReplaceSub U hU hPU))) m
              (orbitRelThom (P := P.replaceSub U hU) hR hP.thomPair w M hUo k m h b) := by
  refine ⟨pairThom hR hP r w M k m h, pairThom_restrict hR hP r w M h, fun Φ hΦ => ?_⟩
  ext a
  obtain ⟨b, rfl⟩ := r.surjective_restrict_nhd M k a
  exact (hΦ _ _ r.isOpen_nhd _ b).trans (pairThom_restrict hR hP r w M h _ _ r.isOpen_nhd _ b).symm

/-- The Thom homomorphism of a pair does not depend on the collar retraction. -/
theorem pairThom_eq (r' : CollarRetraction P) :
    pairThom hR hP r w M k m h = pairThom hR hP r' w M k m h :=
  (existsUnique_pairThom hR hP r w M h).unique (pairThom_restrict hR hP r w M h)
    (pairThom_restrict hR hP r' w M h)

/-- **Naturality** of the Thom homomorphisms of pairs. -/
theorem pairThom_naturality (f : P ⟶ Q)
    (a : ((orbitPair G).obj Q).singularCohomology (ModuleCat.of R R) R M k) :
    pairThom hR hP r w M k m h (TopPair.singularCohomologyMap ((orbitPair G).map f) k a) =
      TopPair.singularCohomologyMap ((orbitPair G).map (relThomPairMap (V := V) f)) m
        (pairThom hR hQ rQ w M k m h a) := by
  obtain ⟨b, rfl⟩ := rQ.surjective_restrict_nhd M k a
  rw [pairThom_restrict hR hQ rQ w M h _ _ rQ.isOpen_nhd, ← singularCohomologyMap_orbit_comp,
    ← singularCohomologyMap_orbit_comp, ← relThomPairMap_comp]
  exact pairThom_map_open (Q := Q.replaceSub rQ.nhd rQ.smul_mem_nhd) hR hP r w M h rQ.isOpen_nhd
    hQ.thomPair _ b

/-- **The Thom isomorphism for orbit spaces of pairs** (relative form of tom Dieck,
*Transformation Groups*, II (9.14)). -/
theorem bijective_pairThom (hV : 1 ≤ finrank ℂ V)
    (w : (fibrePair V).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) (finrank ℝ V))
    (hw : Submodule.span R {w} = ⊤) {k m : ℕ} (h : k + finrank ℝ V = m) :
    Function.Bijective (pairThom hR hP r w M k m h) := by
  have h1 := bijective_orbitRelThom hR (hP.collar r).2.2 M P.isOpen_collar_sub (hP.collar r).1
    (hP.collar r).2.1 hV w hw h
  have h2 := bijective_orbit_of_homotopy M P.collarProj r.section' r.collarProj_section
    r.section_collarProj k
  exact (LinearEquiv.ofBijective (TopPair.singularCohomologyMap
    ((orbitPair G).map (relThomPairMap (V := V) P.collarProj)) m).hom
      (bijective_relThomPairMap_collarProj V r M m)).symm.bijective.comp (h1.comp h2)

end Thom

section Subcomplex

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {K : RelGCWComplex G (univ : Set X) ∅} {A : Set X}

omit [Finite G] [DiscreteTopology G] in
/-- The pair `(X, A)` of a `G`-complex and a subcomplex. -/
def subcomplexPair (hA : K.IsSubcomplex A ∅) : GSpacePair G where
  carrier := X
  sub := A
  smul_mem g _ hx := hA.smul_mem g _ hx

omit [Finite G] in
theorem nonempty_collarRetraction_subcomplex (hA : K.IsSubcomplex A ∅) :
    Nonempty (CollarRetraction (subcomplexPair hA)) :=
  have : ContinuousSMul G (subcomplexPair hA).carrier := inferInstanceAs (ContinuousSMul G X)
  (subcomplexPair hA).nonempty_collarRetraction (RelGCWComplex.isGCofibration hA.rel)

variable (V) in
/-- The comparisons are quasi-isomorphisms for a `G`-complex and a subcomplex. -/
theorem orbitComparable_subcomplex (hA : K.IsSubcomplex A ∅) :
    OrbitComparable V (subcomplexPair hA) := by
  have := smulCommClass_real_of_complex (G := G) (V := V)
  have : FiniteDimensional ℝ V := inferInstance
  have h𝒬 := excisiveClass_orbitComparison (G := G) IntLift
  let e1 : K.spacePair ≅ (absSpace G).obj (subcomplexPair hA) :=
    { hom := ⟨⟨fun x => x.1, continuous_subtype_val⟩, fun _ _ => rfl, fun h => h⟩
      inv := ⟨⟨fun x => ⟨x, trivial⟩, Continuous.subtype_mk (X := X) continuous_id _⟩,
        fun _ _ => rfl, fun h => h⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e2 : hA.toRelGCWComplex.spacePair ≅ (absSub G).obj (subcomplexPair hA) :=
    { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h⟩
      inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have h𝒬' := h𝒬.productWith (PuncturedRep V)
  exact ⟨(h𝒬.iff_of_iso e1).1 (quasiIso_orbitComparison K IntLift),
    (h𝒬.iff_of_iso e2).1 (quasiIso_orbitComparison hA.toRelGCWComplex IntLift),
    (h𝒬'.iff_of_iso e1).1 (quasiIso_orbitComparison_prodSpace_punctured (V := V) IntLift K),
    (h𝒬'.iff_of_iso e2).1
      (quasiIso_orbitComparison_prodSpace_punctured (V := V) IntLift hA.toRelGCWComplex)⟩

end Subcomplex

end TopComb
