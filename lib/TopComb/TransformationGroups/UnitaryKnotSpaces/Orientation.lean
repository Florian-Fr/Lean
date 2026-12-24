module

public import Mathlib.Analysis.Complex.OperatorNorm
public import TopComb.TransformationGroups.UnitaryKnotSpaces.Classes

/-!
# Orientations and the two classes over a homology sphere

Let `X` be a compact contractible manifold with boundary `B` and `A ⊆ B` a locally flat homology
sphere as in `TopComb.UnitaryKnot.exists_two_classes`, and let `S` be a Gram family with a locally
smooth space `W(S)`.

* `TopComb.UnitaryKnot.equivalent_comap_iff`: for a homeomorphism `Φ` of `X` with `Φ(A) = A`, the
  space induced from `W(S)` by `Φ` is equivalent to `W(S)` over `X` if and only if `Φ` acts on
  `H_d(B - A; ℤ) ≅ ℤ` as the identity; otherwise it is equivalent to the other space
  (`TopComb.UnitaryKnot.equivalent_comap_reflect_iff`).
* `TopComb.UnitaryKnot.exists_conj_homeomorph`: for `K = ℂ` the two classes are exchanged by the
  complex conjugation of the group `U(n)`.

They supplement Exercise V.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 294.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Module TauCeti Matrix

namespace TopComb.UnitaryKnot

open AlexanderDuality Cech

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K]

attribute [local instance] finite_scalars

/-! ### Homeomorphisms of the pair -/

section Homology

variable {Y : Type} [TopologicalSpace Y] {ℓ : C(ESphere K, Y)}

/-- **The degree after a self-map of `Y`**: if `ℓ : S^d → Y` is an integral homology equivalence
and `β : Y → Y` acts on `H_d(Y; ℤ)` as the multiplication by `ε`, then the degree of `γ ∘ β ∘ ℓ` is
`ε` times the degree of `γ ∘ ℓ`. -/
theorem linkDegree_comp {β : C(Y, Y)} {ε : ℤ}
    (hβ : β.singularHomologyMap ℤ (finrank ℝ K) = ε • LinearMap.id) (γ : C(Y, ESphere K)) :
    ((γ.comp β).comp ℓ).sphereDegree = ε * (γ.comp ℓ).sphereDegree := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ K = m + 1 :=
    ⟨finrank ℝ K - 1, by have := UnitaryScalars.two_le (K := K); lia⟩
  have hE : finrank ℝ (ESpace K) = m + 2 := by rw [finrank_eSpace, hm]
  rw [hm] at hβ
  obtain ⟨Q⟩ := nonempty_homology_eSphere_equiv K hE
  have h1 := ((γ.comp β).comp ℓ).singularHomologyMap_eq_sphereDegree_smul hE
  have h2 := (γ.comp ℓ).singularHomologyMap_eq_sphereDegree_smul hE
  have h3 : ((γ.comp β).comp ℓ).sphereDegree • Q.symm 1 =
      ε • (γ.comp ℓ).sphereDegree • Q.symm 1 := by
    have h4 : ((γ.comp β).comp ℓ).singularHomologyMap ℤ (m + 1) (Q.symm 1) =
        ((γ.comp β).comp ℓ).sphereDegree • Q.symm 1 := by
      rw [h1]
      rfl
    have h5 : (γ.comp ℓ).singularHomologyMap ℤ (m + 1) (Q.symm 1) =
        (γ.comp ℓ).sphereDegree • Q.symm 1 := by
      rw [h2]
      rfl
    have h6 : β.singularHomologyMap ℤ (m + 1) (ℓ.singularHomologyMap ℤ (m + 1) (Q.symm 1)) =
        ε • ℓ.singularHomologyMap ℤ (m + 1) (Q.symm 1) := by
      rw [hβ]
      rfl
    rw [← h4, ← h5, ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_comp, h6, map_zsmul]
  have h6 := congrArg Q h3
  simpa only [map_zsmul, Q.apply_symm_apply, smul_eq_mul, mul_one] using h6

end Homology

variable {r : ℕ} {B X : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [CompactSpace B] [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [ContractibleSpace X] {c : BoundaryCollar B X} {n k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) ↥(range c.bottom)ᶜ]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin n)) n)
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (hAs : IsIntCohomologySphere A k)
  (hkd : k + finrank ℝ K + 1 = n) {S : C(X, gramCone K)}

/-- The map of `B - A` defined by a map `β` of `B` with `β⁻¹(A) = A`. -/
def complMap {B : Type} [TopologicalSpace B] {A : Set B} (β : C(B, B)) (hβ : ∀ b, b ∈ A ↔ β b ∈ A) :
    C(↥Aᶜ, ↥Aᶜ) :=
  ⟨fun b => ⟨β b, fun h => b.2 ((hβ b).2 h)⟩, by fun_prop⟩

include oB hA oA hAs hkd in
/-- **The class induced by a homeomorphism** `Φ` of `(X, B, A)`, with the restriction `β` to `B`:
if `β` acts on `H_d(B - A; ℤ)` as the multiplication by `ε = ±1`, and `W(S)` is locally smooth,
then the space `W(S ∘ Φ)` induced by `Φ` is equivalent to `W(S)` over `X` if and only if `ε = 1`. -/
theorem equivalent_comap_iff (h : IsGramFamily c.bottom A S) (hne : A.Nonempty)
    (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k (finrank ℝ K + 1) A a)
    (hs : IsLocallySmooth (Un K r) (GramSpace r S)) (Φ : C(X, X)) (β : C(B, B))
    (hΦ : ∀ b, Φ (c.bottom b) = c.bottom (β b)) (hβA : ∀ b, b ∈ A ↔ β b ∈ A)
    (hΦB : ∀ x, Φ x ∈ range c.bottom → x ∈ range c.bottom) {ε : ℤ}
    (hε : (complMap β hβA).singularHomologyMap ℤ (finrank ℝ K) = ε • LinearMap.id) :
    ((h.comap Φ β hΦ hβA hΦB).spaceOver (r := r)).Equivalent (h.spaceOver (r := r)) ↔ ε = 1 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, heA, -⟩ := exists_flatChart (K := K) (hflat a ha)
  have hu := ((isLocallySmooth_iff oB hA oA hAs hkd h hflat he heA).1 hs).ne_zero
  rw [equivalent_iff_linkDegree oB hA oA hAs hkd _ h he heA]
  have h1 : gramAngle (h.comap Φ β hΦ hβA hΦB) = (gramAngle h).comp (complMap β hβA) :=
    ContinuousMap.ext fun b => Subtype.ext (by
      simp only [ContinuousMap.comp_apply, coe_gramAngle, hΦ]
      rfl)
  rw [h1, linkDegree_comp hε, mul_eq_right₀ hu]

include oB hA oA hAs hkd in
/-- **The class induced by a homeomorphism that reverses the orientation of `B - A`**: in the
situation of `equivalent_comap_iff` the induced space is equivalent to the space of the reflected
family if and only if `ε = -1`. -/
theorem equivalent_comap_reflect_iff (h : IsGramFamily c.bottom A S) (hne : A.Nonempty)
    (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k (finrank ℝ K + 1) A a)
    (hs : IsLocallySmooth (Un K r) (GramSpace r S)) (Φ : C(X, X)) (β : C(B, B))
    (hΦ : ∀ b, Φ (c.bottom b) = c.bottom (β b)) (hβA : ∀ b, b ∈ A ↔ β b ∈ A)
    (hΦB : ∀ x, Φ x ∈ range c.bottom → x ∈ range c.bottom) {ε : ℤ}
    (hε : (complMap β hβA).singularHomologyMap ℤ (finrank ℝ K) = ε • LinearMap.id) :
    ((h.comap Φ β hΦ hβA hΦB).spaceOver (r := r)).Equivalent
      ((h.isometry (reflectE K)).spaceOver (r := r)) ↔ ε = -1 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, heA, -⟩ := exists_flatChart (K := K) (hflat a ha)
  have hu := ((isLocallySmooth_iff oB hA oA hAs hkd h hflat he heA).1 hs).ne_zero
  rw [equivalent_iff_linkDegree oB hA oA hAs hkd _ _ he heA]
  have h1 : gramAngle (h.comap Φ β hΦ hβA hΦB) = (gramAngle h).comp (complMap β hβA) :=
    ContinuousMap.ext fun b => Subtype.ext (by
      simp only [ContinuousMap.comp_apply, coe_gramAngle, hΦ]
      rfl)
  rw [h1, linkDegree_comp hε, gramAngle_isometry h, ContinuousMap.comp_assoc,
    ContinuousMap.sphereDegree_comp, sphereDegree_reflectE, mul_left_inj' hu]

/-! ### Complex conjugation -/

section Conjugation

/-- **Complex conjugation of the group `U(n)`**. -/
def conjUn (A : Un ℂ r) : Un ℂ r :=
  ⟨A.1.map (starRingEnd ℂ), by
    have h := (mem_unitaryGroup_iff'.1 A.2)
    refine mem_unitaryGroup_iff'.2 ?_
    have h1 : star (A.1.map (starRingEnd ℂ)) = (star A.1).map (starRingEnd ℂ) := rfl
    rw [h1, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The isometry `(t, z) ↦ (t, z̄)` of `ℝ ⊕ ℂ`. -/
def conjE : ESpace ℂ ≃ₗᵢ[ℝ] ESpace ℂ := prodIsometry (.refl ℝ ℝ) Complex.conjLIE

theorem sphereDegree_conjE : (isometrySphere conjE).sphereDegree = -1 := by
  have h : LinearMap.det ((LinearIsometryEquiv.refl ℝ ℝ).toLinearEquiv : ℝ →ₗ[ℝ] ℝ) = 1 :=
    LinearMap.det_id
  rw [conjE, sphereDegree_prodIsometry, h, Complex.det_conjLIE]
  simp

/-- Complex conjugation of pairs of vectors. -/
def conjPair (M : Pair ℂ r) : Pair ℂ r := (star M.1, star M.2)

theorem conjPair_smul (g : Un ℂ r) (M : Pair ℂ r) : conjPair (g • M) = conjUn g • conjPair M := by
  have h : ∀ u : Vec ℂ r, star (g.1 *ᵥ u) = (conjUn g).1 *ᵥ star u := fun u => funext fun i => by
    simp [mulVec, dotProduct, conjUn]
  exact Prod.ext (h M.1) (h M.2)

theorem pairGram_conjPair (M : Pair ℂ r) :
    pairGram (conjPair M) = ((pairGram M).1, conjE (pairGram M).2) := by
  have h : ∀ u : Vec ℂ r, normSq (star u) = normSq u := fun u => by simp [normSq]
  have h' : star (star M.1) ⬝ᵥ star M.2 = star (star M.1 ⬝ᵥ M.2) := by simp [dotProduct]
  simp only [pairGram, conjPair, h, h']
  refine Prod.ext rfl (congrArg (WithLp.toLp 2) (Prod.ext rfl ?_))
  exact (Complex.conjLIE.map_smul (2 : ℝ) _).symm

section Map

variable {X : Type} [TopologicalSpace X] {S S' : C(X, gramCone ℂ)}

/-- The map `(x, M) ↦ (x, M̄)` from `W(S)` to `W(S')`, where `S'` is the family `(t, z) ↦ (t, z̄)`
of `S`. -/
def conjMap (h : S' = (coneIsometry conjE).comp S) : C(GramSpace r S, GramSpace r S') where
  toFun p := GramSpace.mk (Pullback.fst _ p) (conjPair (Pullback.snd _ p)) (by
    rw [pairGram_conjPair, GramSpace.pairGram_snd, h]
    rfl)
  continuous_toFun := by
    have h₂ : Continuous fun p : GramSpace r S => (Pullback.snd _ p : Pair ℂ r) :=
      (Pullback.snd (gramOrbitMap r S)).continuous
    exact GramSpace.continuous_mk (Pullback.fst (gramOrbitMap r S)).continuous
      ((continuous_star.comp (continuous_fst.comp h₂)).prodMk
        (continuous_star.comp (continuous_snd.comp h₂))) _

theorem conjMap_conjMap (h : S' = (coneIsometry conjE).comp S)
    (h' : S = (coneIsometry conjE).comp S') (p : GramSpace r S) : conjMap h' (conjMap h p) = p :=
  Subtype.ext (Prod.ext rfl (Prod.ext (star_star _) (star_star _)))

/-- **Conjugation of `W(S)`**: the homeomorphism `θ(x, M) = (x, M̄)` from `W(S)` to the space of the
family `(t, z) ↦ (t, z̄)` of `S`. -/
def conjHomeomorph (S : C(X, gramCone ℂ)) :
    GramSpace r S ≃ₜ GramSpace r ((coneIsometry conjE).comp S) :=
  have h : S = (coneIsometry conjE).comp ((coneIsometry conjE).comp S) :=
    ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (WithLp.ofLp_injective 2
      (Prod.ext rfl (star_star _).symm)))
  { toFun := conjMap rfl
    invFun := conjMap h
    left_inv := conjMap_conjMap _ _
    right_inv := conjMap_conjMap _ _
    continuous_toFun := (conjMap _).continuous
    continuous_invFun := (conjMap _).continuous }

theorem conjHomeomorph_smul (S : C(X, gramCone ℂ)) (g : Un ℂ r) (p : GramSpace r S) :
    conjHomeomorph S (g • p) = conjUn g • conjHomeomorph S p :=
  Subtype.ext (Prod.ext rfl (conjPair_smul g _))

end Map

include oB hA oA hAs in
/-- **Complex conjugation of `U(n)` exchanges the two classes**: let `S` be a Gram family over `X`.
There is a homeomorphism `θ` over `X` from `W(S)` to the space of the reflected family with
`θ(g p) = ḡ θ(p)` for `g ∈ U(n)`. -/
theorem exists_conj_homeomorph (hkd : k + finrank ℝ ℂ + 1 = n) {S : C(X, gramCone ℂ)}
    (h : IsGramFamily c.bottom A S) (hne : A.Nonempty)
    (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k (finrank ℝ ℂ + 1) A a) :
    ∃ θ : GramSpace r S ≃ₜ GramSpace r ((coneIsometry (reflectE ℂ)).comp S),
      (∀ p, Pullback.fst _ (θ p) = Pullback.fst _ p) ∧
        ∀ (g : Un ℂ r) p, θ (g • p) = conjUn g • θ p := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, heA, -⟩ := exists_flatChart (K := ℂ) (hflat a ha)
  obtain ⟨θ, hθ⟩ := (equivalent_iff_linkDegree (r := r) oB hA oA hAs hkd (h.isometry conjE)
    (h.isometry (reflectE ℂ)) he heA).2 (by
      rw [gramAngle_isometry h, gramAngle_isometry h, ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc, ContinuousMap.sphereDegree_comp, ContinuousMap.sphereDegree_comp,
        sphereDegree_conjE, sphereDegree_reflectE])
  refine ⟨(conjHomeomorph S).trans θ.toHomeomorph, fun p => hθ (conjHomeomorph S p), fun g p => ?_⟩
  change θ (conjHomeomorph S (g • p)) = _
  rw [conjHomeomorph_smul]
  exact θ.map_smul _ _

end Conjugation

end TopComb.UnitaryKnot
