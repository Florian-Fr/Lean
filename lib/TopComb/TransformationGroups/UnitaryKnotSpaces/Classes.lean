module

public import TopComb.Homotopy.ManifoldCWType
public import TopComb.TransformationGroups.UnitaryKnotSpaces.Classification
public import TopComb.TransformationGroups.UnitaryKnotSpaces.FixedChart
public import TopComb.TransformationGroups.UnitaryKnotSpaces.LinkDegree
public import TopComb.TransformationGroups.UnitaryKnotSpaces.LinkingSphere

/-!
# The two classes of locally smooth spaces over a homology sphere

Let `K` be `ℂ` or `ℍ`, `d = dim K`, let `X` be a compact contractible manifold with boundary `B` of
dimension `k + d + 2`, and let `A ⊆ B` be a closed nonempty locally flat submanifold of dimension
`k` which is an integral homology sphere. We consider the `U_n(K)`-spaces over `X`, `n ≥ 2`, with
the orbit types `U_n/U_n` on `A`, `U_n/U_{n-1}` on `B - A` and `U_n/U_{n-2}` on `X - B`.

* `TopComb.UnitaryKnot.isLocallySmooth_iff`: the space `W(S)` of a Gram family `S` is locally smooth
  if and only if its angle `ω : B - A → S^d` has degree `±1` on a linking sphere, and then it has
  this degree on every linking sphere.
* `TopComb.UnitaryKnot.exists_two_classes`: there are exactly two classes of locally smooth spaces,
  and they are exchanged by a reflection of `ℝ ⊕ K`.

This is Exercise V.6 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 294.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Module TauCeti

namespace TopComb

open AlexanderDuality Cech

/-- **Locally flat points of codimension `m`**: the set `A ⊆ B` is a locally flat submanifold of
dimension `k` and codimension `m` at `a` when there is an open embedding `e : ℝᵏ × ℝᵐ → B` with
`e(0, 0) = a` and `e⁻¹(A) = ℝᵏ × 0`. -/
def IsLocallyFlatOfCodim {B : Type} [TopologicalSpace B] (k m : ℕ) (A : Set B) (a : B) : Prop :=
  ∃ e : C(EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m), B), IsOpenEmbedding e ∧
    (∀ p, e p ∈ A ↔ p.2 = 0) ∧ e (0, 0) = a

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K]

attribute [local instance] finite_scalars

/-- Flat charts modelled on `ℝᵏ × (ℝ ⊕ K)`. -/
theorem exists_flatChart {B : Type} [TopologicalSpace B] {k : ℕ} {A : Set B} {a : B}
    (h : IsLocallyFlatOfCodim k (finrank ℝ K + 1) A a) :
    ∃ e : C(EuclideanSpace ℝ (Fin k) × ESpace K, B), IsOpenEmbedding e ∧
      (∀ p, e p ∈ A ↔ p.2 = 0) ∧ e (0, 0) = a := by
  obtain ⟨e, he, heA, ha⟩ := h
  let L : ESpace K ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ K + 1)) :=
    .ofFinrankEq (by rw [finrank_eSpace, finrank_euclideanSpace_fin])
  let H := (Homeomorph.refl (EuclideanSpace ℝ (Fin k))).prodCongr L.toHomeomorph
  refine ⟨e.comp (H : C(_, _)), he.comp H.isOpenEmbedding, fun p => (heA _).trans ?_, ?_⟩
  · exact L.map_eq_zero_iff (x := p.2)
  · rw [← ha]
    exact congrArg e (Prod.ext rfl L.map_zero)

/-! ### Reflections of Gram families -/

section Reflect

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {j : C(B, X)} {A : Set B}
  {S : C(X, gramCone K)}

/-- The map `(r, w) ↦ (r, ρ w)` of the cone of Gram matrices, for a linear isometry `ρ`. -/
def coneIsometry (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K) : C(gramCone K, gramCone K) :=
  ⟨fun p => ⟨(p.1.1, ρ p.1.2), (ρ.norm_map _).trans_le p.2⟩, by fun_prop⟩

omit [StarRing K] [UnitaryScalars K] in
/-- **The composition of a Gram family with a linear isometry** is a Gram family. -/
theorem IsGramFamily.isometry (h : IsGramFamily j A S) (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K) :
    IsGramFamily j A ((coneIsometry ρ).comp S) where
  zero := h.zero
  pos := h.pos
  boundary b := (ρ.norm_map _).trans (h.boundary b)
  interior x hx := (ρ.norm_map _).trans_lt (h.interior x hx)

omit [StarRing K] [UnitaryScalars K] in
theorem gramAngle_isometry (h : IsGramFamily j A S) (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K) :
    gramAngle (h.isometry ρ) = (isometrySphere ρ).comp (gramAngle h) :=
  ContinuousMap.ext fun _ => Subtype.ext (map_smul ρ _ _).symm

end Reflect

/-! ### Local smoothness and the degree -/

/-- The complement `B - A` has the homotopy type of a CW complex. -/
theorem cwType_compl {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] {A : Set B} (hA : IsClosed A) : CWType ↥Aᶜ := by
  let U : Opens B := ⟨Aᶜ, hA.isOpen_compl⟩
  have : LocallyCompactSpace U :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) U
  exact cwType_of_chartedSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) U

variable {r : ℕ} {B X : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [CompactSpace B] [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [ContractibleSpace X] (c : BoundaryCollar B X) {n k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) ↥(range c.bottom)ᶜ]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin n)) n)
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) (hAs : IsIntCohomologySphere A k)
  (hkd : k + finrank ℝ K + 1 = n)

include c in
omit [SecondCountableTopology B] in
/-- The boundary has no cohomology in the degrees `0 < p < n`. -/
theorem subsingleton_cohomology_boundary (hn : 2 ≤ n) (p : ℕ) (hp : p ≠ 0) (hpn : p < n) :
    Subsingleton (cohomology PUnit.{1} B ∅ intModule p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  exact c.subsingleton_cohomology_boundary (k := m) hp hpn

include c oB in
/-- The boundary is path connected. -/
theorem pathConnectedSpace_boundary (hn : 2 ≤ n) : PathConnectedSpace B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  have := c.contractibleSpace_interior
  obtain ⟨f, hf⟩ := c.exists_top_iso (k := m)
  let e := (AddEquiv.ofBijective (topDuality oB finrank_euclideanSpace_fin).hom.toAddMonoidHom
    (bijective_topDuality oB finrank_euclideanSpace_fin)).symm
  exact pathConnectedSpace_of_zeroth (f.comp e.toAddMonoidHom) (hf.comp e.bijective)

include c oB hA oA hAs hkd in
/-- **The linking spheres are integral homology equivalences** `S^d → B - A`. -/
theorem intHomologyEquivalence_link {e : C(EuclideanSpace ℝ (Fin k) × ESpace K, B)}
    (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) :
    IntHomologyEquivalence (linkMap e heA) := by
  have h2 := UnitaryScalars.two_le (K := K)
  have := pathConnectedSpace_boundary c oB (by lia)
  exact intHomologyEquivalence_linkMap oB (subsingleton_cohomology_boundary c (by lia)) hA oA hAs
    hkd he heA

include c oB hA oA hkd in
/-- The complement `B - A` is path connected. -/
theorem pathConnectedSpace_compl {e : C(EuclideanSpace ℝ (Fin k) × ESpace K, B)}
    (heA : ∀ p, e p ∈ A ↔ p.2 = 0) : PathConnectedSpace ↥Aᶜ := by
  have h2 := UnitaryScalars.two_le (K := K)
  have := pathConnectedSpace_boundary c oB (by lia)
  have := simplyConnectedSpace_eSphere K
  obtain ⟨z⟩ : Nonempty (ESphere K) := inferInstance
  exact pathConnectedSpace_complOpens oB hA oA (by lia) ⟨_, (linkMap e heA z).2⟩

variable {c} {S S' : C(X, gramCone K)}

include oB hA oA hAs hkd in
/-- **The classes of the spaces of Gram families** are given by the degree on a linking sphere. -/
theorem equivalent_iff_linkDegree (h : IsGramFamily c.bottom A S) (h' : IsGramFamily c.bottom A S')
    {e : C(EuclideanSpace ℝ (Fin k) × ESpace K, B)} (he : IsOpenEmbedding e)
    (heA : ∀ p, e p ∈ A ↔ p.2 = 0) :
    (h.spaceOver (r := r)).Equivalent (h'.spaceOver (r := r)) ↔
      ((gramAngle h).comp (linkMap e heA)).sphereDegree =
        ((gramAngle h').comp (linkMap e heA)).sphereDegree := by
  have hℓ := intHomologyEquivalence_link c oB hA oA hAs hkd he heA
  have := cwType_compl n hA
  have := pathConnectedSpace_compl c oB hA oA hkd heA
  have := metrizableSpace_of_t3_secondCountable X
  rw [h.equivalent_iff hA h', homotopic_iff_linkDegree hℓ]

include oB hA oA hAs hkd in
/-- **Local smoothness and the degree**: let `A` be locally flat and `e` a flat chart. The space
`W(S)` is locally smooth if and only if the angle of `S` has degree `±1` on the linking sphere of
`e`. -/
theorem isLocallySmooth_iff (h : IsGramFamily c.bottom A S)
    (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k (finrank ℝ K + 1) A a)
    {e : C(EuclideanSpace ℝ (Fin k) × ESpace K, B)} (he : IsOpenEmbedding e)
    (heA : ∀ p, e p ∈ A ↔ p.2 = 0) :
    IsLocallySmooth (Un K r) (GramSpace r S) ↔
      IsUnit ((gramAngle h).comp (linkMap e heA)).sphereDegree := by
  have hℓ := intHomologyEquivalence_link c oB hA oA hAs hkd he heA
  constructor
  · intro hs
    let p : GramSpace r S := GramSpace.mk (c.bottom (e (0, 0)))
      (gramSection (S (c.bottom (e (0, 0))))) (pairGram_gramSection (S _).2)
    obtain ⟨F, hF⟩ := hs p
    obtain ⟨φ, hφ⟩ := exists_rightInverse_angle h he heA (p := p) (q := (0, 0)) rfl rfl hF
    exact isUnit_linkDegree hℓ hφ
  · intro hu p
    have := cwType_compl n hA
    by_cases hB : Pullback.fst _ p ∈ range c.bottom
    · obtain ⟨b, hb⟩ := hB
      by_cases hbA : b ∈ A
      · obtain ⟨e', he', heA', hb'⟩ := exists_flatChart (K := K) (hflat b hbA)
        have hℓ' := intHomologyEquivalence_link c oB hA oA hAs hkd he' heA'
        -- a right inverse from the first linking sphere
        obtain ⟨ρ, hρ⟩ := exists_homotopic_isometrySphere hu
        have h1 : ((gramAngle h).comp ((linkMap e heA).comp (isometrySphere ρ.symm))).Homotopic
            (.id _) := by
          have h2 := hρ.comp (.refl (isometrySphere ρ.symm))
          have h3 : (isometrySphere ρ).comp (isometrySphere ρ.symm) = .id (ESphere K) :=
            ContinuousMap.ext fun z => Subtype.ext (ρ.apply_symm_apply z)
          rwa [h3] at h2
        obtain ⟨ρ', hρ'⟩ := exists_homotopic_isometrySphere (isUnit_linkDegree hℓ' h1)
        exact exists_isLinearSlice_flat c h he' heA' ρ' hρ' p (0, 0) (by rw [hb', hb])
      · -- a chart of `B - A`
        obtain ⟨f, hf, q, hq⟩ := isLocallyEuclideanAt_of_chartedSpace
          (E := EuclideanSpace ℝ (Fin n))
          (⟨b, hbA⟩ : (⟨Aᶜ, hA.isOpen_compl⟩ : Opens B))
        let L : (EuclideanSpace ℝ (Fin k) × ESpace K) ≃L[ℝ]
            EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
          .ofFinrankEq (by
            rw [finrank_prod, finrank_eSpace, finrank_euclideanSpace_fin,
              finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hkd, add_assoc])
        refine exists_isLinearSlice_boundary c h
          (e := ⟨fun q => (f (L q)).1,
            continuous_subtype_val.comp (hf.continuous.comp L.continuous)⟩)
          (hA.isOpen_compl.isOpenEmbedding_subtypeVal.comp (hf.comp L.toHomeomorph.isOpenEmbedding))
          (fun q => (f (L q)).2) p (L.symm q) ?_
        rw [← hb]
        change _ = c.bottom (f (L (L.symm q))).1
        rw [L.apply_symm_apply, hq]
    · -- a chart of `X - B`
      have hO : IsOpen (range c.bottom)ᶜ := c.isClosed_range_bottom.isOpen_compl
      obtain ⟨f, hf, q, hq⟩ := isLocallyEuclideanAt_of_chartedSpace
        (E := EuclideanSpace ℝ (Fin (n + 1)))
        (⟨_, hB⟩ : ↥(range c.bottom)ᶜ)
      let L : (EuclideanSpace ℝ (Fin k) × (ℝ × ESpace K)) ≃L[ℝ]
          EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :=
        .ofFinrankEq (by
          rw [finrank_prod, finrank_prod, finrank_eSpace, finrank_euclideanSpace_fin,
            finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_self, ← hkd]
          ring)
      refine exists_isLinearSlice_interior (f := ⟨fun q => (f (L q)).1,
          continuous_subtype_val.comp (hf.continuous.comp L.continuous)⟩)
        (hO.isOpenEmbedding_subtypeVal.comp (hf.comp L.toHomeomorph.isOpenEmbedding))
        (fun q => h.interior _ (f (L q)).2) p ⟨L.symm q, ?_⟩
      change (f (L (L.symm q))).1 = _
      rw [L.apply_symm_apply, hq]

include oB hA oA hAs hkd in
variable (c) in
/-- **The two classes** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.6
(p. 294)): let `X` be a compact contractible manifold with boundary `B` of dimension `k + d + 2`,
`d = dim K`, and `A ⊆ B` a closed nonempty locally flat oriented submanifold of dimension `k` which
is an integral homology sphere. There are Gram families `S₀` and `S₁ = (1 ⊕ ρ) S₀`, `ρ` the
reflection of `ℝ ⊕ K`, such that for every `n ≥ 2` the `U_n(K)`-spaces `W(S₀)` and `W(S₁)` are
locally smooth and each locally smooth `U_n(K)`-space over `X` with the orbit types `U_n/U_n` on
`A`, `U_n/U_{n-1}` on `B - A` and `U_n/U_{n-2}` on `X - B` is equivalent over `X` to exactly one of
them. -/
theorem exists_two_classes (hne : A.Nonempty)
    (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k (finrank ℝ K + 1) A a) :
    ∃ (S : Fin 2 → C(X, gramCone K)) (h : ∀ i, IsGramFamily c.bottom A (S i)),
      S 1 = (coneIsometry (reflectE K)).comp (S 0) ∧
      ∀ r : ℕ, (∀ i, IsLocallySmooth (Un K r) (GramSpace r (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (Un K r) M]
          [ContinuousSMul (Un K r) M] (s : SpaceOver (knotStructure K r c.bottom A) M),
          IsLocallySmooth (Un K r) M → ∃! i, s.Equivalent ((h i).spaceOver (r := r)) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, heA, -⟩ := exists_flatChart (K := K) (hflat a ha)
  have hℓ := intHomologyEquivalence_link c oB hA oA hAs hkd he heA
  have := cwType_compl n hA
  have := metrizableSpace_of_t3_secondCountable X
  obtain ⟨γ, hγ⟩ := exists_comp_link_homotopic hℓ (.id (ESphere K))
  obtain ⟨S₀, h₀, hS₀⟩ := exists_isGramFamily c.isClosedEmbedding_bottom hA γ
  have hd₀ : ((gramAngle h₀).comp (linkMap e heA)).sphereDegree = 1 := by
    rw [hS₀, hγ.sphereDegree_eq, ContinuousMap.sphereDegree_id]
  have hd₁ : ((gramAngle (h₀.isometry (reflectE K))).comp (linkMap e heA)).sphereDegree = -1 := by
    rw [gramAngle_isometry h₀, ContinuousMap.comp_assoc, ContinuousMap.sphereDegree_comp, hd₀,
      sphereDegree_reflectE, mul_one]
  let S : Fin 2 → C(X, gramCone K) := ![S₀, (coneIsometry (reflectE K)).comp S₀]
  have h : ∀ i, IsGramFamily c.bottom A (S i) := Fin.forall_fin_two.2 ⟨h₀, h₀.isometry _⟩
  have hd0 : ((gramAngle (h 0)).comp (linkMap e heA)).sphereDegree = 1 := hd₀
  have hd1 : ((gramAngle (h 1)).comp (linkMap e heA)).sphereDegree = -1 := hd₁
  refine ⟨S, h, rfl, fun r => ⟨fun i => ?_, fun M _ _ _ _ s hs => ?_⟩⟩
  · refine (isLocallySmooth_iff oB hA oA hAs hkd (h i) hflat he heA).2 ?_
    fin_cases i
    · exact Int.isUnit_iff.2 (.inl hd0)
    · exact Int.isUnit_iff.2 (.inr hd1)
  · have hconn : PathConnectedSpace ↥Aᶜ := pathConnectedSpace_compl c oB hA oA hkd heA
    obtain ⟨S', h', hs'⟩ := exists_equivalent_gramSpace hA s
    have : T2Space (GramSpace r S') := inferInstanceAs (T2Space (Subtype _))
    have hu := (isLocallySmooth_iff oB hA oA hAs hkd h' hflat he heA).1 fun p =>
      hs'.symm.exists_isLinearSlice (fun w _ => hs w) rfl
    have key : ∀ i, s.Equivalent ((h i).spaceOver (r := r)) ↔
        ((gramAngle h').comp (linkMap e heA)).sphereDegree =
          ((gramAngle (h i)).comp (linkMap e heA)).sphereDegree := fun i => by
      rw [← equivalent_iff_linkDegree (r := r) oB hA oA hAs hkd h' (h i) he heA]
      exact ⟨hs'.symm.trans, hs'.trans⟩
    simp only [key]
    obtain hu | hu := Int.isUnit_iff.1 hu
    · refine ⟨0, hu.trans hd0.symm, Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h1 => ?_⟩⟩
      change _ = _ at h1
      rw [hu, hd1] at h1
      norm_num at h1
    · refine ⟨1, hu.trans hd1.symm, Fin.forall_fin_two.2 ⟨fun h1 => ?_, fun _ => rfl⟩⟩
      change _ = _ at h1
      rw [hu, hd0] at h1
      norm_num at h1

end UnitaryKnot

end TopComb
