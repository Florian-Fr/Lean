module

public import KushkuleyBalanov.Chapter1.Actions
public import TopComb.TransformationGroups.FamilyExtension
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort
import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Chapter 1, §1.3. Extending equivariant maps over an orbit type

A finite list of isotropy groups is ordered with larger types first. We use the
corresponding filtration by saturated fixed point sets. A Weyl group map on the
fixed point set can equivalently be given by a map commuting with the normalizer,
since the subgroup acts trivially on the fixed point sets.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

namespace KushkuleyBalanov

variable {G X Y ι : Type*} [Group G] [MulAction G X] [MulAction G Y] [LinearOrder ι]

/-- An admissible ordering of the orbit types of `X` ((1.1), p. 23). The order on
`OrbitType` is subconjugacy, so a larger stabilizer goes earlier in the list. -/
structure IsAdmissibleOrder (X : Type*) [MulAction G X] (H : ι → Subgroup G) : Prop where
  occurs : ∀ i, ∃ x : X, orbitTypeOf G x = OrbitType.mk (H i)
  exhaustive : ∀ x : X, ∃ i, orbitTypeOf G x = OrbitType.mk (H i)
  ordered : ∀ i j, OrbitType.mk (H i) ≤ OrbitType.mk (H j) → j ≤ i

/-- Orbit types lying above one of the representatives listed before `i`. -/
def previousFamily (H : ι → Subgroup G) (i : ι) : Set (Subgroup G) :=
  {K | ∃ j < i, OrbitType.mk (H j) ≤ OrbitType.mk K}

/-- The preceding term of the orbit filtration ((1.2), p. 23). -/
def previousStage (X : Type*) [MulAction G X] (H : ι → Subgroup G) (i : ι) : Set X :=
  setOfStabilizerMem X (previousFamily H i)

variable [TopologicalSpace G]

/-- The term obtained by adjoining type `(H i)` to the preceding family ((1.2), p. 23). -/
def orbitStage (X : Type*) [MulAction G X] (H : ι → Subgroup G) (i : ι) : Set X :=
  setOfStabilizerMem X (familyAdjoin (previousFamily H i) (H i))

omit [TopologicalSpace G] in
private theorem mk_mono {L K : Subgroup G} (h : L ≤ K) :
    OrbitType.mk L ≤ OrbitType.mk K :=
  OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using h⟩

omit [TopologicalSpace G] in
theorem previousStage_eq (X : Type*) [MulAction G X] (H : ι → Subgroup G) (i : ι) :
    previousStage X H i = ⋃ j : {j // j < i}, (univ : Set G) • fixedSet X (H j) := by
  ext x
  constructor
  · rintro ⟨j, hj, hle⟩
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp hle
    rw [Subgroup.pointwise_smul_def] at hg
    refine mem_iUnion.mpr ⟨⟨j, hj⟩, g, mem_univ _, g⁻¹ • x, ?_, smul_inv_smul _ _⟩
    intro k hk
    rw [mem_stabilizer_smul_iff, inv_inv]
    exact hg ⟨k, hk, rfl⟩
  · intro hx
    obtain ⟨j, g, -, y, hy, rfl⟩ := mem_iUnion.mp hx
    refine ⟨j, j.property, ?_⟩
    change OrbitType.mk (H j) ≤ orbitTypeOf G (g • y)
    rw [orbitTypeOf_smul]
    exact mk_mono hy

variable [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- For a compact group with finitely many orbit types, the order in (1.1)
can always be chosen. Extend subconjugacy to a linear order and enumerate
the resulting finite set from largest to smallest. -/
theorem exists_admissibleOrder (h : (range (orbitTypeOf G : X → _)).Finite) :
    ∃ (n : ℕ) (H : Fin n → Subgroup G), IsAdmissibleOrder X H := by
  classical
  let T := ↥(range (orbitTypeOf G : X → _))
  let : PartialOrder T :=
    { (inferInstance : Preorder T) with
      le_antisymm := by
        rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy hyx
        exact Subtype.ext (orbitType_mk_eq_of_le_of_le (isClosed_stabilizer' x) hxy hyx) }
  let L := (LinearExtension T)ᵒᵈ
  let : Fintype L := h.fintype
  let n := Fintype.card L
  let e : Fin n ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  let t : Fin n → T := fun i => e i
  choose x hx using fun i => (t i).property
  refine ⟨n, fun i => stabilizer G (x i), fun i => ⟨x i, rfl⟩, ?_, ?_⟩
  · intro y
    obtain ⟨i, hi⟩ := e.surjective (show T from ⟨orbitTypeOf G y, y, rfl⟩)
    have hy : (t i).val = orbitTypeOf G y := congrArg (fun a : T => a.val) hi
    exact ⟨i, ((hx i).trans hy).symm⟩
  · intro i j hij
    apply e.le_iff_le.mp
    apply toLinearExtension.monotone
    change (t i).val ≤ (t j).val
    rw [← hx, ← hx]
    exact hij

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem orbitStage_eq (H : ι → Subgroup G) (i : ι) :
    orbitStage X H i = previousStage X H i ∪ (univ : Set G) • fixedSet X (H i) := by
  ext x
  constructor
  · intro hx
    rcases setOfStabilizerMem_familyAdjoin hx with hx | ⟨g, y, -, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr ⟨g, mem_univ _, y, hy, rfl⟩
  · rintro (hx | ⟨g, -, y, hy, rfl⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨isClosed_stabilizer' _, g, fun k hk => ?_⟩
      rw [mem_stabilizer_smul_iff]
      simpa [mul_assoc] using (show k ∈ stabilizer G y from hy hk)

variable {H : ι → Subgroup G}

private theorem IsAdmissibleOrder.maximal (h : IsAdmissibleOrder X H) (i : ι)
    (x : X) (hx : stabilizer G x ∉ previousFamily H i) (hle : H i ≤ stabilizer G x) :
    stabilizer G x = H i := by
  obtain ⟨j, hj⟩ := h.exhaustive x
  have hji := h.ordered i j (hj ▸ (show OrbitType.mk (H i) ≤ orbitTypeOf G x from mk_mono hle))
  obtain rfl := hji.eq_of_not_lt fun hlt => hx ⟨j, hlt, hj.ge⟩
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hj
  have hcl : IsClosed (H j : Set G) := by
    rw [← hg, Subgroup.coe_map]
    let e : G ≃ₜ G := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    exact e.isClosedMap _ (isClosed_stabilizer' x)
  exact eq_of_le_of_map_conj_eq hcl hle hg

variable [TopologicalSpace Y] [ContinuousSMul G Y]

/-- **Lemma 1.15** (p. 24). In an admissible ordering of finitely many orbit types, a
Weyl-equivariant map on `X^(H i)` agreeing with the given equivariant map on the
preceding stage has a unique equivariant extension to stage `i`. The maps are
represented by functions on the ambient space, with continuity, equivariance and
uniqueness on their stated domains. -/
theorem lemma_1_15_normalizer [Finite ι] [T2Space Y] (h : IsAdmissibleOrder X H) (i : ι)
    {f u : X → Y}
    (hf : ContinuousOn f (previousStage X H i))
    (hfg : ∀ g : G, ∀ x ∈ previousStage X H i, f (g • x) = g • f x)
    (hu : ContinuousOn u (fixedSet X (H i)))
    (hun : ∀ n ∈ Subgroup.normalizer (H i : Set G), ∀ x ∈ fixedSet X (H i), u (n • x) = n • u x)
    (heq : EqOn u f (fixedSet X (H i) ∩ previousStage X H i)) :
    ∃ E : X → Y, ContinuousOn E (orbitStage X H i) ∧
      (∀ g : G, ∀ x ∈ orbitStage X H i, E (g • x) = g • E x) ∧
      EqOn E f (previousStage X H i) ∧ EqOn E u (fixedSet X (H i)) ∧
      MapsTo E (orbitStage X H i) (orbitStage Y H i) ∧
      ∀ E' : X → Y, (∀ g : G, ∀ x ∈ orbitStage X H i, E' (g • x) = g • E' x) →
        EqOn E' f (previousStage X H i) → EqOn E' u (fixedSet X (H i)) →
          EqOn E' E (orbitStage X H i) := by
  let F := previousFamily H i
  have hconj : ∀ K ∈ F, ∀ (K' : Subgroup G) (g : G),
      (∀ k, k ∈ K' ↔ g * k * g⁻¹ ∈ K) → K' ∈ F := by
    rintro K ⟨j, hj, hle⟩ K' g hg
    have he : OrbitType.mk K = OrbitType.mk K' := by
      apply Eq.symm
      refine orbitType_mk_eq_mk_iff.mpr ⟨g, ?_⟩
      ext k
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hg a).mp ha
      · intro hk
        refine ⟨g⁻¹ * k * g, (hg _).mpr ?_, ?_⟩
        · simpa [mul_assoc] using hk
        · change g * (g⁻¹ * k * g) * g⁻¹ = k
          simp [mul_assoc]
    exact ⟨j, hj, he ▸ hle⟩
  have hup : ∀ K ∈ F, ∀ L : Subgroup G, K ≤ L → IsClosed (L : Set G) → L ∈ F := by
    rintro K ⟨j, hj, hle⟩ L hKL -
    exact ⟨j, hj, hle.trans (mk_mono hKL)⟩
  have hclosed (K : Subgroup G) : IsClosed ((univ : Set G) • fixedSet X K) := by
    apply isClosed_univ_smul_of_compactSpace
    exact isClosed_fixedSubMulAction (H := K)
  have hA : IsClosed (previousStage X H i) := by
    rw [previousStage_eq]
    exact isClosed_iUnion_of_finite fun j => hclosed _
  have hB : IsClosed (orbitStage X H i) := by
    rw [orbitStage_eq]
    exact hA.union (hclosed _)
  have hfix : fixedPart X F (H i) = fixedSet X (H i) := by
    refine Subset.antisymm inter_subset_right fun x hx => ⟨?_, hx⟩
    exact Or.inr ⟨isClosed_stabilizer' _, 1, fun k hk => by
      simpa using (show k ∈ stabilizer G x from hx hk)⟩
  obtain ⟨E, hc, hG, hE, huE, hmap⟩ :=
    exists_extension_of_fixedPoints hconj (h.maximal i) hup hA hB hf hfg
      (h := u) (by rw [hfix]; exact hu) (by rw [hfix]; exact hun)
      (by rw [hfix]; exact fun _ hx ha => heq ⟨hx, ha⟩)
  rw [hfix] at huE
  refine ⟨E, hc, hG, hE, huE, hmap, fun E' hG' hE' huE' => ?_⟩
  exact eqOn_of_eqOn_fixedPoints hG' hG (hE'.trans hE.symm)
    (by rw [hfix]; exact huE'.trans huE.symm)

/-- **Lemma 1.15** (tom Dieck, p. 24). A map on the preceding stage and a
`W(H i)`-equivariant map between fixed point sets which agree on the intersection
have a unique common equivariant extension. Its image lies in the corresponding
stage of the target. -/
theorem lemma_1_15 [Finite ι] [T2Space Y] (h : IsAdmissibleOrder X H) (i : ι)
    (f : C(↥(previousStage X H i), Y))
    (hf : ∀ (g : G) (x y : previousStage X H i), (y : X) = g • (x : X) → f y = g • f x)
    (u : C(fixedSubMulAction (H i) X, fixedSubMulAction (H i) Y))
    (hu : ∀ (k : WeylGroup (H i)) x, u (k • x) = k • u x)
    (heq : ∀ (x : fixedSubMulAction (H i) X) (y : previousStage X H i),
      (x : X) = y → (u x : Y) = f y) :
    ∃! E : C(↥(orbitStage X H i), Y),
      (∀ (g : G) (x y : orbitStage X H i), (y : X) = g • (x : X) → E y = g • E x) ∧
      (∀ (x : previousStage X H i) (y : orbitStage X H i), (y : X) = x → E y = f x) ∧
      (∀ (x : fixedSubMulAction (H i) X) (y : orbitStage X H i),
        (y : X) = x → E y = (u x : Y)) ∧
      ∀ x, E x ∈ orbitStage Y H i := by
  classical
  obtain ⟨x, hx⟩ := h.occurs i
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hx
  have hs : stabilizer G (g • x) = H i := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact hg
  have hy : g • x ∈ fixedSet X (H i) := hs.ge
  let y₀ : Y := u ⟨g • x, fun _ hk => hy hk⟩
  let A := previousStage X H i
  let B := fixedSet X (H i)
  let D := orbitStage X H i
  let extend (S : Set X) (a : S → Y) (z : X) := if h : z ∈ S then a ⟨z, h⟩ else y₀
  have apply_extend (S : Set X) (a : S → Y) (z : S) : extend S a z = a z := by
    simp [extend, z.property]
  let F := extend A f
  let U := extend B (fun z => (u ⟨z, fun _ hk => z.property hk⟩ : Y))
  have hF (z : A) : F z = f z := apply_extend _ _ _
  have hU (z : fixedSubMulAction (H i) X) : U z = (u z : Y) :=
    apply_extend B (fun t => (u ⟨t, fun _ hk => t.property hk⟩ : Y))
      ⟨z, fun _ hk => z.property _ hk⟩
  have hcF : ContinuousOn F A :=
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun z => (hF z).symm)
  have hcU : ContinuousOn U B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun z : B => (⟨z, fun _ hk => z.property hk⟩ : fixedSubMulAction (H i) X)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (u.continuous.comp hc)).congr fun z =>
      (hU ⟨z, fun _ hk => z.property hk⟩).symm
  have hA (k : G) (z : X) (hz : z ∈ A) : k • z ∈ A := by
    obtain ⟨j, hj, he⟩ := hz
    refine ⟨j, hj, ?_⟩
    change OrbitType.mk (H j) ≤ orbitTypeOf G (k • z)
    rw [orbitTypeOf_smul]
    exact he
  have hFg (k : G) (z : X) (hz : z ∈ A) : F (k • z) = k • F z :=
    (hF ⟨k • z, hA k z hz⟩).trans ((hf k ⟨z, hz⟩ _ rfl).trans
      (congrArg (k • ·) (hF ⟨z, hz⟩).symm))
  have hUg (k : G) (hk : k ∈ Subgroup.normalizer (H i : Set G)) (z : X) (hz : z ∈ B) :
      U (k • z) = k • U z := by
    let a : fixedSubMulAction (H i) X := ⟨z, fun _ hl => hz hl⟩
    let n : Subgroup.normalizer (H i : Set G) := ⟨k, hk⟩
    exact (hU (n • a)).trans ((congrArg Subtype.val (hu n a)).trans
      (congrArg (k • ·) (hU a).symm))
  have hUF : EqOn U F (B ∩ A) := fun z hz =>
    (hU ⟨z, fun _ hk => hz.1 hk⟩).trans
      ((heq _ ⟨z, hz.2⟩ rfl).trans (hF ⟨z, hz.2⟩).symm)
  obtain ⟨E, hcE, hEg, hEF, hEU, hm, hUnique⟩ :=
    lemma_1_15_normalizer h i hcF hFg hcU hUg hUF
  refine ⟨⟨D.domRestrict E, continuousOn_iff_continuous_domRestrict.mp hcE⟩,
    ⟨?_, ?_, ?_, fun z => hm z.property⟩, ?_⟩
  · intro k z w hw
    change E w = k • E z
    rw [hw, hEg _ _ z.property]
  · intro z w hw
    change E w = f z
    rw [hw, hEF z.property, hF]
  · intro z w hw
    change E w = (u z : Y)
    rw [hw, hEU (show (z : X) ∈ B from fun _ hk => z.property _ hk), hU]
  · rintro E' ⟨hg', hf', hu', -⟩
    have hD (k : G) (z : X) (hz : z ∈ D) : k • z ∈ D := by
      change k • z ∈ orbitStage X H i
      change z ∈ orbitStage X H i at hz
      rw [orbitStage_eq] at hz ⊢
      rcases hz with ha | ⟨l, -, w, hw, rfl⟩
      · exact Or.inl (hA k z ha)
      · exact Or.inr ⟨k * l, mem_univ _, w, hw, mul_smul _ _ _⟩
    have hE : EqOn (extend D E') E D := by
      apply hUnique
      · intro k z hz
        exact (apply_extend D E' ⟨k • z, hD k z hz⟩).trans
          ((hg' k ⟨z, hz⟩ _ rfl).trans (congrArg (k • ·) (apply_extend D E' ⟨z, hz⟩).symm))
      · intro z hz
        exact (apply_extend D E' ⟨z, Or.inl hz⟩).trans
          ((hf' ⟨z, hz⟩ _ rfl).trans (hF ⟨z, hz⟩).symm)
      · intro z hz
        have hzD : z ∈ D := Or.inr ⟨isClosed_stabilizer' _, 1, fun k hk => by
          simpa using (show k ∈ stabilizer G z from hz hk)⟩
        let a : fixedSubMulAction (H i) X := ⟨z, fun _ hk => hz hk⟩
        exact (apply_extend D E' ⟨z, hzD⟩).trans ((hu' a _ rfl).trans (hU a).symm)
    exact ContinuousMap.ext fun z => (apply_extend D E' z).symm.trans (hE z.property)

omit [T2Space X] in
/-- **Lemma 1.16** (p. 25). A continuous map on a closed set which commutes with the
action wherever defined extends uniquely and equivariantly to its saturation. -/
theorem lemma_1_16 {A : Set X} (hA : IsClosed A) (f : C(A, Y))
    (hf : ∀ (g : G) (x : A) (hx : g • (x : X) ∈ A), f ⟨g • (x : X), hx⟩ = g • f x) :
    ∃! F : C(↥((univ : Set G) • A), Y),
      (∀ (g : G) (x y : ↥((univ : Set G) • A)), (y : X) = g • (x : X) → F y = g • F x) ∧
        ∀ (x : A) (y : ↥((univ : Set G) • A)), (y : X) = x → F y = f x :=
  existsUnique_equivariant_extension_of_isClosed hA f hf

end KushkuleyBalanov
