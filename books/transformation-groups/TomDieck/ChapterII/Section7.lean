module

public import TopComb.EquivariantHomotopy.FamilyHomology.Detection
public import TopComb.EquivariantHomotopy.FamilyHomology.QuotientJoin
public import TopComb.EquivariantHomotopy.FamilyHomology.SmashFixedPoints
public import TomDieck.ChapterI.Section6

/-!
# Chapter II, Section 7: homology with families

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, pp. 150–155. An unstable
equivariant homology theory is a `TopComb.GHomologyTheory G`, a theory on the pairs of `G`-spaces.
For open families `𝔉₁ ⊇ 𝔉₂` and a pair `(E𝔉₁, E𝔉₂)` of classifying spaces
(`TopComb.IsFamilyPair 𝔉₁ 𝔉₂ E`) the theory `h_n[𝔉₁, 𝔉₂](X, A) = h_n((E𝔉₁, E𝔉₂) × (X, A))` is
`h.relative E _`; for the chosen pair `TopComb.familyPair 𝔉₁ 𝔉₂` it is `h.familyTheory 𝔉₁ 𝔉₂`.
-/

@[expose] public section

open Set TopComb CategoryTheory

namespace TomDieck

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Adjacent families (p. 150): `𝔉₁ ⊇ 𝔉₂` are `H`-adjacent if `𝔉₁ ∖ 𝔉₂` is the conjugacy class
`(H)` of the closed subgroup `H`. -/
def IsAdjacentPair (F₁ F₂ : Set (Subgroup G)) (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ F₂ ⊆ F₁ ∧ F₁ \ F₂ = {L | ∃ g : G, L = conjPreimage g H}

/-- **The pair `(E𝔉₁, E𝔉₂)`** (p. 150): for families `𝔉₁ ⊇ 𝔉₂` there are classifying spaces
`E𝔉₂ ⊆ E𝔉₁` such that the inclusion is a closed `G`-cofibration. -/
theorem exists_familyPair [IsTopologicalGroup G] {F₁ F₂ : Set (Subgroup G)} (hF : F₂ ⊆ F₁) :
    ∃ E : GTopPair G, IsFamilyClassifying F₁ E.carrier ∧ IsFamilyClassifying F₂ E.sub ∧
      IsGCofibration G (E.sub : Set E.carrier) :=
  ⟨familyPair F₁ F₂, (isFamilyPair_familyPair hF).space, (isFamilyPair_familyPair hF).sub,
    isGCofibration_familyPair F₁ F₂⟩

/-- **Exercise on p. 150**: the pair `(E𝔉₁, E𝔉₂)` is uniquely determined up to a unique
`G`-homotopy equivalence. For two pairs `E`, `E'` of classifying spaces with closed
`G`-cofibrations `E𝔉₂ ⊆ E𝔉₁` there is a `G`-map of pairs `E → E'`, unique up to homotopy of maps of
pairs, and it has a homotopy inverse as a map of pairs. -/
theorem familyPair_unique {F₁ F₂ : Set (Subgroup G)} {E E' : GTopPair G}
    (h₁ : IsFamilyClassifying F₁ E.carrier) (h₂ : IsFamilyClassifying F₂ E.sub)
    (hE : IsGCofibration G (E.sub : Set E.carrier)) (h₁' : IsFamilyClassifying F₁ E'.carrier)
    (h₂' : IsFamilyClassifying F₂ E'.sub) (hE' : IsGCofibration G (E'.sub : Set E'.carrier)) :
    ∃ (f : E ⟶ E') (f' : E' ⟶ E), GTopPair.GHomotopic (f ≫ f') (𝟙 E) ∧
      GTopPair.GHomotopic (f' ≫ f) (𝟙 E') ∧ ∀ g : E ⟶ E', GTopPair.GHomotopic g f :=
  (IsFamilyPair.of_isGCofibration h₁ h₂ hE).exists_equivalence (.of_isGCofibration h₁' h₂' hE')

/-- **Proposition II.(7.1)** (p. 150). Let `h`, `k` be additive (unstable) equivariant homology
theories for the compact Lie group `G` and `t : h → k` a natural transformation. If
`t[𝔉₁, 𝔉₂] : h[𝔉₁, 𝔉₂] → k[𝔉₁, 𝔉₂]` is a natural isomorphism for each pair of open adjacent
families, then `t` is a natural isomorphism. -/
theorem proposition_II_7_1 [CompactSpace G] [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {h k : GHomologyTheory.{v} G}
    (hh : h.IsAdditive) (hk : k.IsAdditive) (t : GHomologyTheory.Hom h k)
    (ht : ∀ (F₁ F₂ : Set (Subgroup G)) (H : Subgroup G), IsIsotropyFamily F₁ →
      IsIsotropyFamily F₂ → IsOpenFamily F₁ → IsOpenFamily F₂ → IsAdjacentPair F₁ F₂ H →
        ∀ P, (t.familyTheory F₁ F₂).IsIsoOn P) (P : GTopPair G) : t.IsIsoOn P := by
  refine t.isIsoOn_of_isFamilyPair hG hh hk (fun K hK => ⟨familyPair _ _,
    isFamilyPair_familyPair (properSubconjugateFamily_subset K), fun Y _ _ _ =>
      ht (subconjugateFamily K) (properSubconjugateFamily K) K ?_ ?_ ?_ ?_ ?_ (.ofSpace Y)⟩) P
  · refine ⟨fun L hL => hL.1, fun L hL M g hM => ?_⟩
    refine mem_subconjugateFamily_of_subconj ?_ hL (g := g⁻¹) fun m hm => ?_
    · convert isClosed_conjPreimage g hL.1 using 2
      exact Subgroup.ext hM
    · simpa using (hM m).1 hm
  · refine ⟨fun L hL => hL.1, fun L hL M g hM => ?_⟩
    refine mem_properSubconjugateFamily_of_subconj ?_ hL (g := g⁻¹) fun m hm => ?_
    · convert isClosed_conjPreimage g hL.1 using 2
      exact Subgroup.ext hM
    · simpa using (hM m).1 hm
  · exact fun L hL M hML hM => mem_subconjugateFamily_of_subconj hM hL (g := 1) fun m hm => by
      simpa using hML hm
  · exact fun L hL M hML hM => mem_properSubconjugateFamily_of_subconj hM hL (g := 1)
      fun m hm => by simpa using hML hm
  · exact ⟨hK, properSubconjugateFamily_subset K, subconjugateFamily_diff hG hK⟩

/-! ### Maps into `E𝔉₁/E𝔉₂ ∧ Y` (pp. 151–153) -/

/-- If `𝔉₁ ⊇ 𝔉₂` are open and `H`-adjacent, no group in `𝔉₂` contains a conjugate of `H`. -/
theorem IsAdjacentPair.not_conj_le [IsTopologicalGroup G] {F₁ F₂ : Set (Subgroup G)}
    {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H) (hF : IsOpenFamily F₂) :
    ∀ L ∈ F₂, ∀ g : G, ¬ conjPreimage g H ≤ L := fun L hL g hle => by
  have h1 : conjPreimage g H ∈ F₁ \ F₂ := h.2.2 ▸ ⟨g, rfl⟩
  exact h1.2 (hF L hL _ hle (isClosed_conjPreimage g h.1))

/-- For open `H`-adjacent families the space `E𝔉₂` has no point fixed by `H`. -/
theorem IsAdjacentPair.sub_notMem_fixedPoints [IsTopologicalGroup G] {F₁ F₂ : Set (Subgroup G)}
    {H : Subgroup G} (h : IsAdjacentPair F₁ F₂ H) (hF : IsOpenFamily F₂) {E : GTopPair G}
    (hE : IsFamilyPair F₁ F₂ E) : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier :=
  fun x hx hxH => by
    obtain ⟨L, hL, g, hg⟩ := hE.sub.isFamilyNumerable.exists_stabilizer_le (⟨x, hx⟩ : E.sub)
    refine h.not_conj_le hF L hL g fun m hm => ?_
    have h1 := hg (g * m * g⁻¹) (Subtype.ext (hxH ⟨_, mem_conjPreimage.1 hm⟩))
    simpa [mul_assoc] using h1

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}

/-- **Lemma II.(7.5)** (p. 152). There is a `G`-map `E𝔉₂ * (E𝔉₁/E𝔉₂ ∧ Y) → E𝔉₁/E𝔉₂ ∧ Y` which is
the identity on `E𝔉₁/E𝔉₂ ∧ Y`. The join carries Milnor's topology. -/
theorem lemma_II_7_5 [IsTopologicalGroup G] [CompactSpace G] {F₁ F₂ : Set (Subgroup G)}
    {E : GTopPair G} (hE : IsFamilyPair F₁ F₂ E) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    ∃ F : EquivariantMap G (MilnorJoinPair E.sub (PairSmash E hy₀)) (PairSmash E hy₀),
      F.comp (joinInr G E.sub (PairSmash E hy₀)) = EquivariantMap.id G _ := by
  obtain ⟨Φ, -⟩ := hE.exists_smash_parametricContraction hy₀ hE.sub.isFamilyNumerable
  have : Nonempty (PairSmash E hy₀) := ⟨Smash.base⟩
  exact Φ.exists_joinRetraction

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {x₀ : X} {E : GTopPair G}
  [T2Space E.carrier] [T2Space Y] {H : Subgroup G}

/-- **Display II.(7.3)** (p. 151): the map
`b : [X, E𝔉₁/E𝔉₂ ∧ Y]⁰_G → [X^H, (E𝔉₁^H)⁺ ∧ Y^H]⁰_W`, `W = NH/H`, given by restriction to the
`H`-fixed points and the identification `(E𝔉₁/E𝔉₂ ∧ Y)^H ≅ (E𝔉₁^H)⁺ ∧ Y^H`. The book writes
`EW` for the `W`-space `E𝔉₁^H`, by (7.2); here the target is stated with `E𝔉₁^H`. -/
noncomputable def display_II_7_3 (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hE : IsClosed (E.sub : Set E.carrier))
    (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier) :
    PointedEquivariantHomotopyClasses G X (PairSmash E hy₀) x₀ Smash.base →
      PointedEquivariantHomotopyClasses (NormalizerQuotient H) (MulAction.fixedPoints H X)
        (FixedSmash H E hy₀) ⟨x₀, fun h => hx₀ h⟩ Smash.base :=
  smashFixedPointsClass hy₀ hx₀ hE hsub

/-- **Proposition II.(7.4)** (p. 152). Let `𝔉₁ ⊇ 𝔉₂` be open `H`-adjacent families for the compact
Lie group `G`. Let `X` be a pointed Hausdorff `G`-space such that the isotropy groups of `X` apart
from the base point belong to `𝔉₁`, the open subsets of `X` and `I × X` are paracompact, and
`X' ⊆ X` and `I × X' ∪ ∂I × X ⊆ I × X` are `G`-neighbourhood retracts, where `X'` consists of the
points whose isotropy group contains a conjugate of `H`. Then the map `b` of (7.3) is bijective. -/
theorem proposition_II_7_4 [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {F₁ F₂ : Set (Subgroup G)}
    (hF₂ : IsOpenFamily F₂) (hF : IsAdjacentPair F₁ F₂ H) (hE : IsFamilyPair F₁ F₂ E)
    (hEc : IsClosed (E.sub : Set E.carrier)) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (hX : ∀ x : X, x ≠ x₀ → MulAction.stabilizer G x ∈ F₁)
    (hXp : HereditarilyParacompact X) (hXIp : HereditarilyParacompact (unitInterval × X))
    (hr : IsGNeighborhoodRetract (fixedSaturation H X))
    (hrI : @IsGNeighborhoodRetract G _ (unitInterval × X) _
      (@Prod.mulAction _ _ _ _ (trivialIntervalAction G) _) (cylinderSaturation H X)) :
    Function.Bijective
      (display_II_7_3 (X := X) hx₀ hy₀ hEc (hF.sub_notMem_fixedPoints hF₂ hE)) := by
  obtain ⟨Φ, -⟩ := hE.exists_smash_parametricContraction hy₀
    (isFamilyNumerable_familyClassifyingSpace F₂)
  refine (Equiv.bijective _).comp (fixedPointsClass_bijective hG hF.1 (fun L h1 h2 => ?_)
    (hF.not_conj_le hF₂) hx₀ Smash.smul_base hX hXp hXIp hr hrI Φ)
  have : L ∈ F₁ \ F₂ := ⟨h1, h2⟩
  rwa [hF.2.2] at this

/-- **Exercise II.(7.8), 4** (p. 155; stated on p. 153). For nonempty `G`-spaces `A` and `B` the set
theoretical identity `A *₁ B → A * B` from the join with the quotient topology of `A × I × B` to the
join with Milnor's topology is a `G`-homotopy equivalence, and it has a homotopy inverse which is
the identity on the subspaces `A` (`t = 0`) and `B` (`t = 1`). -/
theorem exercise_II_7_8_4 (G : Type*) [Group G] (A B : Type*) [TopologicalSpace A]
    [TopologicalSpace B] [Nonempty A] [Nonempty B] [MulAction G A] [MulAction G B] :
    ∃ e : EquivariantHomotopyEquiv G (MilnorQuotientJoin A B) (MilnorJoinPair A B),
      (∀ z, e.toFun z = ofQuotientJoin z) ∧
        ∀ z : MilnorJoinPair A B, z.weight true = 0 ∨ z.weight true = 1 →
          e.invFun z = toQuotientJoin z :=
  ⟨quotientJoinEquiv A B G, fun _ => rfl, fun z hz =>
    congrArg toQuotientJoin (rampJoin_eq_self 1 z hz)⟩

end TomDieck
