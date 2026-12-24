module

public import TopComb.EquivariantHomotopy.HomotopyRepPicard.JoinDegrees

/-!
# Degree functions of self-maps lie in the Burnside ring

Let `X` be a homotopy representation of a finite group `G` and `f : X → X` a `G`-map. The function
`H ↦ d(f^H)` is the function of marks of an element of the Burnside ring `A(G)` (T. tom Dieck,
*Transformation Groups*, II(10.28), Exercise 6, p. 177).

The proof first treats homotopy representations with many isotropy groups and with large differences
of dimensions, for which every element of `A(G)` is realized by a self-map. By the equivariant Hopf
theorem, two maps with the same degrees at the subgroups larger than `H` have degrees at `H` which
are congruent modulo `|WH|`, and `|WH|` is the mark of `G/H` at `H`. In the general case, `X` is
replaced by its join with the unit sphere of a large representation.

* `TopComb.HomotopyRep.closedFamily_induction`: induction over closed families of subgroups;
* `TopComb.HomotopyRep.IsStable`: the homotopy representations of the first step;
* `TopComb.HomotopyRep.exists_mark_eq_selfDegree`: the theorem.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

/-- **Induction over closed families.** A property of families of subgroups holds for all subgroups
if it holds for the empty family and passes from a closed family `𝔉`, which contains all groups
larger than `K` but not `K`, to the union of `𝔉` with the conjugacy class of `K`. -/
theorem closedFamily_induction {G : Type} [Group G] [Finite G] {P : Set (Subgroup G) → Prop}
    (h₀ : P ∅) (h : ∀ (𝔉 : Set (Subgroup G)) (K : Subgroup G), IsClosedFamily 𝔉 → K ∉ 𝔉 →
      (∀ L, K < L → L ∈ 𝔉) → P 𝔉 → P (𝔉 ∪ {L : Subgroup G | ∃ g : G, mapConjSubgroup g K = L})) :
    P univ := by
  suffices key : ∀ (m : ℕ) (𝔉 : Set (Subgroup G)), IsClosedFamily 𝔉 → 𝔉.ncard = m → P 𝔉 from
    key _ univ ⟨fun _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ rfl
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro 𝔉 h𝔉 hm
  rcases 𝔉.eq_empty_or_nonempty with rfl | hne
  · exact h₀
  obtain ⟨K, hK, hmin⟩ := exists_min_image 𝔉 (fun L => Nat.card L) (toFinite _) hne
  have hcard (g : G) : Nat.card (mapConjSubgroup g K) = Nat.card K :=
    Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv
  have hlt' {L : Subgroup G} (hL : K < L) : Nat.card K < Nat.card L :=
    lt_of_le_of_ne (Subgroup.card_le_of_le hL.le) fun h =>
      hL.ne (Subgroup.eq_of_le_of_card_ge hL.le h.ge)
  let 𝔉' : Set (Subgroup G) := {L ∈ 𝔉 | ∀ g : G, mapConjSubgroup g K ≠ L}
  have h𝔉' : IsClosedFamily 𝔉' := by
    refine ⟨fun L hL g => ⟨h𝔉.conj L hL.1 g, fun k hk => hL.2 (g⁻¹ * k) ?_⟩,
      fun L hL M hLM => ⟨h𝔉.mono L hL.1 M hLM, fun g hg => ?_⟩⟩
    · rw [mapConjSubgroup_mul, hk]
      exact mapConjSubgroup_inv_mapConjSubgroup g L
    · have h1 : L = M := Subgroup.eq_of_le_of_card_ge hLM (by
        rw [← hg, hcard]
        exact hmin L hL.1)
      exact hL.2 g (hg.trans h1.symm)
  have hK' : K ∉ 𝔉' := fun h => h.2 1 (mapConjSubgroup_one K)
  have hss : 𝔉' ⊂ 𝔉 := ⟨fun L hL => hL.1, fun h => hK' (h hK)⟩
  have h1 := h 𝔉' K h𝔉' hK' (fun L hL => ⟨h𝔉.mono K hK L hL.le, fun g hg =>
    (hlt' hL).ne ((hcard g).symm.trans (by rw [hg]))⟩)
    (ih _ (hm ▸ ncard_lt_ncard hss (toFinite _)) 𝔉' h𝔉' rfl)
  convert h1 using 1
  ext L
  constructor
  · intro hL
    by_cases hg : ∃ g : G, mapConjSubgroup g K = L
    · exact .inr hg
    · exact .inl ⟨hL, not_exists.mp hg⟩
  · rintro (hL | ⟨g, rfl⟩)
    · exact hL.1
    · exact h𝔉.conj K hK g

variable {G : Type} [Group G]

/-- The marks at conjugate subgroups agree. -/
theorem mark_mapConjSubgroup [Finite G] (g : G) (H : Subgroup G) (a : BurnsideRing G) :
    BurnsideRing.mark (mapConjSubgroup g H) a = BurnsideRing.mark H a :=
  DFunLike.congr_fun (BurnsideRing.mark_eq_of_isConjugate
    (Subgroup.isConjugate_symm (Subgroup.isConjugate_iff.mpr ⟨g, rfl⟩))) a

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d : Subgroup G → ℕ}

/-- The degrees of a self-map at conjugate subgroups agree. -/
theorem selfDegree_mapConjSubgroup [ContinuousConstSMul G X] (f : GMap G X X) (g : G)
    {H : Subgroup G} (hd : d (mapConjSubgroup g H) = d H) :
    selfDegree d f (mapConjSubgroup g H) = selfDegree d f H := by
  rw [selfDegree, selfDegree, hd]
  exact (degree_conj _ (conjTranslate X g rfl).toHomotopyEquiv _ _ (by
    rw [show (conjTranslate X g rfl).toHomotopyEquiv.toFun.comp (fixedPointsMap f.1 f.2 H) =
      (fixedPointsMap f.1 f.2 (mapConjSubgroup g H)).comp
        (conjTranslate X g rfl).toHomotopyEquiv.toFun from
        ContinuousMap.ext fun x => Subtype.ext (f.2 g x).symm])).symm

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

variable (X d) in
/-- Homotopy representations for which all subgroups are isotropy groups, the dimensions are large
and drop by at least two, and all elements of the Burnside ring are degree functions of
self-maps. -/
structure IsStable : Prop extends Geometric X d where
  isotropy : ∀ H : Subgroup G, H ∈ isotropyTypes G X
  three_le : ∀ H, 3 ≤ d H
  drop : ∀ H L, H < L → d L + 2 ≤ d H
  realize : ∀ a : BurnsideRing G, ∃ f : GMap G X X, ∀ H, selfDegree d f H = BurnsideRing.mark H a

/-- **Congruence between degrees**: if two maps have the same degrees at the subgroups of a closed
family which contains all groups larger than `H`, their degrees at `H` are congruent modulo `|WH|`,
for large differences of dimensions. -/
theorem degreeFunction_modEq (hX : IsStable X d) (hY : Geometric Y d) (oX : RepOrientation X d)
    (oY : RepOrientation Y d) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) {H : Subgroup G}
    (hH : ∀ L, H < L → L ∈ 𝔉) {f₀ f₁ : GMap G X Y}
    (hf : ∀ L ∈ 𝔉, degreeFunction oX oY f₀ L = degreeFunction oX oY f₁ L) :
    degreeFunction oX oY f₀ H ≡ degreeFunction oX oY f₁ H
      [ZMOD Nat.card (NormalizerQuotient H)] := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_hopfOrientation hX.toGeometric hY oX oY
  have hpos (L : Subgroup G) : 0 < d L - 1 := by have := hX.three_le L; omega
  have hs := mem_hopfSupport hY (hX.isotropy H) (hpos H)
  have A := hopfAssumptions hX.toGeometric hY K
  have hdim (L : Subgroup G) (_ : L ∈ hopfSupport X Y fun H => d H - 1) :
      0 < d L - 1 ∧ fixedAbove L X ⊆ K.skeletonLT (d L - 1 - 1) := by
    refine ⟨hpos L, ?_⟩
    rintro x ⟨hx, hne⟩
    have h2 := hX.drop L (stabilizer G x)
      (lt_of_le_of_ne (fun g hg => hx ⟨g, hg⟩) (Ne.symm hne))
    exact K.skeletonLT_mono (by omega) (hX.fixedPoints_subset K (stabilizer G x) fun g => g.2)
  obtain ⟨h, hh⟩ := A.exists_isGHomotopyOn O hdim
    (fun L _ => by have := hX.three_le L; omega) f₀ f₁ h𝔉 fun L hL hL𝔉 => by
      rw [hO, hO]
      exact hf L hL𝔉
  have h2 := A.degree_modEq_of_isGHomotopyOn O hs (by have := hX.three_le H; omega) h𝔉 hH hh
  rwa [hO, hO] at h2

/-- The first step: degree functions of self-maps of stable homotopy representations lie in the
Burnside ring. -/
theorem IsStable.exists_mark_eq (hX : IsStable X d) (f : GMap G X X) :
    ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a = selfDegree d f H := by
  have := hX.continuous
  obtain ⟨o⟩ := exists_repOrientation' hX.toGeometric
  have hs (H : Subgroup G) : HasIndex (fixedPoints H X) (d H) := hX.spheres H (isClosed_discrete _)
  suffices h : ∃ a : BurnsideRing G, ∀ H ∈ (univ : Set (Subgroup G)),
      BurnsideRing.mark H a = selfDegree d f H from h.imp fun a ha H => ha H trivial
  refine closedFamily_induction (P := fun 𝔉 => ∃ a : BurnsideRing G, ∀ H ∈ 𝔉,
    BurnsideRing.mark H a = selfDegree d f H) ⟨0, fun _ h => h.elim⟩ ?_
  rintro 𝔉 K h𝔉 hK hK' ⟨a, ha⟩
  obtain ⟨f', hf'⟩ := hX.realize a
  have h1 := degreeFunction_modEq hX hX.toGeometric o o h𝔉 hK' (f₀ := f') (f₁ := f) fun L hL => by
    rw [degreeFunction_self hs, degreeFunction_self hs, hf', ha L hL]
  rw [degreeFunction_self hs, degreeFunction_self hs, hf'] at h1
  obtain ⟨k, hk⟩ := h1.dvd
  have hnew (L : Subgroup G) (hL : L ∈ 𝔉) : BurnsideRing.markBasis L (OrbitType.mk K) = 0 := by
    by_contra hne
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp ((BurnsideRing.markBasis_ne_zero_iff L _).mp hne)
    exact hK (h𝔉.mono _ (h𝔉.conj L hL g) K hg)
  refine ⟨a + k • BurnsideRing.orbitClass (OrbitType.mk K), ?_⟩
  have hK2 : BurnsideRing.mark K (a + k • BurnsideRing.orbitClass (OrbitType.mk K)) =
      selfDegree d f K := by
    rw [map_add, map_zsmul, BurnsideRing.mark_orbitClass, BurnsideRing.markBasis_mk_self,
      smul_eq_mul, mul_comm]
    exact (sub_eq_iff_eq_add'.mp hk).symm
  rintro L (hL | ⟨g, rfl⟩)
  · rw [map_add, map_zsmul, BurnsideRing.mark_orbitClass, hnew L hL, smul_zero, add_zero, ha L hL]
  · rw [mark_mapConjSubgroup, hK2,
      selfDegree_mapConjSubgroup f g (hX.dim_mapConjSubgroup g K)]

/-- The unit sphere of a large representation is stable. -/
theorem IsLarge.isStable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (h : IsLarge ρ) :
    IsStable (RepSphere ρ) (RepSphere.dim ρ) :=
  { (ordinary_repSphere ρ).toGeometric with
    isotropy := h.exists_stabilizer
    three_le := h.three_le
    drop := h.drop
    realize := exists_selfDegree_eq_mark h }

/-- The join of a homotopy representation and a stable one is stable. -/
theorem IsStable.join {W A : Type} [TopologicalSpace W] [MulAction G W] [TopologicalSpace A]
    [MulAction G A] {d' : Subgroup G → ℕ} (hX : Geometric X d) (hW : IsStable W d')
    (hA : GHomotopyEquivalent G A (PairJoin X W)) (hA' : Geometric A (d + d')) :
    IsStable A (d + d') := by
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] {d : Subgroup G → ℕ} (h : Geometric Z d)
      (H : Subgroup G) : HasIndex (fixedPoints H Z) (d H) := h.spheres H (isClosed_discrete _)
  have hdrop (H L : Subgroup G) (h : H < L) : (d + d') L + 2 ≤ (d + d') H := by
    have h1 := hW.drop H L h
    have h2 := hX.antitone h.le
    change d L + d' L + 2 ≤ d H + d' H
    omega
  have h3 (H : Subgroup G) : 3 ≤ (d + d') H := (hW.three_le H).trans (Nat.le_add_left _ _)
  refine { hA' with isotropy := fun H => ?_, three_le := h3, drop := hdrop, realize := fun a => ?_ }
  · obtain ⟨x, hx⟩ := hA'.exists_stabilizer_eq_dimHull (H := H) (by have := h3 H; omega)
    refine ⟨x, hx.trans ?_⟩
    have hg := (hA'.isGreatest_dimHull H).1
    by_contra hne
    have h4 := hdrop H _ (lt_of_le_of_ne hg.1 (Ne.symm hne))
    have h5 := hg.2
    omega
  · obtain ⟨f, hf⟩ := hW.realize a
    obtain ⟨F, hF⟩ := exists_join_selfMap (hs hX) (hs hW.toGeometric) hA GMap.id f
    exact ⟨F, fun H => by rw [hF, selfDegree_id, one_mul, hf]⟩

/-- There are representations with stable unit spheres. -/
theorem exists_isStable_repSphere (G : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
      IsStable (RepSphere ρ) (RepSphere.dim ρ) := by
  obtain ⟨V, h1, h2, h3, ρ, h⟩ := exists_isLarge G
  exact ⟨V, h1, h2, h3, ρ, h.isStable⟩

/-- An element of the Burnside ring whose marks vanish at the groups of a closed family which
contains all groups larger than `H` has a mark at `H` divisible by `|WH|`. -/
theorem dvd_mark_of_family {G : Type} [Group G] [Finite G] {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) {H : Subgroup G} (hH : ∀ L, H < L → L ∈ 𝔉)
    {a : BurnsideRing G} (ha : ∀ L ∈ 𝔉, BurnsideRing.mark L a = 0) :
    (Nat.card (NormalizerQuotient H) : ℤ) ∣ BurnsideRing.mark H a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨V, _, _, _, ρ, hV⟩ := exists_isStable_repSphere G
  obtain ⟨o⟩ := exists_repOrientation' hV.toGeometric
  have hs (H : Subgroup G) := hV.spheres H (isClosed_discrete _)
  obtain ⟨f, hf⟩ := hV.realize a
  obtain ⟨f', hf'⟩ := hV.realize 0
  have h1 := degreeFunction_modEq hV hV.toGeometric o o h𝔉 hH (f₀ := f') (f₁ := f) fun L hL => by
    rw [degreeFunction_self hs, degreeFunction_self hs, hf', hf, ha L hL, map_zero]
  rw [degreeFunction_self hs, degreeFunction_self hs, hf', hf, map_zero] at h1
  exact Int.modEq_zero_iff_dvd.mp h1.symm

/-- **Exercise II(10.28).6 for finite groups.** The degree function `H ↦ d(f^H)` of a self-map of a
homotopy representation lies in the Burnside ring. -/
theorem exists_mark_eq_selfDegree (hX : Geometric X d) (f : GMap G X X) :
    ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a = selfDegree d f H := by
  obtain ⟨V, _, _, _, ρ, hV⟩ := exists_isStable_repSphere G
  obtain ⟨A, _, _, hA, -, hgeo, -⟩ := hX.toGeneralized.exists_join hV.toGeneralized
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] {d : Subgroup G → ℕ} (h : Geometric Z d)
      (H : Subgroup G) : HasIndex (fixedPoints H Z) (d H) := h.spheres H (isClosed_discrete _)
  obtain ⟨F, hF⟩ := exists_join_selfMap (hs hX) (hs hV.toGeometric) hA f GMap.id
  obtain ⟨a, ha⟩ := (hV.join hX hA (hgeo hX hV.toGeometric)).exists_mark_eq F
  exact ⟨a, fun H => by rw [ha, hF, selfDegree_id, mul_one]⟩

end TopComb.HomotopyRep
