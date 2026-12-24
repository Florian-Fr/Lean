module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinRetraction
public import TopComb.EquivariantHomotopy.FamilyHomology.Models
public import TopComb.TransformationGroups.SmashProduct

/-!
# Contractions of `E𝔉₁/E𝔉₂ ∧ Y` with parameters in `E𝔉₂`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7. Let `(E₁, E₂)` be a pair of
classifying spaces for families `𝔉₂ ⊆ 𝔉₁` of subgroups of `G`, and let `Y` be a pointed `G`-space.

* `IsFamilyPair.exists_contraction`: for `K ∈ 𝔉₂` the pair `(E₁, E₂)` is contractible as a pair of
  `K`-spaces, to a point of `E₂`;
* `IsFamilyPair.exists_smash_contraction`: hence `E₁/E₂ ∧ Y` is contractible as a pointed `K`-space;
* `IsFamilyPair.exists_smash_parametricContraction`: there is a pointed `G`-homotopy
  `I × B × (E₁/E₂ ∧ Y) → E₁/E₂ ∧ Y` from the projection to the constant map for every
  `𝔉₂`-numerable `G`-space `B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval Topology

namespace TopComb

universe u

variable {G : Type u} [Group G]

section Collapse

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- A homotopy `I × X → X` which preserves the invariant subspace `A` induces a homotopy of
`X/A`. -/
theorem Collapse.exists_descend_self {A : SubMulAction G X} (k : C(I × X, X))
    (hk : ∀ t, ∀ x ∈ A, k (t, x) ∈ A) :
    ∃ l : C(I × Collapse A, Collapse A), (∀ t x, l (t, .mk A x) = .mk A (k (t, x))) ∧
      ∀ t, l (t, .pt A) = .pt A := by
  let kt (t : I) : C(X, Collapse A) := ⟨fun x => .mk A (k (t, x)),
    Collapse.continuous_mk.comp (by fun_prop)⟩
  let l : I × Collapse A → Collapse A := fun p =>
    AdjunctionSpace.desc (kt p.1) (ContinuousMap.const _ (.pt A))
      (fun a => Collapse.mk_of_mem (hk p.1 a a.2)) p.2
  exact ⟨⟨l, AdjunctionSpace.continuous_prod_iff.2
    ⟨Collapse.continuous_mk.comp k.continuous, continuous_const⟩⟩, fun _ _ => rfl, fun _ => rfl⟩

end Collapse

/-- The smash product `E₁/E₂ ∧ Y` for a pair `(E₁, E₂)` of `G`-spaces and a pointed `G`-space
`Y`. -/
abbrev PairSmash [TopologicalSpace G] (E : GTopPair G) {Y : Type u}
    [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) : Type u :=
  Smash (G := G) (x₀ := Collapse.pt E.sub) Collapse.smul_pt hy₀

variable [TopologicalSpace G] [IsTopologicalGroup G]

namespace IsFamilyPair

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- For `K ∈ 𝔉₂` the pair `(E𝔉₁, E𝔉₂)` is contractible as a pair of `K`-spaces. -/
theorem exists_contraction (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) {K : Subgroup G} (hK : K ∈ 𝔉₂) :
    ∃ y₀ ∈ E.sub, ∃ k : C(I × E.carrier, E.carrier),
      (∀ t, ∀ a ∈ K, ∀ y, k (t, a • y) = a • k (t, y)) ∧ (∀ y, k (0, y) = y) ∧
      (∀ y, k (1, y) = y₀) ∧ ∀ t, ∀ y ∈ E.sub, k (t, y) ∈ E.sub := by
  obtain ⟨i⟩ := hE.sub.nonempty_map (isFamilyNumerable_quotient (G := G) hK)
  let D : GTopPair G :=
    { carrier := (G ⧸ K) × E.carrier
      sub := ⟨{p | p.2 ∈ E.sub}, fun g _ hp => E.sub.smul_mem g hp⟩ }
  have hD : IsGHaloRetract D.sub := by
    obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hE.halo
    refine ⟨⟨fun p => u p.2, u.continuous.comp continuous_snd⟩,
      ⟨fun p => (p.2.1, R (p.1, p.2.2)), (continuous_fst.comp continuous_snd).prodMk
        (R.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩,
      fun g x => hu g x.2, fun x hx => hu0 _ hx, fun t g x => Prod.ext rfl (hRG t g x.2),
      fun x => Prod.ext rfl (hR0 x.2), fun t x hx => hRA t _ hx, fun x hx => hR1 _ hx⟩
  let f : D ⟶ E := ⟨⟨⟨fun p => p.2, continuous_snd⟩, fun _ _ => rfl⟩, fun _ hx => hx⟩
  let f' : D ⟶ E := ⟨⟨⟨fun p => (i p.1 : E.carrier),
    continuous_subtype_val.comp (i.continuous.comp continuous_fst)⟩,
      fun g p => congrArg Subtype.val (i.map_smul g p.1)⟩, fun p _ => (i p.1).2⟩
  obtain ⟨F, hF0, hF1, hFG, hFS⟩ := hE.gHomotopic hD f f'
  refine ⟨i ((1 : G) : G ⧸ K), (i _).2, ⟨fun p => F (p.1, (((1 : G) : G ⧸ K), p.2)),
    F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
    fun t a ha y => ?_, fun y => hF0 _, fun y => hF1 _, fun t y hy => hFS t _ hy⟩
  have h1 : a • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
    QuotientGroup.eq.2 (by simpa using K.inv_mem ha)
  refine Eq.trans ?_ (hFG t a (((1 : G) : G ⧸ K), y))
  exact congrArg (fun z => F (t, (z, a • y))) h1.symm

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

/-- For `K ∈ 𝔉₂` the space `E𝔉₁/E𝔉₂ ∧ Y` is contractible as a pointed `K`-space. -/
theorem exists_smash_contraction (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hy₀ : ∀ g : G, g • y₀ = y₀)
    {K : Subgroup G} (hK : K ∈ 𝔉₂) : ∃ k : C(I × PairSmash E hy₀, PairSmash E hy₀),
      (∀ t, ∀ a ∈ K, ∀ y, k (t, a • y) = a • k (t, y)) ∧ (∀ y, k (0, y) = y) ∧
      (∀ y, k (1, y) = Smash.base) ∧ ∀ t, k (t, Smash.base) = Smash.base := by
  obtain ⟨e, he, k, hkK, hk0, hk1, hkS⟩ := hE.exists_contraction hK
  obtain ⟨l, hl, hl'⟩ := Collapse.exists_descend_self k hkS
  obtain ⟨m, hm, hm'⟩ := Collapse.exists_descend_self
    (A := wedgeSubMulAction (G := G) (x₀ := Collapse.pt E.sub) Collapse.smul_pt hy₀)
    ⟨fun p => (l (p.1, p.2.1), p.2.2), (l.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩
    fun t x hx => hx.imp (fun h => by
      change l (t, x.1) = _
      rw [h, hl']) id
  have hlK : ∀ t, ∀ a ∈ K, ∀ y, l (t, a • y) = a • l (t, y) := fun t a ha y => by
    induction y using Collapse.induction with
    | hmk x => rw [Collapse.smul_mk, hl, hl, hkK t a ha, Collapse.smul_mk]
    | hpt => rw [Collapse.smul_pt, hl', Collapse.smul_pt]
  refine ⟨m, fun t a ha y => ?_, fun y => ?_, fun y => ?_, hm'⟩
  · induction y using Collapse.induction with
    | hmk x =>
      rw [Collapse.smul_mk, hm, hm, Collapse.smul_mk]
      exact congrArg (fun z => Collapse.mk _ (z, a • x.2)) (hlK t a ha x.1)
    | hpt => rw [Collapse.smul_pt, hm', Collapse.smul_pt]
  · induction y using Collapse.induction with
    | hmk x =>
      rw [hm]
      refine congrArg (fun z => Collapse.mk _ (z, x.2)) (?_ : l (0, x.1) = x.1)
      obtain ⟨x, y⟩ := x
      induction x using Collapse.induction with
      | hmk x => exact (hl 0 x).trans (congrArg _ (hk0 x))
      | hpt => exact hl' 0
    | hpt => exact hm' 0
  · induction y using Collapse.induction with
    | hmk x =>
      rw [hm]
      refine Collapse.mk_of_mem (.inl (?_ : l (1, x.1) = _))
      obtain ⟨x, y⟩ := x
      induction x using Collapse.induction with
      | hmk x => exact (hl 1 x).trans (Collapse.mk_of_mem (by rw [hk1]; exact he))
      | hpt => exact hl' 1
    | hpt => exact hm' 1

/-- **The contraction of `E𝔉₁/E𝔉₂ ∧ Y` with parameters.** Let `B` be an `𝔉₂`-numerable `G`-space.
There is a pointed `G`-homotopy `I × B × (E𝔉₁/E𝔉₂ ∧ Y) → E𝔉₁/E𝔉₂ ∧ Y` from the projection to the
constant map. -/
theorem exists_smash_parametricContraction [LocallyCompactSpace G] [ContinuousSMul G Y]
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hy₀ : ∀ g : G, g • y₀ = y₀) {B : Type*} [TopologicalSpace B]
    [MulAction G B] (hB : IsFamilyNumerable 𝔉₂ B) :
    ∃ Φ : ParametricContraction G B (PairSmash E hy₀),
      ∀ t b, Φ.toMap (t, b, Smash.base) = Smash.base := by
  let S : SubMulAction G (PairSmash E hy₀) := ⟨{Smash.base}, fun g x hx => by
    obtain rfl : x = Smash.base := hx
    exact Smash.smul_base g⟩
  obtain ⟨F, hFG, hF0, hF1, hFS⟩ := exists_classifying_contraction (𝔉 := 𝔉₂) S fun K hK => by
    obtain ⟨k, hk, hk0, hk1, hkS⟩ := hE.exists_smash_contraction hy₀ hK
    refine ⟨Smash.base, k, hk, hk0, hk1, fun t y hy => ?_⟩
    obtain rfl : y = Smash.base := hy
    exact hkS t
  let p := hB.classifyingMap
  refine ⟨⟨⟨fun q => F (q.1, p q.2.1, q.2.2), F.continuous.comp (continuous_fst.prodMk
    ((p.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))⟩, fun g t b y => ?_, fun b y => hF0 _ _,
        fun b y y' => hF1 _ _ _⟩, fun t b => hFS t _ _ rfl⟩
  exact (congrArg (fun z => F (t, z, g • y)) (p.map_smul g b)).trans (hFG g t _ y)

end IsFamilyPair

end TopComb
