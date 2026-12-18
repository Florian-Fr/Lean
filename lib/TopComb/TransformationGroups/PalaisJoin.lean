module

public import TopComb.TransformationGroups.UniversalSpace

/-!
# The Palais join and Theorem II.9.5

The join and the Palais join of `G`-spaces `Y₁, …, Y_k` (G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 108) and Theorem II.9.5 (p. 109): the Palais
join of spaces `Yᵢ` with the properties of Lemma II.9.4 is `n`-universal for `G`-structures of type
`(H₁, …, H_k)`.

* `coneJoinSet Y`: the join `Y₁ * ⋯ * Y_k`, the points `(t₁y₁, …, t_ky_k)` of `CY₁ × ⋯ × CY_k` with
  `∑ tᵢ = 1`; `smul_mem_coneJoinSet`: it is invariant;
* `mem_stabilizer_iff_forall_coord_ne_zero`: the isotropy group of `(t₁y₁, …, t_ky_k)` is the
  intersection of the `G_{yⱼ}` with `tⱼ ≠ 0`;
* `palaisJoin G Y`: the Palais join `Y₁ ⊛ ⋯ ⊛ Y_k`, the points of the join whose isotropy group is
  `G_{yᵢ}` for some `i` with `tᵢ ≠ 0`, an invariant subspace;
* `isNUniversal_palaisJoin`: **Theorem II.9.5**.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Filter TopologicalSpace

namespace TopComb

universe u v w

section Join

variable {G : Type v} [Group G] {k : ℕ} (Y : Fin k → Type w)

/-- **The join** `Y₁ * ⋯ * Y_k` (Bredon, *Introduction to Compact Transformation Groups*,
p. 108): the points `(t₁y₁, …, t_ky_k)` of `CY₁ × ⋯ × CY_k` with `∑ tᵢ = 1`. -/
def coneJoinSet : Set (∀ i, ClosedCone (Y i)) :=
  {p | ∑ i, (ClosedCone.coord (p i) : ℝ) = 1}

variable {Y} [∀ i, MulAction G (Y i)]

/-- The join is invariant. -/
theorem smul_mem_coneJoinSet (g : G) {p : ∀ i, ClosedCone (Y i)} (hp : p ∈ coneJoinSet Y) :
    g • p ∈ coneJoinSet Y := by
  change ∑ i, (ClosedCone.coord ((g • p) i) : ℝ) = 1
  simp only [Pi.smul_apply, ClosedCone.coord_smul]
  exact hp

/-- **Isotropy groups in the join** (Bredon, *Introduction to Compact Transformation Groups*,
p. 108): `G_{(t₁y₁, …, t_ky_k)}` is the intersection of the `G_{yⱼ}` with `tⱼ ≠ 0`. -/
theorem mem_stabilizer_iff_forall_coord_ne_zero [∀ i, Nonempty (Y i)] {p : ∀ i, ClosedCone (Y i)}
    {g : G} : g ∈ stabilizer G p ↔
      ∀ j, ClosedCone.coord (p j) ≠ 0 → g ∈ stabilizer G (ClosedCone.base (p j)) := by
  constructor
  · intro hg j hj
    rw [← ClosedCone.stabilizer_eq_stabilizer_base hj]
    exact congrFun hg j
  · intro h
    funext j
    by_cases hj : ClosedCone.coord (p j) = 0
    · change g • p j = p j
      exact ClosedCone.eq_of_coord_eq_zero (by rw [ClosedCone.coord_smul, hj]) hj
    · have := h j hj
      rw [← ClosedCone.stabilizer_eq_stabilizer_base hj] at this
      exact this

variable (G Y)

/-- **The Palais join** `Y₁ ⊛ ⋯ ⊛ Y_k` (Bredon, *Introduction to Compact Transformation Groups*,
p. 108): the points `p = (t₁y₁, …, t_ky_k)` of the join with `G_p = G_{yᵢ}` for some `i` with
`tᵢ ≠ 0`; since `G_{tᵢyᵢ} = G_{yᵢ}` for `tᵢ ≠ 0` (`ClosedCone.stabilizer_mk_of_ne_zero`), the
condition is stated with `G_{tᵢyᵢ}`. It is invariant, so a `G`-space. -/
def palaisJoin : SubMulAction G (∀ i, ClosedCone (Y i)) where
  carrier := {p | p ∈ coneJoinSet Y ∧
    ∃ i, ClosedCone.coord (p i) ≠ 0 ∧ stabilizer G p = stabilizer G (p i)}
  smul_mem' g p := by
    rintro ⟨hp, i, hi, hpi⟩
    refine ⟨smul_mem_coneJoinSet g hp, i, by rwa [Pi.smul_apply, ClosedCone.coord_smul], ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj, Pi.smul_apply,
      stabilizer_smul_eq_stabilizer_map_conj, hpi]

variable {G Y}

/-- **Membership in the Palais join** in the book's form: `p = (t₁y₁, …, t_ky_k)` lies in the join
and `G_p = G_{yᵢ}` for some `i` with `tᵢ ≠ 0`. -/
theorem mem_palaisJoin_iff [∀ i, Nonempty (Y i)] {p : ∀ i, ClosedCone (Y i)} :
    p ∈ palaisJoin G Y ↔ p ∈ coneJoinSet Y ∧ ∃ i, ClosedCone.coord (p i) ≠ 0 ∧
      stabilizer G p = stabilizer G (ClosedCone.base (p i)) := by
  refine and_congr Iff.rfl (exists_congr fun i => ?_)
  refine ⟨fun ⟨hi, h⟩ => ⟨hi, ?_⟩, fun ⟨hi, h⟩ => ⟨hi, ?_⟩⟩
  · rw [h, ClosedCone.stabilizer_eq_stabilizer_base hi]
  · rw [h, ClosedCone.stabilizer_eq_stabilizer_base hi]

/-- In the join, `G_p ⊆ G_{yⱼ}` for all `j` with `tⱼ ≠ 0` (p. 108); in the Palais join, with
`G_p = G_{yᵢ}`, this gives `G_{yᵢ} ⊆ G_{yⱼ}` for those `j`. -/
theorem stabilizer_le_stabilizer_base [∀ i, Nonempty (Y i)] {p : ∀ i, ClosedCone (Y i)}
    {j : Fin k} (hj : ClosedCone.coord (p j) ≠ 0) :
    stabilizer G p ≤ stabilizer G (ClosedCone.base (p j)) := fun _ hg =>
  mem_stabilizer_iff_forall_coord_ne_zero.1 hg j hj

end Join

/-! ### Theorem II.9.5 -/

section Theorem95

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Theorem II.9.5** (Bredon, *Introduction to Compact Transformation Groups*, Theorem II.9.5
(p. 109)). Let `G` be a compact Lie group, `H₁, …, H_k` mutually nonconjugate closed subgroups
and, for each `i`, `Yᵢ` a nonempty compact Hausdorff `G`-space all of whose orbits have type
`G/Hᵢ`, with the extension property of Theorem II.9.3 for `Hᵢ` and `n`, embedded in an orthogonal
`G`-action as a neighborhood equivariant retract. Then the Palais join `Y = Y₁ ⊛ ⋯ ⊛ Y_k` has type
`Σ = (H₁, …, H_k)`, and for every metrizable `G`-space `X` of type `Σ` with `dim X/G ≤ n`, every
orbit structure preserving equivariant map `φ : A → Y` on a closed invariant `A ⊆ X` extends to an
orbit structure preserving equivariant map `ψ : X → Y`: `Y` is `n`-universal for `G`-structures of
type `Σ` (Definition II.9.6). -/
theorem isNUniversal_palaisJoin (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {k n : ℕ}
    (Hs : Fin k → Subgroup G) (hHs : ∀ i, IsClosed (Hs i : Set G))
    (hnc : ∀ i j, OrbitType.mk (Hs i) = OrbitType.mk (Hs j) → i = j) (Y : Fin k → Type w)
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, Nonempty (Y i)] [∀ i, MulAction G (Y i)] [∀ i, ContinuousSMul G (Y i)]
    (hYH : ∀ i (y : Y i), orbitTypeOf G y = OrbitType.mk (Hs i))
    (hYext : ∀ i, HasTypeExtensionProperty.{u} G (Hs i) n (Y i))
    (hYr : ∀ i, IsOrthogonalNeighborhoodRetract G (Y i)) :
    IsNUniversal.{u} G n (range fun i => OrbitType.mk (Hs i)) (palaisJoin G Y) := by
  classical
  -- The type of a point of the Palais join is the type of one of its nonzero coordinates.
  have htype : ∀ p : palaisJoin G Y, ∃ i, ClosedCone.coord ((p : ∀ i, ClosedCone (Y i)) i) ≠ 0 ∧
      stabilizer G p = stabilizer G (ClosedCone.base ((p : ∀ i, ClosedCone (Y i)) i)) ∧
      orbitTypeOf G p = OrbitType.mk (Hs i) := fun p => by
    obtain ⟨-, i, hi, hpi⟩ := p.2
    have hst : stabilizer G p = stabilizer G (ClosedCone.base ((p : ∀ i, ClosedCone (Y i)) i)) := by
      rw [SubMulAction.stabilizer_of_subMul, hpi, ClosedCone.stabilizer_eq_stabilizer_base hi]
    refine ⟨i, hi, hst, ?_⟩
    change OrbitType.mk (stabilizer G p) = _
    rw [hst]
    exact hYH i _
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨i, -, -, hi⟩ := htype p
    exact ⟨i, hi.symm⟩
  intro X _ _ _ _ hXt hdim A hA φ hφ
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have hφst : ∀ a : A, stabilizer G (φ a) = stabilizer G (a : X) := fun a => by
    rw [← SubMulAction.stabilizer_of_subMul a]
    exact (preservesOrbitStructure_iff_stabilizer_eq φ.map_smul).1 hφ a
  -- The components `φᵢ : A → CYᵢ`.
  let φc : ∀ i, EquivariantMap G A (ClosedCone (Y i)) := fun i =>
    { toFun := fun a => (φ a : ∀ i, ClosedCone (Y i)) i
      continuous_toFun := (continuous_apply i).comp (continuous_subtype_val.comp φ.continuous)
      map_smul' := fun g a => by
        change ((φ (g • a) : palaisJoin G Y) : ∀ i, ClosedCone (Y i)) i = _
        rw [φ.map_smul]
        rfl }
  have hφc : ∀ i (a : A), (a : X) ∈ pointsOfType G (Hs i) →
      ClosedCone.coord (φc i a) ≠ 0 := fun i a ha => by
    obtain ⟨j, hj, hst, hjt⟩ := htype (φ a)
    have hij : j = i := by
      refine hnc j i ?_
      rw [← hjt]
      change OrbitType.mk (stabilizer G (φ a)) = _
      rw [hφst]
      exact ha
    subst hij
    exact hj
  -- Lemma II.9.4 for each `i`.
  have hext : ∀ i, ∃ ψ : EquivariantMap G X (ClosedCone (Y i)), (∀ a : A, ψ a = φc i a) ∧
      ∀ x ∈ pointsOfType G (Hs i), ClosedCone.coord (ψ x) ≠ 0 := fun i =>
    exists_closedCone_extension hG (hHs i) (hYH i) (hYext i) (hYr i) hdim A hA (φc i)
      (hφc i)
  choose ψ' hψ'A hψ'P using hext
  let f : Fin k → X → ℝ := fun i x => (ClosedCone.coord (ψ' i x) : ℝ)
  have hfc : ∀ i, Continuous (f i) := fun i =>
    continuous_subtype_val.comp (ClosedCone.continuous_coord.comp (ψ' i).continuous)
  have hfG : ∀ i (g : G) (x : X), f i (g • x) = f i x := fun i g x => by
    simp only [f, (ψ' i).map_smul, ClosedCone.coord_smul]
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x => (ClosedCone.coord (ψ' i x)).2.1
  have hXi : ∀ x : X, ∃ i, x ∈ pointsOfType G (Hs i) := fun x => by
    obtain ⟨i, hi⟩ := hXt x
    exact ⟨i, hi.symm⟩
  let s : X → ℝ := fun x => ∑ i, f i x
  have hsc : Continuous s := by fun_prop
  have hfs : ∀ i x, f i x ≤ s x := fun i x =>
    Finset.single_le_sum (fun j _ => hf0 j x) (Finset.mem_univ i)
  have hspos : ∀ x, 0 < s x := fun x => by
    obtain ⟨i, hi⟩ := hXi x
    have : f i x ≠ 0 := fun h => hψ'P i x hi (Subtype.ext h)
    exact lt_of_lt_of_le (lt_of_le_of_ne (hf0 i x) (Ne.symm this)) (hfs i x)
  -- The normalized coordinates `hᵢ = fᵢ / ∑ fⱼ`.
  let h : Fin k → C(X, unitInterval) := fun i =>
    ⟨fun x => ⟨f i x / s x, div_nonneg (hf0 i x) (hspos x).le,
      (div_le_one (hspos x)).2 (hfs i x)⟩,
      ((hfc i).div hsc fun x => (hspos x).ne').subtype_mk _⟩
  have hh0 : ∀ i x, h i x ≠ 0 ↔ ClosedCone.coord (ψ' i x) ≠ 0 := fun i x => by
    rw [not_iff_not]
    constructor
    · intro hx
      have : f i x / s x = 0 := congrArg Subtype.val hx
      rw [div_eq_zero_iff, or_iff_left (hspos x).ne'] at this
      exact Subtype.ext this
    · intro hx
      refine Subtype.ext ?_
      change f i x / s x = 0
      simp only [f, hx, Set.Icc.coe_zero, zero_div]
  have hhG : ∀ i (g : G) (x : X), h i (g • x) = h i x := fun i g x => by
    refine Subtype.ext ?_
    change f i (g • x) / s (g • x) = f i x / s x
    simp only [s, hfG]
  let θ : ∀ i, X → Y i := fun i x => ClosedCone.base (ψ' i x)
  have hθc : ∀ i, ContinuousOn (θ i) {x | h i x ≠ 0} := fun i =>
    ClosedCone.continuousOn_base.comp (ψ' i).continuous.continuousOn fun x hx =>
      (hh0 i x).1 hx
  have hθG : ∀ i (g : G) (x : X), h i x ≠ 0 → θ i (g • x) = g • θ i x := fun i g x hx => by
    simp only [θ, (ψ' i).map_smul]
    exact ClosedCone.base_smul g ((hh0 i x).1 hx)
  let ψc : ∀ i, EquivariantMap G X (ClosedCone (Y i)) := fun i =>
    ClosedCone.equivariantMapOfCoord (h i) (hhG i) (θ i) (hθc i) (hθG i)
  let Ψ : X → ∀ i, ClosedCone (Y i) := fun x i => ψc i x
  have hΨc : Continuous Ψ := continuous_pi fun i => (ψc i).continuous
  have hΨG : ∀ (g : G) (x : X), Ψ (g • x) = g • Ψ x := fun g x =>
    funext fun i => (ψc i).map_smul g x
  -- For `x` of type `G/Hᵢ`, `G_x = G_{Ψ(x)} = G_{hᵢ(x) θᵢ(x)}`.
  have hkey : ∀ x : X, ∃ i, h i x ≠ 0 ∧ stabilizer G (Ψ x) = stabilizer G (Ψ x i) ∧
      stabilizer G (Ψ x) = stabilizer G x := fun x => by
    obtain ⟨i, hi⟩ := hXi x
    have hhi : h i x ≠ 0 := (hh0 i x).2 (hψ'P i x hi)
    have hΨi : stabilizer G (Ψ x i) = stabilizer G (θ i x) :=
      ClosedCone.stabilizer_mk_of_ne_zero hhi _
    have h1 : stabilizer G x ≤ stabilizer G (Ψ x) := stabilizer_le_stabilizer_apply hΨG x
    have h2 : stabilizer G (Ψ x) ≤ stabilizer G (Ψ x i) := fun g hg => congrFun hg i
    have hconj : OrbitType.mk (stabilizer G (Ψ x i)) = OrbitType.mk (stabilizer G x) := by
      rw [hΨi]
      exact (hYH i _).trans hi.symm
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hconj
    have heq : stabilizer G (Ψ x i) = stabilizer G x :=
      eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul x) (h1.trans h2) ha
    exact ⟨i, hhi, le_antisymm h2 (heq ▸ h1), le_antisymm (heq ▸ h2) h1⟩
  have hΨsum : ∀ x, ∑ i, (ClosedCone.coord (Ψ x i) : ℝ) = 1 := fun x => by
    change ∑ i, f i x / s x = 1
    rw [← Finset.sum_div, div_self (hspos x).ne']
  have hΨmem : ∀ x, Ψ x ∈ palaisJoin G Y := fun x => by
    obtain ⟨i, hhi, hst, -⟩ := hkey x
    exact ⟨hΨsum x, i, hhi, hst⟩
  let ψ : EquivariantMap G X (palaisJoin G Y) :=
    { toFun := fun x => ⟨Ψ x, hΨmem x⟩
      continuous_toFun := hΨc.subtype_mk _
      map_smul' := fun g x => Subtype.ext (hΨG g x) }
  refine ⟨ψ, ?_, fun a => ?_⟩
  · refine (preservesOrbitStructure_iff_stabilizer_eq ψ.map_smul).2 fun x => ?_
    rw [SubMulAction.stabilizer_of_subMul]
    obtain ⟨i, -, -, hst⟩ := hkey x
    exact hst
  · refine Subtype.ext (funext fun i => ?_)
    change ClosedCone.mk (h i a) (θ i a) = (φ a : ∀ i, ClosedCone (Y i)) i
    have hsa : s a = 1 := by
      change ∑ i, (ClosedCone.coord (ψ' i a) : ℝ) = 1
      simp only [hψ'A]
      exact (φ a).2.1
    have hha : h i a = ClosedCone.coord (ψ' i a) := by
      refine Subtype.ext ?_
      change f i a / s a = _
      rw [hsa, div_one]
    rw [hha]
    change ClosedCone.mk (ClosedCone.coord (ψ' i a)) (ClosedCone.base (ψ' i a)) = _
    rw [ClosedCone.mk_coord_base, hψ'A]
    rfl

end Theorem95

end TopComb
