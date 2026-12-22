/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SliceTheorem
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Group

/-!
# Equivariant maps between homogeneous spaces up to equivalence

Two equivariant maps `φ, ψ : X → Y` of `G`-spaces are *equivalent* if `ψ ∘ α = β ∘ φ` for
equivalences of `G`-spaces (equivariant homeomorphisms) `α : X → X` and `β : Y → Y`. For closed
subgroups `H` and `K` of a compact group `G` this file describes the equivalence classes of
equivariant maps `G/H → G/K` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition V.4.3 (p. 245)):

* `cosetMapEquiv`: `φ ↦ φ(eH)` is a bijection from the equivariant maps `G/H → G/K` onto the
  fixed set `(G/K)^H` (Chapter I, Exercise 12);
* `areEquivalentMaps_iff`, `equivalenceClassesEquiv`: the equivalence classes correspond to the
  orbits of the action of `N(H) × N(K)` on `(G/K)^H`, `(a, b) · gK = a g b K`; this action
  factors through `N(H)/H × N(K)/K`;
* `areEquivalentMaps_iff_exists_conj`, `exists_stabilizer_conj_eq`: the equivalence classes
  correspond to the simultaneous conjugacy classes of pairs `(H', K')` with `H' ⊆ K'`, `H'`
  conjugate to `H` and `K'` conjugate to `K`, the map `φ` giving the pair
  `(H, G_{φ(eH)})`;
* `forall_areEquivalentMaps_iff`: for `H ⊆ K` there is exactly one class if and only if
  `(G/K)^H = N(H) N(K) / K`;
* `forall_areEquivalentMaps_of_isPretransitive`,
  `isPretransitive_fixedPointsNormalizer_of_isPreconnected`,
  `forall_areEquivalentMaps_of_isPreconnected`: this holds when `N(H)` is transitive on
  `(G/K)^H`, which is the case when `(G/K)^H` is connected and `G` is a compact Lie group;
* `forall_areEquivalentMaps_of_sphere`: the remark after Proposition V.4.3 (p. 246), for a
  compact Lie group acting linearly and isometrically and transitively on the unit sphere.

The book's right translations `R_b : gK ↦ g b⁻¹ K` are written as products in `G`.
-/

@[expose] public section

open Set Topology MulAction Function Manifold

open scoped ContDiff

namespace TopComb

section Equivalence

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- **Equivalent equivariant maps.** Equivariant maps `φ, ψ : X → Y` are equivalent if
`ψ ∘ α = β ∘ φ` for equivalences of `G`-spaces `α : X → X` and `β : Y → Y`, that is, if they
agree up to composition with equivalences of the domain and of the target (Bredon,
*Introduction to Compact Transformation Groups*, Section V.4 (p. 244)). -/
def AreEquivalentMaps (φ ψ : EquivariantMap G X Y) : Prop :=
  ∃ α : EquivariantHomeomorph G X X, ∃ β : EquivariantHomeomorph G Y Y, ∀ x, ψ (α x) = β (φ x)

end Equivalence

section CosetMaps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H K : Subgroup G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The stabilizer of the coset `gK` is the conjugate `g K g⁻¹`. -/
theorem stabilizer_coset_mk (g : G) :
    stabilizer G ((g : G) : G ⧸ K) = K.map (MulAut.conj g).toMonoidHom := by
  have : ((g : G) : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rw [this, stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]

omit [IsTopologicalGroup G] in
variable {H} in
/-- An equivariant map out of `G/H` is determined by its value at `eH`. -/
theorem equivariantMap_eq_of_apply_one {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {φ ψ : EquivariantMap G (G ⧸ H) Y} (h : φ ((1 : G) : G ⧸ H) = ψ ((1 : G) : G ⧸ H)) :
    φ = ψ := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hg : ((g : G) : G ⧸ H) = g • ((1 : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    rw [hg, φ.map_smul, ψ.map_smul, h]

omit [IsTopologicalGroup G] in
/-- An equivariant map `G/H → G/K` takes `eH` into the fixed set `(G/K)^H`. -/
theorem apply_one_mem_fixedPointsNormalizer (φ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    φ ((1 : G) : G ⧸ H) ∈ fixedPointsNormalizer H K := by
  show ∀ h ∈ H, h • φ ((1 : G) : G ⧸ H) = φ ((1 : G) : G ⧸ H)
  intro h hh
  rw [← φ.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using H.inv_mem hh)

/-- **Equivariant maps `G/H → G/K` and the fixed set `(G/K)^H`.** The evaluation `φ ↦ φ(eH)`
is a bijection from the equivariant maps `G/H → G/K` onto `(G/K)^H`; the inverse takes `bK` to
`gH ↦ g b K` (Bredon, *Introduction to Compact Transformation Groups*, Chapter I, Exercise 12,
used in the proof of Proposition V.4.3 (p. 245)). -/
noncomputable def cosetMapEquiv :
    EquivariantMap G (G ⧸ H) (G ⧸ K) ≃ fixedPointsNormalizer H K where
  toFun φ := ⟨φ ((1 : G) : G ⧸ H), apply_one_mem_fixedPointsNormalizer H K φ⟩
  invFun q := homogeneousMap H K (Quotient.out (q : G ⧸ K) : G)⁻¹ (fun h hh => by
    have hq := q.2
    rw [← QuotientGroup.out_eq' (q : G ⧸ K), mem_fixedPointsNormalizer_mk_iff] at hq
    simpa using hq h hh)
  left_inv φ := equivariantMap_eq_of_apply_one (by simp)
  right_inv q := Subtype.ext (by simp)

@[simp]
theorem coe_cosetMapEquiv_apply (φ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    (cosetMapEquiv H K φ : G ⧸ K) = φ ((1 : G) : G ⧸ H) :=
  rfl

/-- **The action of `N(H) × N(K)` on `(G/K)^H`.** Two points of `(G/K)^H` are related if the
second is `a g b K` for an element `a` of the normalizer `N(H)`, an element `b` of `N(K)`, and
`gK` the first point: the orbit relation of the action of `N(H)/H × N(K)/K` on `(G/K)^H`, with
`N(H)/H` acting on the left and `N(K)/K` on the right (Bredon, *Introduction to Compact
Transformation Groups*, Proposition V.4.3 (p. 245)). -/
def FixedCosetRel (x y : fixedPointsNormalizer H K) : Prop :=
  ∃ a ∈ Subgroup.normalizer (H : Set G), ∃ b ∈ Subgroup.normalizer (K : Set G), ∃ g : G,
    (x : G ⧸ K) = g ∧ (y : G ⧸ K) = ((a * g * b : G) : G ⧸ K)

omit [IsTopologicalGroup G] in
private theorem apply_mk_eq {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (φ : EquivariantMap G (G ⧸ H) Y) (g : G) :
    φ ((g : G) : G ⧸ H) = g • φ ((1 : G) : G ⧸ H) := by
  rw [← φ.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- **Proposition V.4.3, first statement.** For closed subgroups `H` and `K` of a compact group
`G`, equivariant maps `φ, ψ : G/H → G/K` are equivalent if and only if `φ(eH)` and `ψ(eH)` lie in
one orbit of the action of `N(H) × N(K)` on `(G/K)^H` (Bredon, *Introduction to Compact
Transformation Groups*, Proposition V.4.3 (p. 245)). -/
theorem areEquivalentMaps_iff [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    AreEquivalentMaps φ ψ ↔ FixedCosetRel H K (cosetMapEquiv H K φ) (cosetMapEquiv H K ψ) := by
  constructor
  · rintro ⟨α, β, hαβ⟩
    obtain ⟨a, ha, hαa, -⟩ := exists_mem_normalizer_of_equivariantMap hH α.toEquivariantMap
    obtain ⟨b, hb, hβb, -⟩ := exists_mem_normalizer_of_equivariantMap hK β.toEquivariantMap
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H))
    refine ⟨a, ha, b⁻¹, Subgroup.inv_mem _ hb, g, hg.symm, ?_⟩
    have h1 := hαβ ((a : G) : G ⧸ H)
    have h2 : α ((a : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      rw [← EquivariantHomeomorph.coe_toEquivariantMap, hαa, mul_inv_cancel]
    rw [h2, apply_mk_eq H φ, ← hg, MulAction.Quotient.smul_mk, smul_eq_mul,
      ← EquivariantHomeomorph.coe_toEquivariantMap, hβb] at h1
    simpa [inv_inv] using h1
  · rintro ⟨a, ha, b, hb, g, hg, hψ⟩
    refine ⟨homogeneousEquivariantHomeomorph a (conj_mem_of_mem_normalizer H ha)
      (conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ ha)),
      homogeneousEquivariantHomeomorph b⁻¹
        (conj_mem_of_mem_normalizer K (Subgroup.inv_mem _ hb))
        (conj_mem_of_mem_normalizer K (Subgroup.inv_mem _ (Subgroup.inv_mem _ hb))),
      fun x => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H x =>
      simp only [coe_homogeneousEquivariantHomeomorph, homogeneousMap_mk]
      rw [apply_mk_eq H ψ, apply_mk_eq H φ]
      simp only [coe_cosetMapEquiv_apply] at hg hψ
      rw [hψ, hg, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
        smul_eq_mul, homogeneousMap_mk, inv_inv]
      congr 1
      group

/-- **Proposition V.4.3: classes of maps and orbits on `(G/K)^H`.** For closed subgroups `H`
and `K` of a compact group `G`, `φ ↦ φ(eH)` induces a one-one correspondence between the
equivalence classes of equivariant maps `G/H → G/K` and the orbits of the action of
`N(H)/H × N(K)/K` on `(G/K)^H` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition V.4.3 (p. 245)). -/
noncomputable def equivalenceClassesEquiv [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) :
    Quot (AreEquivalentMaps (G := G) (X := G ⧸ H) (Y := G ⧸ K)) ≃ Quot (FixedCosetRel H K) :=
  Quot.congr (cosetMapEquiv H K) (areEquivalentMaps_iff H K hH hK)

theorem equivalenceClassesEquiv_mk [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (φ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    equivalenceClassesEquiv H K hH hK (Quot.mk _ φ) = Quot.mk _ (cosetMapEquiv H K φ) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The subgroup `H` fixes `φ(eH)`: `H ⊆ G_{φ(eH)}`. -/
theorem le_stabilizer_apply_one [TopologicalSpace G] (φ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    H ≤ stabilizer G (φ ((1 : G) : G ⧸ H)) :=
  fun h hh => apply_one_mem_fixedPointsNormalizer H K φ h hh

/-- **Proposition V.4.3: classes of maps and pairs of subgroups.** For closed subgroups `H` and
`K` of a compact group `G`, equivariant maps `φ, ψ : G/H → G/K` are equivalent if and only if the
pairs `(H, G_{φ(eH)})` and `(H, G_{ψ(eH)})` are simultaneously conjugate (Bredon, *Introduction to
Compact Transformation Groups*, Proposition V.4.3 (p. 245)). -/
theorem areEquivalentMaps_iff_exists_conj [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    AreEquivalentMaps φ ψ ↔ ∃ c : G, H.map (MulAut.conj c).toMonoidHom = H ∧
      (stabilizer G (φ ((1 : G) : G ⧸ H))).map (MulAut.conj c).toMonoidHom =
        stabilizer G (ψ ((1 : G) : G ⧸ H)) := by
  rw [areEquivalentMaps_iff H K hH hK]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H))
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (ψ ((1 : G) : G ⧸ H))
  rw [← hx, ← hy, stabilizer_coset_mk, stabilizer_coset_mk]
  constructor
  · rintro ⟨a, ha, b, hb, g, hg, hψ⟩
    simp only [coe_cosetMapEquiv_apply] at hg hψ
    rw [← hx] at hg
    rw [← hy] at hψ
    obtain ⟨k, hk, rfl⟩ : ∃ k ∈ K, g = x * k :=
      ⟨x⁻¹ * g, QuotientGroup.eq.1 hg, by group⟩
    have hy' : y⁻¹ * (a * (x * k) * b) ∈ K := QuotientGroup.eq.1 hψ
    refine ⟨a, ?_, ?_⟩
    · ext z
      rw [mem_map_conj_iff]
      exact (Subgroup.mem_normalizer_iff''.1 ha z).symm
    · ext z
      rw [mem_map_conj_iff, mem_map_conj_iff, mem_map_conj_iff]
      -- `y = a x k b k'` with `k' ∈ K`.
      set k' := y⁻¹ * (a * (x * k) * b)
      have hy'' : y = a * x * (k * b * k'⁻¹) := by simp only [k']; group
      have hkb : k * b * k'⁻¹ ∈ Subgroup.normalizer (K : Set G) :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.le_normalizer hk) hb)
          (Subgroup.le_normalizer (K.inv_mem hy'))
      rw [hy'', Subgroup.mem_normalizer_iff''.1 hkb]
      constructor <;> intro h <;> convert h using 1 <;> group
  · rintro ⟨c, hc, hck⟩
    have hcN : c ∈ Subgroup.normalizer (H : Set G) := Subgroup.mem_normalizer_iff''.2 fun h => by
      rw [← mem_map_conj_iff, hc]
    have hn : y⁻¹ * c * x ∈ Subgroup.normalizer (K : Set G) := by
      refine Subgroup.mem_normalizer_iff''.2 fun w => ?_
      have := SetLike.ext_iff.1 hck (y * w * y⁻¹)
      rw [mem_map_conj_iff, mem_map_conj_iff, mem_map_conj_iff] at this
      have e1 : y⁻¹ * (y * w * y⁻¹) * y = w := by group
      have e2 : x⁻¹ * (c⁻¹ * (y * w * y⁻¹) * c) * x =
          (y⁻¹ * c * x)⁻¹ * w * (y⁻¹ * c * x) := by group
      rw [e1, e2] at this
      exact this.symm
    refine ⟨c, hcN, (y⁻¹ * c * x)⁻¹, Subgroup.inv_mem _ hn, x, by simp [hx], ?_⟩
    simp only [coe_cosetMapEquiv_apply, ← hy]
    congr 1
    group

/-- **Proposition V.4.3: every pair occurs.** Every pair `(H', K')` with `H' ⊆ K'`, `H'` conjugate
to `H` and `K'` conjugate to `K` is simultaneously conjugate to the pair `(H, G_{φ(eH)})` of an
equivariant map `φ : G/H → G/K`, by the element conjugating `H` to `H'` (Bredon, *Introduction to
Compact Transformation Groups*, Proposition V.4.3 (p. 245)). -/
theorem exists_stabilizer_conj_eq {H' K' : Subgroup G} (hHK : H' ≤ K') {c d : G}
    (hc : H.map (MulAut.conj c).toMonoidHom = H') (hd : K.map (MulAut.conj d).toMonoidHom = K') :
    ∃ φ : EquivariantMap G (G ⧸ H) (G ⧸ K),
      (stabilizer G (φ ((1 : G) : G ⧸ H))).map (MulAut.conj c).toMonoidHom = K' := by
  have hmem : ((c⁻¹ * d : G) : G ⧸ K) ∈ fixedPointsNormalizer H K := by
    rw [mem_fixedPointsNormalizer_mk_iff]
    intro h hh
    have h1 : c * h * c⁻¹ ∈ K' := hHK (by rw [← hc, mem_map_conj_iff]; simpa [mul_assoc] using hh)
    rw [← hd, mem_map_conj_iff] at h1
    convert h1 using 1
    group
  refine ⟨(cosetMapEquiv H K).symm ⟨_, hmem⟩, ?_⟩
  have h1 : ((cosetMapEquiv H K).symm ⟨_, hmem⟩ : EquivariantMap G (G ⧸ H) (G ⧸ K))
      ((1 : G) : G ⧸ H) = ((c⁻¹ * d : G) : G ⧸ K) := by
    rw [← coe_cosetMapEquiv_apply, Equiv.apply_symm_apply]
  rw [h1, stabilizer_coset_mk, ← hd]
  ext z
  rw [mem_map_conj_iff, mem_map_conj_iff, mem_map_conj_iff]
  constructor <;> intro h <;> convert h using 1 <;> group

/-- **Proposition V.4.3, second statement.** For closed subgroups `H ⊆ K` of a compact group
`G`, all equivariant maps `G/H → G/K` are equivalent if and only if `(G/K)^H = N(H) N(K) / K`
(Bredon, *Introduction to Compact Transformation Groups*, Proposition V.4.3 (p. 245)). The
projection `G/H → G/K` is such a map. -/
theorem forall_areEquivalentMaps_iff [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K) :
    (∀ φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K), AreEquivalentMaps φ ψ) ↔
      ∀ q ∈ fixedPointsNormalizer H K, ∃ a ∈ Subgroup.normalizer (H : Set G),
        ∃ b ∈ Subgroup.normalizer (K : Set G), q = ((a * b : G) : G ⧸ K) := by
  have hπ : ∀ h ∈ H, (1 : G) * h * (1 : G)⁻¹ ∈ K := fun h hh => by simpa using hHK hh
  constructor
  · intro hall q hq
    obtain ⟨a, ha, b, hb, g, hg, hψ⟩ := (areEquivalentMaps_iff H K hH hK _ _).1
      (hall (homogeneousMap H K 1 hπ) ((cosetMapEquiv H K).symm ⟨q, hq⟩))
    simp only [Equiv.apply_symm_apply] at hψ
    simp only [coe_cosetMapEquiv_apply, homogeneousMap_mk, one_mul, inv_one] at hg
    have hgK : g ∈ K := by simpa using QuotientGroup.eq.1 hg
    exact ⟨a, ha, g * b, Subgroup.mul_mem _ (Subgroup.le_normalizer hgK) hb, by
      rw [hψ, mul_assoc]⟩
  · intro hq φ ψ
    obtain ⟨a, ha, b, hb, hφ⟩ := hq _ (apply_one_mem_fixedPointsNormalizer H K φ)
    obtain ⟨a', ha', b', hb', hψ⟩ := hq _ (apply_one_mem_fixedPointsNormalizer H K ψ)
    refine (areEquivalentMaps_iff H K hH hK φ ψ).2 ⟨a' * a⁻¹,
      Subgroup.mul_mem _ ha' (Subgroup.inv_mem _ ha), b⁻¹ * b',
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hb', a * b, hφ, ?_⟩
    rw [coe_cosetMapEquiv_apply, hψ]
    congr 1
    group

/-- **Proposition V.4.3: transitive normalizer.** For closed subgroups `H ⊆ K` of a compact
group `G`, if `N(H)` acts transitively on `(G/K)^H`, then all equivariant maps `G/H → G/K` are
equivalent (Bredon, *Introduction to Compact Transformation Groups*, Proposition V.4.3
(p. 245)). -/
theorem forall_areEquivalentMaps_of_isPretransitive [CompactSpace G] (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    [IsPretransitive (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K)]
    (φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K)) : AreEquivalentMaps φ ψ := by
  refine (forall_areEquivalentMaps_iff H K hH hK hHK).2 (fun q hq => ?_) φ ψ
  have h1 : ((1 : G) : G ⧸ K) ∈ fixedPointsNormalizer H K := by
    rw [mem_fixedPointsNormalizer_mk_iff]
    intro h hh
    simpa using hHK hh
  obtain ⟨a, ha⟩ := exists_smul_eq (Subgroup.normalizer (H : Set G))
    (⟨_, h1⟩ : fixedPointsNormalizer H K) ⟨q, hq⟩
  refine ⟨a, a.2, 1, Subgroup.one_mem _, ?_⟩
  have : (a : G) • ((1 : G) : G ⧸ K) = q := congrArg Subtype.val ha
  rw [← this, MulAction.Quotient.smul_mk, smul_eq_mul]

end CosetMaps

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I

/-- **Connected fixed sets.** For closed subgroups `H` and `K` of a compact Lie group `G`, if the
fixed set `(G/K)^H` is connected, then `N(H)` acts transitively on it: the action has finitely
many orbits (Corollary II.5.7), and these are closed, hence open in `(G/K)^H` (Bredon,
*Introduction to Compact Transformation Groups*, proof of Proposition V.4.3 (p. 245)). -/
theorem isPretransitive_fixedPointsNormalizer_of_isPreconnected {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K))) :
    IsPretransitive (Subgroup.normalizer (H : Set G)) (fixedPointsNormalizer H K) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (K : Set G) := hK
  have := finite_orbitRel_fixedPointsNormalizer_of_lieGroup I hH hK
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  set N := Subgroup.normalizer (H : Set G)
  set F := fixedPointsNormalizer H K
  have hpre : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.1 hc
  -- Orbits are compact, hence closed.
  have horbit : ∀ z : F, IsClosed (orbit N z) := fun z => by
    have hcont : Continuous fun n : N => n • z := by
      refine continuous_induced_rng.2 ?_
      change Continuous fun n : N => (n : G) • (z : G ⧸ K)
      exact continuous_subtype_val.smul continuous_const
    exact (isCompact_range hcont).isClosed
  have : T1Space (orbitRel.Quotient N F) := ⟨fun o => by
    induction o using Quotient.inductionOn' with
    | h z =>
      rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
      convert horbit z using 1
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact Quotient.eq''.trans (orbitRel_apply)⟩
  refine ⟨fun x y => ?_⟩
  have hπ : Continuous (Quotient.mk (orbitRel N F)) := continuous_quot_mk
  exact mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.eq.1 (hπ.isConst_of_preconnectedSpace y x)))

/-- **Proposition V.4.3, connected fixed set.** For closed subgroups `H ⊆ K` of a compact Lie
group `G` with `(G/K)^H` connected, all equivariant maps `G/H → G/K` are equivalent (Bredon,
*Introduction to Compact Transformation Groups*, Proposition V.4.3 (p. 245)). -/
theorem forall_areEquivalentMaps_of_isPreconnected {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (φ ψ : EquivariantMap G (G ⧸ H) (G ⧸ K)) : AreEquivalentMaps φ ψ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := isPretransitive_fixedPointsNormalizer_of_isPreconnected I hH hK hc
  exact forall_areEquivalentMaps_of_isPretransitive H K hH hK hHK φ ψ

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- **Remark after Proposition V.4.3.** Let a compact Lie group `G` act linearly and by isometries
on a real normed space `V`, transitively on the unit sphere. Let `x₀, x₁` be linearly independent
vectors with `‖x₀‖ = 1`, `K = G_{x₀}` and `H = G_{x₀} ∩ G_{x₁}`. Then there is an equivariant map
`G/H → G/K`, and all such maps are equivalent: `(G/K)^H` is the unit sphere of the fixed vectors
of `H`, which contain `x₀` and `x₁`, so it is connected (Bredon, *Introduction to Compact
Transformation Groups*, remark after Proposition V.4.3 (p. 246)). For `G ⊆ O(n)` transitive on
`S^{n-1}`, `x₀ = e_n` and `x₁ = e_{n-1}` this is the case `K = G ∩ O(n-1)`,
`H = G ∩ O(n-2)` of the book. -/
theorem forall_areEquivalentMaps_of_sphere (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    {x₀ x₁ : V} (hx₀ : ‖x₀‖ = 1) (hli : LinearIndependent ℝ ![x₀, x₁])
    (htrans : ∀ v : V, ‖v‖ = 1 → ∃ g : G, g • x₀ = v) :
    Nonempty (EquivariantMap G (G ⧸ (stabilizer G x₀ ⊓ stabilizer G x₁))
      (G ⧸ stabilizer G x₀)) ∧
    ∀ φ ψ : EquivariantMap G (G ⧸ (stabilizer G x₀ ⊓ stabilizer G x₁)) (G ⧸ stabilizer G x₀),
      AreEquivalentMaps φ ψ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set K := stabilizer G x₀
  set H := stabilizer G x₀ ⊓ stabilizer G x₁
  have hHK : H ≤ K := inf_le_left
  have hcl : ∀ v : V, IsClosed (stabilizer G v : Set G) := fun v =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have hK : IsClosed (K : Set G) := hcl x₀
  have hH : IsClosed (H : Set G) := (hcl x₀).inter (hcl x₁)
  refine ⟨⟨homogeneousMap H K 1 (fun h hh => by simpa using hHK hh)⟩, ?_⟩
  refine forall_areEquivalentMaps_of_isPreconnected I hH hK hHK ?_
  -- The subspace `W` of vectors fixed by `H`.
  let W : Submodule ℝ V :=
    { carrier := {v | ∀ h ∈ H, h • v = v}
      add_mem' := fun {a b} ha hb h hh => by rw [smul_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => smul_zero h
      smul_mem' := fun c v hv h hh => by rw [smul_comm, hv h hh] }
  have hx₀W : x₀ ∈ W := fun h hh => (Subgroup.mem_inf.1 hh).1
  have hx₁W : x₁ ∈ W := fun h hh => (Subgroup.mem_inf.1 hh).2
  -- The unit sphere of `W` is connected.
  have hrank : 1 < Module.rank ℝ W := by
    have hli' : LinearIndependent ℝ ![(⟨x₀, hx₀W⟩ : W), ⟨x₁, hx₁W⟩] := by
      apply LinearIndependent.of_comp W.subtype
      convert hli using 1
      ext i
      fin_cases i <;> rfl
    have h2 : (2 : Cardinal) ≤ Module.rank ℝ W := by
      simpa using hli'.cardinal_lift_le_rank
    exact lt_of_lt_of_le Cardinal.one_lt_two h2
  have hS : IsPreconnected ((W : Set V) ∩ Metric.sphere 0 1) := by
    have h := (isConnected_sphere hrank (0 : W) zero_le_one).isPreconnected.image
      (W.subtype : W → V) continuous_subtype_val.continuousOn
    convert h using 1
    ext v
    constructor
    · rintro ⟨hvW, hv⟩
      exact ⟨⟨v, hvW⟩, by simpa using hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, by simpa using hw⟩
  -- The orbit map `G/K → V`, `gK ↦ g x₀`, an embedding onto the unit sphere.
  let Φ : G ⧸ K → V := fun q => (quotientStabilizerHomeomorphOrbit x₀ q : V)
  have hΦ : IsEmbedding Φ :=
    IsEmbedding.subtypeVal.comp (quotientStabilizerHomeomorphOrbit x₀).isEmbedding
  have hΦmk : ∀ g : G, Φ (g : G ⧸ K) = g • x₀ := quotientStabilizerHomeomorphOrbit_mk x₀
  have hΦsmul : ∀ (g : G) (q : G ⧸ K), Φ (g • q) = g • Φ q := fun g q => by
    induction q using QuotientGroup.induction_on with
    | H g' => rw [MulAction.Quotient.smul_mk, hΦmk, hΦmk, smul_eq_mul, mul_smul]
  have himage : Φ '' (fixedPointsNormalizer H K : Set (G ⧸ K)) =
      (W : Set V) ∩ Metric.sphere 0 1 := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : ∀ h ∈ H, h • q = q := hq
      refine ⟨fun h hh => by rw [← hΦsmul, hq' h hh], ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      simp [hΦmk, hnorm, hx₀]
    · rintro ⟨hvW, hv⟩
      obtain ⟨g, rfl⟩ := htrans v (by simpa using hv)
      refine ⟨(g : G ⧸ K), fun h hh => hΦ.injective ?_, hΦmk g⟩
      rw [hΦsmul, hΦmk]
      exact hvW h hh
  rw [← hΦ.isInducing.isPreconnected_image, himage]
  exact hS

end Sphere

end LieGroup

end TopComb
