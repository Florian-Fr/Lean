module

public import TopComb.TransformationGroups.MaximalTori
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Maximal tori of closed subgroups

Facts on maximal tori of closed subgroups of a compact Lie group `G` used in the reduction to
finite principal isotropy groups (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Section IV.5). The Lie group `G` is a compact group with
`TopologicalGroup.IsFiniteDimRealLieGroup G`; tori are TauCeti's `TauCeti.Lie.IsTorus` (compact,
connected, commutative subgroups).

* `IsMaximalTorusOf K T`: `T` is a maximal torus of the subgroup `K`, that is, `T ≤ K` and `T`,
  viewed in `K`, is a maximal torus of `K` (`TauCeti.Lie.IsMaximalTorus`); equivalently
  (`isMaximalTorusOf_iff`), `T` is a torus of `G` contained in `K` and maximal among the tori of
  `G` contained in `K`;
* `IsMaximalTorusOf.exists_mem_map_conj_le`: for a closed subgroup `K`, every torus of `K` is
  conjugate by an element of `K` into a given maximal torus of `K`;
* `IsMaximalTorusOf.exists_mem_mul_mem_normalizer`: if `T` is a maximal torus of the closed
  subgroup `K` and `g⁻¹ T g ⊆ K`, then `g k` normalizes `T` for some `k ∈ K`. Hence the normalizer
  `N(T)` is transitive on the fixed points `(G/K)^T` (`IsMaximalTorusOf.exists_normalizer_smul`),
  the remark in the proof of Theorem IV.5.2 of the book;
* `IsMaximalTorusOf.of_map_conj`: a torus of `K` conjugate in `G` to a maximal torus of `K` is a
  maximal torus of `K`;
* `isMaximalTorus_and_normalizer_le_of_fixedPoints`: if `T` is a maximal torus of `H` and the
  coset `H` is the only fixed point of `T` on `G/H`, then `T` is a maximal torus of `G` and
  `N(T) ⊆ H`.
-/

@[expose] public section

open Set MulAction TauCeti.Lie

open scoped Manifold ContDiff

namespace TopComb

section Definition

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Maximal torus of a subgroup.** `T` is a maximal torus of the subgroup `K` of `G`: `T ≤ K`
and `T`, viewed as a subgroup of `K`, is a maximal torus of `K`. -/
def IsMaximalTorusOf (K T : Subgroup G) : Prop :=
  T ≤ K ∧ IsMaximalTorus (T.subgroupOf K)

variable {K T : Subgroup G}

theorem IsMaximalTorusOf.le (h : IsMaximalTorusOf K T) : T ≤ K :=
  h.1

/-- A maximal torus of a subgroup is a torus of `G`. -/
theorem IsMaximalTorusOf.isTorus (h : IsMaximalTorusOf K T) : IsTorus T := by
  have := h.2.isTorus.map K.subtype continuous_subtype_val
  rwa [Subgroup.map_subgroupOf_eq_of_le h.1] at this

/-- A maximal torus of `K` is maximal among the tori of `G` contained in `K`. -/
theorem IsMaximalTorusOf.eq_of_le (h : IsMaximalTorusOf K T) {S : Subgroup G} (hS : IsTorus S)
    (hTS : T ≤ S) (hSK : S ≤ K) : S = T := by
  have hle : T.subgroupOf K ≤ S.subgroupOf K := fun k hk => hTS hk
  have := h.2.eq_of_le (hS.subgroupOf hSK) hle
  rw [← Subgroup.map_subgroupOf_eq_of_le hSK, ← this, Subgroup.map_subgroupOf_eq_of_le h.1]

/-- A torus of `G` contained in `K` and maximal among the tori of `G` contained in `K` is a
maximal torus of `K`. -/
theorem isMaximalTorusOf_of_forall (hT : IsTorus T) (hTK : T ≤ K)
    (h : ∀ S : Subgroup G, IsTorus S → T ≤ S → S ≤ K → S = T) : IsMaximalTorusOf K T := by
  refine ⟨hTK, isMaximalTorus_iff.2 ⟨hT.subgroupOf hTK, fun S hS hle => ?_⟩⟩
  have hTS : T ≤ S.map K.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hTK]
    exact Subgroup.map_mono hle
  have heq := h _ (hS.map K.subtype continuous_subtype_val) hTS (Subgroup.map_subtype_le S)
  intro s hs
  rw [Subgroup.mem_subgroupOf, ← heq]
  exact ⟨s, hs, rfl⟩

/-- **Maximal tori of a subgroup**, characterized in `G`: `T` is a maximal torus of `K` iff it is
a torus of `G` contained in `K` and maximal among the tori of `G` contained in `K`. -/
theorem isMaximalTorusOf_iff :
    IsMaximalTorusOf K T ↔
      IsTorus T ∧ T ≤ K ∧ ∀ S : Subgroup G, IsTorus S → T ≤ S → S ≤ K → S = T :=
  ⟨fun h => ⟨h.isTorus, h.1, fun _ hS hTS hSK => h.eq_of_le hS hTS hSK⟩,
    fun ⟨hT, hTK, h⟩ => isMaximalTorusOf_of_forall hT hTK h⟩

/-- The conjugation `x ↦ g x g⁻¹` is continuous. -/
theorem continuous_conj_toMonoidHom [IsTopologicalGroup G] (g : G) :
    Continuous ((MulAut.conj g).toMonoidHom : G → G) :=
  IsTopologicalGroup.continuous_conj g

/-- A conjugate of a maximal torus of `K` is a maximal torus of the conjugate of `K`. -/
theorem IsMaximalTorusOf.map_conj [IsTopologicalGroup G] (h : IsMaximalTorusOf K T) (g : G) :
    IsMaximalTorusOf (K.map (MulAut.conj g).toMonoidHom) (T.map (MulAut.conj g).toMonoidHom) := by
  refine isMaximalTorusOf_of_forall (h.isTorus.map _ (continuous_conj_toMonoidHom g))
    (Subgroup.map_mono h.1) fun S hS hTS hSK => ?_
  have hback : ∀ L : Subgroup G,
      (L.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = L := fun L => by
    rw [map_conj_map_conj, inv_mul_cancel, map_conj_one]
  have h1 := h.eq_of_le (hS.map _ (continuous_conj_toMonoidHom g⁻¹))
    (by simpa only [hback] using Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hTS)
    (by simpa only [hback] using Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hSK)
  rw [← h1, map_conj_map_conj, mul_inv_cancel, map_conj_one]

omit [TopologicalSpace G] in
/-- An element of a subgroup normalizes it. -/
theorem map_conj_eq_self_of_mem {g : G} (hg : g ∈ K) : K.map (MulAut.conj g).toMonoidHom = K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg)
  · intro hx
    refine ⟨g⁻¹ * x * g, K.mul_mem (K.mul_mem (K.inv_mem hg) hx) hg, ?_⟩
    simp [mul_assoc]

omit [TopologicalSpace G] in
/-- If `T.map (conj c) = T`, then `c` normalizes `T`. -/
theorem mem_normalizer_of_map_conj_eq {c : G} (hc : T.map (MulAut.conj c).toMonoidHom = T) :
    c ∈ Subgroup.normalizer (T : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    rw [← hc]
    exact ⟨t, ht, rfl⟩
  · intro ht
    rw [← hc] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := by
      simpa using hst
    exact this ▸ hs

omit [TopologicalSpace G] in
/-- An element normalizing `T` conjugates `T` onto itself. -/
theorem map_conj_eq_of_mem_normalizer {c : G} (hc : c ∈ Subgroup.normalizer (T : Set G)) :
    T.map (MulAut.conj c).toMonoidHom = T := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 hc s).1 hs
  · intro ht
    refine ⟨c⁻¹ * t * c, ?_, by simp [mul_assoc]⟩
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hc) t).1 ht
    simpa using this

end Definition

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {K T : Subgroup G}

/-- **Conjugacy into a maximal torus of a closed subgroup.** Let `K` be a closed subgroup of the
compact Lie group `G` and `T` a maximal torus of `K`. Every torus `S` of `G` contained in `K` is
conjugate into `T` by an element of `K`. -/
theorem IsMaximalTorusOf.exists_mem_map_conj_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) (h : IsMaximalTorusOf K T) {S : Subgroup G} (hS : IsTorus S)
    (hSK : S ≤ K) : ∃ k ∈ K, S.map (MulAut.conj k).toMonoidHom ≤ T := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have : LieGroup (𝓡 d) ∞ K := hL
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨k, hk⟩ := h.2.exists_map_conj_le (𝓡 d) (hS.subgroupOf hSK)
  refine ⟨k, k.2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hmem : MulAut.conj k ⟨s, hSK hs⟩ ∈ T.subgroupOf K := hk ⟨⟨s, hSK hs⟩, hs, rfl⟩
  exact hmem

omit [CompactSpace G] in
/-- A maximal torus of a subgroup of a Lie group is closed. -/
theorem IsMaximalTorusOf.isClosed (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsMaximalTorusOf K T) : IsClosed (T : Set G) :=
  have := hG.t2Space
  h.isTorus.isClosed

/-- **Normalizing a maximal torus within a coset.** Let `T` be a maximal torus of the closed
subgroup `K` of the compact Lie group `G`, and let `g⁻¹ T g ⊆ K`. Then `g k` normalizes `T` for
some `k ∈ K`. -/
theorem IsMaximalTorusOf.exists_mem_mul_mem_normalizer
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hK : IsClosed (K : Set G))
    (h : IsMaximalTorusOf K T) {g : G} (hg : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ K) :
    ∃ k ∈ K, g * k ∈ Subgroup.normalizer (T : Set G) := by
  have := hG.isTopologicalGroup
  obtain ⟨k, hk, hkT⟩ := h.exists_mem_map_conj_le hG hK
    (h.isTorus.map _ (continuous_conj_toMonoidHom g⁻¹)) hg
  rw [map_conj_map_conj] at hkT
  have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj (h.isClosed hG) _) hkT rfl
  have hn := mem_normalizer_of_map_conj_eq heq.symm
  refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
  simpa [mul_inv_rev] using Subgroup.inv_mem _ hn

/-- **The normalizer is transitive on `(G/K)^T`.** If `T` is a maximal torus of the closed
subgroup `K` of the compact Lie group `G`, every coset `gK` fixed by `T` is `n K` for some `n` in
the normalizer `N(T)` (Bredon, *Introduction to Compact Transformation Groups*, proof of
Theorem IV.5.2, p. 191). -/
theorem IsMaximalTorusOf.exists_normalizer_smul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) (h : IsMaximalTorusOf K T) {g : G}
    (hg : ∀ t ∈ T, t • (g : G ⧸ K) = g) :
    ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g := by
  have hle : T.map (MulAut.conj g⁻¹).toMonoidHom ≤ K := by
    rintro _ ⟨t, ht, rfl⟩
    have := hg t⁻¹ (T.inv_mem ht)
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq] at this
    simpa [mul_assoc] using this
  obtain ⟨k, hk, hn⟩ := h.exists_mem_mul_mem_normalizer hG hK hle
  refine ⟨g * k, hn, ?_⟩
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using hk

/-- **Maximality is invariant under conjugacy in `G`.** Let `S` be a maximal torus of the closed
subgroup `K` of the compact Lie group `G`, and let `T ≤ K` be a torus conjugate to `S` in `G`.
Then `T` is a maximal torus of `K`. -/
theorem IsMaximalTorusOf.of_map_conj (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) {S : Subgroup G} (hS : IsMaximalTorusOf K S) (hT : IsTorus T)
    (hTK : T ≤ K) {c : G} (hc : T.map (MulAut.conj c).toMonoidHom = S) :
    IsMaximalTorusOf K T := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  refine isMaximalTorusOf_of_forall hT hTK fun S' hS' hTS' hS'K => ?_
  obtain ⟨k, -, hk⟩ := hS.exists_mem_map_conj_le hG hK hS' hS'K
  -- `c⁻¹ k S' k⁻¹ c ⊆ T ⊆ S'`, so this conjugate of `S'` is `S'`, and `T = S'`.
  have hle : S'.map (MulAut.conj (c⁻¹ * k)).toMonoidHom ≤ T := by
    rw [← map_conj_map_conj]
    calc (S'.map (MulAut.conj k).toMonoidHom).map (MulAut.conj c⁻¹).toMonoidHom
        ≤ S.map (MulAut.conj c⁻¹).toMonoidHom := Subgroup.map_mono hk
      _ = T := by rw [← hc, map_conj_map_conj, inv_mul_cancel, map_conj_one]
  have heq := eq_of_le_of_map_conj_eq (isClosed_map_conj hS'.isClosed _) (hle.trans hTS') rfl
  exact le_antisymm (heq ▸ hle) hTS'

end Lie

section FixedCosets

variable {G : Type*} [Group G]

/-- A commutative subgroup `S` containing `T` normalizes `T`. -/
theorem le_normalizer_of_isMulCommutative {S T : Subgroup G} (hS : IsMulCommutative S)
    (hTS : T ≤ S) : S ≤ Subgroup.normalizer (T : Set G) := by
  have hc : ∀ s ∈ S, ∀ u ∈ T, s * u * s⁻¹ = u := fun s hs u hu => by
    have := congrArg Subtype.val (hS.is_comm.comm (⟨s, hs⟩ : S) ⟨u, hTS hu⟩)
    simp only [Subgroup.coe_mul] at this
    rw [this, mul_inv_cancel_right]
  intro s hs
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    rwa [hc s hs t ht]
  · intro ht
    have h1 := hc s⁻¹ (S.inv_mem hs) _ ht
    have h3 : t = s * t * s⁻¹ := by
      calc t = s⁻¹ * (s * t * s⁻¹) * s⁻¹⁻¹ := by group
        _ = _ := h1
    rw [h3]
    exact ht

/-- **A torus fixing only the base point of `G/H`** (the Lie-theoretic part of the last step
of the proof of Theorem IV.5.2 in Bredon, *Introduction to Compact Transformation Groups*,
p. 192). Let `T` be a maximal torus of the subgroup `H` of `G` such that the coset `H` is the only
fixed point of `T` on `G/H`. Then `T` is a maximal torus of `G`, and the normalizer `N(T)` is
contained in `H`: every `n ∈ N(T)` gives a fixed point `nH`, and a torus containing `T`
normalizes `T`. -/
theorem isMaximalTorus_and_normalizer_le_of_fixedPoints [TopologicalSpace G] {H T : Subgroup G}
    (hT : IsMaximalTorusOf H T)
    (h : ∀ x : G ⧸ H, (∀ t ∈ T, t • x = x) → x = ((1 : G) : G ⧸ H)) :
    IsMaximalTorus T ∧ Subgroup.normalizer (T : Set G) ≤ H := by
  have hN : Subgroup.normalizer (T : Set G) ≤ H := by
    intro n hn
    have hfix : ∀ t ∈ T, t • (n : G ⧸ H) = n := by
      intro t ht
      rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
      have : n⁻¹ * t⁻¹ * n⁻¹⁻¹ ∈ T :=
        (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hn) t⁻¹).1 (T.inv_mem ht)
      have h' : (t * n)⁻¹ * n = n⁻¹ * t⁻¹ * n⁻¹⁻¹ := by group
      rw [smul_eq_mul, h']
      exact hT.le this
    have := QuotientGroup.eq.1 (h _ hfix)
    simpa using this
  refine ⟨isMaximalTorus_iff.2 ⟨hT.isTorus, fun S hS hTS => ?_⟩, hN⟩
  exact (hT.eq_of_le hS hTS ((le_normalizer_of_isMulCommutative hS.isMulCommutative hTS).trans
    hN)).le

end FixedCosets

end TopComb
