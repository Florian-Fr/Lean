module

public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# Closed relations between closed subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.3, Exercise (3.8) 5 (p. 251).
Let `G` be a compact Hausdorff group and `S(G)` the space of closed subgroups (`SubgroupSpace G`).
Several relations between closed subgroups are preserved by limits; they are closed subsets of
`S(G) × S(G)`:

* `SubgroupSpace.instOrderClosedTopology`: `H ⊆ K`;
* `SubgroupSpace.isClosed_setOf_mem`: `x ∈ H`, as a subset of `G × S(G)`;
* `SubgroupSpace.isClosed_setOf_le_normalizer`: `K` is normalized by `H`;
* `SubgroupSpace.isClosed_setOf_commutator_le`: `[H, H] ⊆ K`;
* `SubgroupSpace.isClosed_setOf_subset_mul`: `H ⊆ C K`, for a fixed compact subset `C` of `G`.
-/

@[expose] public section

open Set Topology Filter Pointwise TopologicalSpace

namespace TopComb

namespace SubgroupSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- **The inclusion relation of closed subgroups is closed** in `S(G) × S(G)`. -/
instance instOrderClosedTopology : OrderClosedTopology (SubgroupSpace G) where
  isClosed_le' := isClosed_le (α := NonemptyCompacts G)
    (continuous_toNonemptyCompacts.comp continuous_fst)
    (continuous_toNonemptyCompacts.comp continuous_snd)

/-- The set of the pairs `(x, H)` with `x ∈ H` is closed in `G × S(G)`. -/
theorem isClosed_setOf_mem : IsClosed {q : G × SubgroupSpace G | q.1 ∈ q.2} := by
  have h : IsClosed {q : G × SubgroupSpace G | ({q.1} : NonemptyCompacts G) ≤
      q.2.toNonemptyCompacts} :=
    isClosed_le (NonemptyCompacts.continuous_singleton.comp continuous_fst)
      (continuous_toNonemptyCompacts.comp continuous_snd)
  convert h using 1
  ext q
  exact (singleton_subset_iff (s := (q.2 : Set G))).symm

/-- Let `f` be a continuous function of two variables on `G`. The set of the pairs `(K, H)` of
closed subgroups with `f(x, y) ∈ K` for `x ∈ H` and `y ∈ K` is closed. -/
theorem isClosed_setOf_forall_mem {f : G × G → G} (hf : Continuous f) :
    IsClosed {q : SubgroupSpace G × SubgroupSpace G |
      ∀ x ∈ q.2, ∀ y ∈ q.1, f (x, y) ∈ q.1} := by
  let D : SubgroupSpace G × SubgroupSpace G → NonemptyCompacts G := fun q =>
    (q.2.toNonemptyCompacts ×ˢ q.1.toNonemptyCompacts).map f hf
  have hD : Continuous D := hf.nonemptyCompacts_map.comp (NonemptyCompacts.continuous_prod.comp
    ((continuous_toNonemptyCompacts.comp continuous_snd).prodMk
      (continuous_toNonemptyCompacts.comp continuous_fst)))
  convert isClosed_le hD (continuous_toNonemptyCompacts.comp continuous_fst) using 1
  ext q
  constructor
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact h x hx y hy
  · exact fun h x hx y hy => h ⟨(x, y), ⟨hx, hy⟩, rfl⟩

omit [CompactSpace G] [T2Space G] in
/-- `H` normalizes `K` if and only if `x y x⁻¹ ∈ K` for all `x ∈ H` and `y ∈ K`. -/
theorem le_normalizer_iff {H K : SubgroupSpace G} :
    H.toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G) ↔
      ∀ x ∈ H, ∀ y ∈ K, x * y * x⁻¹ ∈ K := by
  constructor
  · exact fun h x hx y hy => (Subgroup.mem_normalizer_iff.1 (h hx) y).1 hy
  · refine fun h x hx => Subgroup.mem_normalizer_iff.2 fun y => ⟨h x hx y, fun hy => ?_⟩
    have h1 := h x⁻¹ (inv_mem hx) _ hy
    rwa [inv_inv, mul_assoc x, inv_mul_cancel_left, inv_mul_cancel_right] at h1

variable [IsTopologicalGroup G]

/-- **Limits of normal subgroups** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 5
(p. 251)): the set of the pairs `(K, H)` of closed subgroups such that `H` normalizes `K` is closed
in `S(G) × S(G)`. -/
theorem isClosed_setOf_le_normalizer :
    IsClosed {q : SubgroupSpace G × SubgroupSpace G |
      q.2.toSubgroup ≤ Subgroup.normalizer (q.1.toSubgroup : Set G)} := by
  simp only [le_normalizer_iff]
  exact isClosed_setOf_forall_mem (f := fun p => p.1 * p.2 * p.1⁻¹) (by fun_prop)

/-- The set of the pairs `(K, H)` of closed subgroups with `[H, H] ⊆ K` is closed in
`S(G) × S(G)`. -/
theorem isClosed_setOf_commutator_le :
    IsClosed {q : SubgroupSpace G × SubgroupSpace G |
      ⁅q.2.toSubgroup, q.2.toSubgroup⁆ ≤ q.1.toSubgroup} := by
  have hf : Continuous fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ := by fun_prop
  let D : SubgroupSpace G × SubgroupSpace G → NonemptyCompacts G := fun q =>
    (q.2.toNonemptyCompacts ×ˢ q.2.toNonemptyCompacts).map _ hf
  have h2 : Continuous fun q : SubgroupSpace G × SubgroupSpace G => q.2.toNonemptyCompacts :=
    continuous_toNonemptyCompacts.comp continuous_snd
  have hD : Continuous D :=
    hf.nonemptyCompacts_map.comp (NonemptyCompacts.continuous_prod.comp (h2.prodMk h2))
  convert isClosed_le hD (continuous_toNonemptyCompacts.comp continuous_fst) using 1
  ext q
  constructor
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact h (Subgroup.commutator_mem_commutator hx hy)
  · exact fun h => Subgroup.commutator_le.2 fun x hx y hy => h ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Let `C` be a compact subset of `G`. The set of the pairs `(K, H)` of closed subgroups with
`H ⊆ C K` is closed in `S(G) × S(G)`. -/
theorem isClosed_setOf_subset_mul {C : Set G} (hC : IsCompact C) :
    IsClosed {q : SubgroupSpace G × SubgroupSpace G | (q.2 : Set G) ⊆ C * (q.1 : Set G)} := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [show {q : SubgroupSpace G × SubgroupSpace G | (q.2 : Set G) ⊆ ∅ * (q.1 : Set G)} = ∅ from
      eq_empty_of_forall_notMem fun q hq => by simpa using hq (one_mem q.2)]
    exact isClosed_empty
  let C' : NonemptyCompacts G := ⟨⟨C, hC⟩, hne⟩
  have hf : Continuous fun p : G × G => p.1 * p.2 := by fun_prop
  let D : SubgroupSpace G × SubgroupSpace G → NonemptyCompacts G := fun q =>
    (C' ×ˢ q.1.toNonemptyCompacts).map _ hf
  have hD : Continuous D := hf.nonemptyCompacts_map.comp (NonemptyCompacts.continuous_prod.comp
    (continuous_const.prodMk (continuous_toNonemptyCompacts.comp continuous_fst)))
  convert isClosed_le (continuous_toNonemptyCompacts.comp continuous_snd) hD using 1
  ext q
  have : (D q : Set G) = C * (q.1 : Set G) := image_mul_prod
  exact iff_of_eq (congrArg (fun s => (q.2 : Set G) ⊆ s) this.symm)

end SubgroupSpace

end TopComb
