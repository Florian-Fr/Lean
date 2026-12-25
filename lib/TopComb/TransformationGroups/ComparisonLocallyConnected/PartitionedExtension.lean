module

public import TopComb.Index.EquivHopf.ConeExtension
public import TopComb.TransformationGroups.ComparisonLocallyConnected.SliceCover
public import TopComb.TransformationGroups.LocallyConnectedExtension
public import TopComb.TransformationGroups.StratumExtension

/-!
# Maps into a vector space which are translated along slices

Let a finite group `G` act on a compact metrizable space `X` and on a sphere `S(V)`, let `A` be a
closed invariant subset of `X` and `f : A → S(V)` an equivariant map. For each orbit type `(H)`
outside `A` let the points of this type form a set of dimension at most `n(H) + 1`, and let `S(V)^H`
be connected and locally connected in all dimensions below `n(H)`.

In this range `f` need not extend to an equivariant map from `X` to the ball, and not even to a
neighbourhood of `A` in `X`. It extends to an equivariant map with values in the sphere on the union
of `A` and the frontiers of the translates of suitable slices, which have smaller dimension. An
arbitrary extension of this map to a map `f₀ : X → V` is then changed on the translates `g U` of a
slice `U`, where `g` runs through representatives of the cosets of the isotropy group: there it is
replaced by `x ↦ g f₀ (g⁻¹ x)`. The result `F` is continuous, and on the translates of one slice it
is given by translation of one map. This suffices for the comparison of degrees in Theorem 2.1 of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 32.

* `TopComb.LocallyConnectedComparison.exists_equivariant_extension_union`: equivariant extension
  from `A` to `A ∪ B`.
* `TopComb.LocallyConnectedComparison.existsUnique_coset`: the partition into translates.
* `TopComb.LocallyConnectedComparison.exists_translated_map`: the change of a map on the translates
  of slices.
* `TopComb.LocallyConnectedComparison.exists_map_translated_along_slices`: the map `F`.
-/

@[expose] public section

noncomputable section

open Set Pointwise Topology TopologicalSpace MulAction Metric

namespace TopComb.LocallyConnectedComparison

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Equivariant extension from `A` to `A ∪ B`** for a finite group and a metrizable target. For
the isotropy group `H` of each point of `B ∖ A` the points of type `(H)` in `B ∖ A` form a set of
dimension at most `n(H)`, and `Y^H` is locally and globally `k`-connected for each `k < n(H)`
(Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 1.3). -/
theorem exists_equivariant_extension_union [Finite G] [MetrizableSpace X] {Y : Type*}
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    {A B : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hab : IsClosed (A ∪ B))
    (hj : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (n : OrbitType G → ℕ)
    (hd : ∀ x ∈ B \ A, HasCoveringDimLE (B ∩ (pointsOfType G (stabilizer G x) \ A) : Set X)
      (n (orbitTypeOf G x)))
    (hy : ∀ x ∈ B \ A, IsLocallyConnBelow (n (orbitTypeOf G x))
      (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (hu : ∀ g : G, ∀ a ∈ A ∪ B, g • a ∈ A ∪ B) (F : C(↥(A ∪ B), Y)),
      (∀ (g : G) (x : ↥(A ∪ B)), F ⟨g • (x : X), hu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F ⟨a, Or.inl a.2⟩ = f a := by
  have hu (g : G) (a : X) (h : a ∈ A ∪ B) : g • a ∈ A ∪ B := h.imp (hi g a) (hj g a)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  let S : SubMulAction G X := ⟨A ∪ B, fun g _ => hu g _⟩
  have hs : IsClosedEmbedding ((↑) : S → X) := hab.isClosedEmbedding_subtypeVal
  have : MetrizableSpace S := hs.isEmbedding.metrizableSpace
  have : ContinuousConstSMul G S := ⟨fun g => Continuous.subtype_mk
    ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have : ContinuousSMul G S :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : Finite (OrbitType G) := by
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    exact Finite.of_surjective _ orbitType_mk_surjective
  have hst (x : S) : stabilizer G x = stabilizer G (x : X) := by
    ext g
    simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
  have hty (x : S) : orbitTypeOf G x = orbitTypeOf G (x : X) := congrArg OrbitType.mk (hst x)
  let D : Set S := ((↑) : S → X) ⁻¹' A
  have hiD (g : G) (a : S) (h : a ∈ D) : g • a ∈ D := hi g a h
  have hx (x : S) (h : x ∉ D) : (x : X) ∈ B \ A := ⟨x.2.resolve_left h, h⟩
  let p : C(D, A) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  obtain ⟨F, hF, hFa⟩ := exists_equivariant_extension_of_isLocallyConnBelow
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) (ha.preimage hs.continuous)
    hiD (toFinite _) (fun H ⟨x, h, hH⟩ => by
      subst hH
      refine ⟨n (orbitTypeOf G (x : X)), hasCoveringDimLE_orbit_image
        (S := pointsOfType G (stabilizer G x) \ D)
        (fun g y h => ⟨smul_mem_pointsOfType g h.1,
          fun hk => h.2 (by simpa using hiD g⁻¹ _ hk)⟩) sdiff_subset ?_, ?_⟩
      · rw [hst]
        refine ((hs.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ ?_).hasCoveringDimLE
          (hd x (hx x h))
        intro y
        exact ⟨(hx y.1 y.2.2).1, (hty y.1).symm.trans y.2.1, y.2.2⟩
      · rw [hst]
        exact hy x (hx x h)) (f.comp p) (fun g a => hf g (p a))
  exact ⟨hu, F, hF, fun a => hFa ⟨⟨a, Or.inl a.2⟩, a.2⟩⟩

section Translate

variable {ι : Type*} (H : ι → Subgroup G) (Q : ι → Set X)
  (hinv : ∀ i, ∀ g ∈ H i, ∀ x ∈ Q i, g • x ∈ Q i)
  (hdis : ∀ i j (g : G) x, x ∈ Q i → g • x ∈ Q j → i = j ∧ g ∈ H i)

include hinv hdis

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- A point in a translate of one of the sets `Q i` determines the index `i` and the coset. -/
theorem existsUnique_coset {x : X} (hx : ∃ i, ∃ g : G, g • x ∈ Q i) :
    ∃! b : Σ i, G ⧸ H i, b.2.out⁻¹ • x ∈ Q b.1 := by
  obtain ⟨i, g, hg⟩ := hx
  have hm : (↑g⁻¹ : G ⧸ H i).out⁻¹ * g⁻¹ ∈ H i :=
    QuotientGroup.eq.mp (Quotient.out_eq (↑g⁻¹ : G ⧸ H i))
  refine ⟨⟨i, ↑g⁻¹⟩, ?_, ?_⟩
  · have h := hinv i _ hm _ hg
    rwa [mul_smul, inv_smul_smul] at h
  · rintro ⟨j, q⟩ (h : q.out⁻¹ • x ∈ Q j)
    obtain ⟨rfl, hq⟩ := hdis j i (g * q.out) _ h (by rwa [mul_smul, smul_inv_smul])
    have : q = ↑g⁻¹ := by
      rw [← Quotient.out_eq q]
      refine QuotientGroup.eq.mpr ?_
      rw [← mul_inv_rev]
      exact inv_mem hq
    rw [this]

/-- **Translation along slices.** Let `f₀ : X → V` be a map which is equivariant on the closed set
`S` for maps `L g` of `V`, and let the complement of `S` be covered by the pairwise disjoint
translates of open sets `Q i`, indexed by the cosets of `H i`. There is a map `F` which agrees with
`f₀` on `S` and is given by `F (g x) = L g (f₀ x)` for `x ∈ Q i` and the chosen representative `g`
of each coset of `H i`. No equivariance of `f₀` on `Q i` under `H i` is assumed. -/
theorem exists_translated_map [Finite G] {V : Type*} [TopologicalSpace V] (L : G → C(V, V))
    (f₀ : C(X, V)) {S : Set X} (hS : IsClosed S)
    (h : ∀ x ∈ S, ∀ g : G, L g (f₀ (g⁻¹ • x)) = f₀ x) (hQ : ∀ i, IsOpen (Q i))
    (hcov : ∀ x ∉ S, ∃ i, ∃ g : G, g • x ∈ Q i) :
    ∃ F : C(X, V), (∀ x ∈ S, F x = f₀ x) ∧
      ∀ i (q : G ⧸ H i), ∀ x ∈ Q i, F (q.out • x) = L q.out (f₀ x) := by
  classical
  let r (x : X) : G := if hx : x ∉ S then
    (existsUnique_coset H Q hinv hdis (hcov x hx)).choose.2.out else 1
  let F (x : X) : V := L (r x) (f₀ ((r x)⁻¹ • x))
  have hr {x : X} (hx : x ∉ S) (b : Σ i, G ⧸ H i) (hb : b.2.out⁻¹ • x ∈ Q b.1) :
      r x = b.2.out := by
    have hu := existsUnique_coset H Q hinv hdis (hcov x hx)
    have he : hu.choose = b := (hu.unique hb hu.choose_spec.1).symm
    simp only [r, dite_eq_left hx]
    exact congrArg (fun b : Σ i, G ⧸ H i => b.2.out) he
  have hc (g : G) : Continuous fun x => L g (f₀ (g⁻¹ • x)) :=
    (L g).continuous.comp (f₀.continuous.comp (continuous_const_smul g⁻¹))
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ S
    · -- all maps `x ↦ L g (f₀ (g⁻¹ x))` agree with `f₀` at `x`
      refine continuousAt_def.mpr fun W hW => ?_
      have hm : ∀ᶠ y in 𝓝 x, ∀ g : G, L g (f₀ (g⁻¹ • y)) ∈ W :=
        Filter.eventually_all.mpr fun g => (hc g).continuousAt.preimage_mem_nhds
          (by rwa [h x hx, show f₀ x = F x from (h x hx _).symm])
      exact hm.mono fun y hy => hy _
    · obtain ⟨b, hb, -⟩ := existsUnique_coset H Q hinv hdis (hcov x hx)
      refine ((hc b.2.out).continuousAt (x := x)).congr ?_
      filter_upwards [hS.isOpen_compl.mem_nhds hx,
        ((hQ b.1).preimage (continuous_const_smul b.2.out⁻¹)).mem_nhds hb] with y hy hyb
      change _ = L (r y) _
      rw [hr hy b hyb]
  refine ⟨⟨F, hF⟩, fun x hx => h x hx _, fun i q x hx => ?_⟩
  by_cases hq : q.out • x ∈ S
  · change L _ _ = _
    rw [h _ hq, ← h _ hq q.out, inv_smul_smul]
  · change L (r _) _ = _
    rw [hr hq ⟨i, q⟩ (by simpa using hx), inv_smul_smul]

end Translate

/-- **A map into a vector space which is translated along slices.** Let a finite group `G` act on a
compact metrizable space `X` and on the sphere `S(V)`. Let `A` be a closed invariant set, and for
each orbit type `(H)` outside `A` let the points of this type outside `A` form a set of dimension at
most `n(H) + 1`, and let `S(V)^H` be locally and globally `k`-connected for each `k < n(H)`. For an
equivariant map `f : A → S(V)` there are maps `F, f₀ : X → V` extending `f` and finitely many
pairwise disjoint families of translates `g Q i` of open sets, indexed by the cosets of the isotropy
groups of points outside `A`, which cover the zeros of `F`, and such that `F (g x) = g f₀ (x)` for
`x ∈ Q i` and the chosen representative `g` of each coset. Here `G` acts on `V` by the radial
extension of its action on the sphere. -/
theorem exists_map_translated_along_slices [Finite G] [MetrizableSpace X] [CompactSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (n : OrbitType G → ℕ) {A : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hd : ∀ x ∉ A, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ A : Set X)
      (n (orbitTypeOf G x) + 1))
    (hy : ∀ x ∉ A, IsLocallyConnBelow (n (orbitTypeOf G x))
      (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
      IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (f : C(A, sphere (0 : V) 1)) (he : ∀ (g : G) (a : A), f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (F f₀ : C(X, V)) (k : ℕ) (a : Fin k → X) (Q : Fin k → Set X),
      (∀ x : A, F x = (f x : V)) ∧ (∀ x : A, f₀ x = (f x : V)) ∧
      (∀ i, a i ∉ A) ∧ (∀ i, IsOpen (Q i)) ∧
      (∀ i (q : G ⧸ stabilizer G (a i)), ∀ x ∈ Q i,
        F (q.out • x) = EquivHopf.radialHomeomorph (Homeomorph.smul q.out) (f₀ x)) ∧
      ∀ x, F x = 0 → ∃! b : Σ i, G ⧸ stabilizer G (a i), b.2.out⁻¹ • x ∈ Q b.1 := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  obtain ⟨ι, _, a, U, haA, hU, hcov, hst, hun, hS, hiB, hdB⟩ :=
    exists_countable_cover_small_frontier ha hi n hd
  let B := ⋃ i, (univ : Set G) • frontier (U i)
  obtain ⟨hiS, s, hsG, hsf⟩ := exists_equivariant_extension_union ha hi (B := B) hS hiB n
    (fun x hx => hdB x hx.2) (fun x hx => hy x hx.2) f he
  -- an extension to `V` without equivariance
  have : TietzeExtension V := .of_tvs ℝ
  obtain ⟨f₀, hf₀⟩ := ContinuousMap.exists_restrict_eq hS
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(sphere (0 : V) 1, V)).comp s)
  have hf₀' (x : ↥(A ∪ B)) : f₀ x = (s x : V) := DFunLike.congr_fun hf₀ x
  -- the slices without the closures of the translates of the earlier slices
  let _ := Encodable.ofCountable ι
  let e : ι → ℕ := Encodable.encode
  have hfin (i : ι) : {j | e j < e i}.Finite :=
    (finite_Iio (e i)).preimage Encodable.encode_injective.injOn
  let C (i : ι) := ⋃ j ∈ {j | e j < e i}, (univ : Set G) • closure (U j)
  have hC (i) : IsClosed (C i) :=
    (hfin i).isClosed_biUnion fun _ _ => isClosed_univ_smul_of_compactSpace isClosed_closure
  have hCi (i) (g : G) (x : X) (hx : x ∈ C i) : g • x ∈ C i := by
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, hj, (saturation G (closure (U j))).smul_mem g h⟩
  let Q (i : ι) := U i \ C i
  have hQ (i) : IsOpen (Q i) := (hU i).sdiff (hC i)
  have hQC {i j : ι} (hij : e i < e j) (g : G) {x : X} (hx : x ∈ Q i) (h : g • x ∈ Q j) :
      False := h.2 (mem_iUnion₂.mpr ⟨i, hij, g, mem_univ _, x, subset_closure hx.1, rfl⟩)
  have hinv (i) (g : G) (hg : g ∈ stabilizer G (a i)) (x : X) (hx : x ∈ Q i) : g • x ∈ Q i :=
    ⟨hst i g hg x hx.1, fun h => hx.2 (by simpa using hCi i g⁻¹ _ h)⟩
  have hdis (i j : ι) (g : G) (x : X) (hx : x ∈ Q i) (h : g • x ∈ Q j) :
      i = j ∧ g ∈ stabilizer G (a i) := by
    rcases lt_trichotomy (e i) (e j) with hij | hij | hij
    · exact (hQC hij g hx h).elim
    · obtain rfl := Encodable.encode_injective hij
      exact ⟨rfl, hun i g x hx.1 h.1⟩
    · exact (hQC hij g⁻¹ h (by simpa using hx)).elim
  have hcQ (x : X) (hx : x ∉ A ∪ B) : ∃ i, ∃ g : G, g • x ∈ Q i := by
    have hex : ∃ m, ∃ i, e i = m ∧ ∃ g : G, g • x ∈ U i := by
      obtain ⟨i, g, -, y, hy, rfl⟩ := mem_iUnion.mp (hcov fun h => hx (Or.inl h))
      exact ⟨_, i, rfl, g⁻¹, by simpa using hy⟩
    obtain ⟨i, hi', g, hg⟩ := Nat.find_spec hex
    refine ⟨i, g, hg, fun h => ?_⟩
    have h := hCi i g⁻¹ _ h
    rw [inv_smul_smul] at h
    obtain ⟨j, hj, k, -, y, hy, rfl⟩ := mem_iUnion₂.mp h
    have hj' : e j < Nat.find hex := hi' ▸ hj
    by_cases hyU : y ∈ U j
    · exact Nat.find_min hex hj' ⟨j, rfl, k⁻¹, by simpa using hyU⟩
    · exact hx (Or.inr (mem_iUnion.mpr ⟨j, k, mem_univ _, y,
        ⟨hy, fun h => hyU (interior_subset h)⟩, rfl⟩))
  let l (g : G) : V ≃ₜ V := EquivHopf.radialHomeomorph (Homeomorph.smul g)
  let L (g : G) : C(V, V) := l g
  have hL (x : X) (hx : x ∈ A ∪ B) (g : G) : L g (f₀ (g⁻¹ • x)) = f₀ x := by
    have h1 := EquivHopf.radialHomeomorph_smul (Homeomorph.smul g) zero_le_one
      (s ⟨g⁻¹ • x, hiS _ _ hx⟩)
    rw [one_smul, one_smul] at h1
    change EquivHopf.radialHomeomorph (Homeomorph.smul g) (f₀ (g⁻¹ • x)) = f₀ x
    rw [hf₀' ⟨g⁻¹ • x, hiS _ _ hx⟩, h1, hsG g⁻¹ ⟨x, hx⟩, hf₀' ⟨x, hx⟩]
    exact congrArg Subtype.val (smul_inv_smul g _)
  obtain ⟨F, hFS, hFQ⟩ := exists_translated_map (fun i => stabilizer G (a i)) Q hinv hdis L f₀ hS
    hL hQ hcQ
  have hnz (x : X) (hx : F x = 0) : x ∉ A ∪ B := fun h => by
    have h1 := mem_sphere_zero_iff_norm.mp (s ⟨x, h⟩).2
    rw [← hf₀' ⟨x, h⟩, ← hFS x h, hx, norm_zero] at h1
    exact zero_ne_one h1
  -- finitely many translates contain all zeros
  obtain ⟨t, ht⟩ := (isClosed_singleton.preimage F.continuous : IsClosed (F ⁻¹' {0})).isCompact
    |>.elim_finite_subcover (fun i => (univ : Set G) • Q i) (fun i => (hQ i).smul_left)
    fun x hx => by
      obtain ⟨i, g, hg⟩ := hcQ x (hnz x hx)
      exact mem_iUnion.mpr ⟨i, g⁻¹, mem_univ _, _, hg, inv_smul_smul g x⟩
  let c := (Fintype.equivFin t).symm
  have hsA (x : A) : f₀ x = (f x : V) :=
    (hf₀' ⟨x, Or.inl x.2⟩).trans (congrArg Subtype.val (hsf x))
  refine ⟨F, f₀, _, fun i => a (c i), fun i => Q (c i), fun x => (hFS x (Or.inl x.2)).trans (hsA x),
    hsA, fun i => haA _, fun i => hQ _, fun i q x hx => hFQ _ q x hx, fun x hx => ?_⟩
  refine existsUnique_coset (fun i => stabilizer G (a (c i))) (fun i => Q (c i)) (fun i => hinv _)
    (fun i j g y h h' => ?_) ?_
  · obtain ⟨h1, h2⟩ := hdis _ _ g y h h'
    exact ⟨c.injective (Subtype.ext h1), h2⟩
  · obtain ⟨i, hi', g, -, y, hy, rfl⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨c.symm ⟨i, hi'⟩, g⁻¹, by simpa using hy⟩

end TopComb.LocallyConnectedComparison
