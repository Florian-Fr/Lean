module

public import TopComb.EquivariantRetracts.StrataExtension.FiniteWeylSteps
public import TopComb.GCW.HopfTheoremLie.WeylPair

/-!
# Gluing and extension over one orbit type, relative to a closed invariant subspace

Let `M` be a `G`-space for a compact group `G`, `K` a subgroup and `B` a closed invariant subspace
such that all points of `M^K ∖ B` have isotropy group `K`. A `G`-map on `B` and a `WK`-map on `M^K`
which agree on `B ∩ M^K` have a common extension to `B ∪ G M^K`; this is the extension theorem
I(7.4) in T. tom Dieck, *Transformation Groups*. In the library file on `G`-complexes the subspace
`B` is given by a family of subgroups; here it is arbitrary, for example the union of `S^U` and the
points of certain orbit types in a representation sphere `S^V`.

* `TopComb.exists_glue_fixedPoints_of_isClosed`: gluing of maps, with parameters.
* `TopComb.HomotopyExtends.of_fixedPoints`: the extension of an equivariant homotopy over the points
  of the orbit type of `G/K` is reduced to the extension of a `WK`-homotopy on `M^K`.
* `TopComb.IsGENR.withTypesIn_induction`: induction over the orbit types, for the subspaces of a
  `G`-ENR which consist of the points of `A` and the points with orbit type in an upper set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

local notation "I" => unitInterval

section Glue

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] {H : Subgroup G}

/-- The union of an invariant subspace `B` with the points of the orbit type of `G/H`, if all points
of `X^H` outside `B` have isotropy group `H`. -/
theorem mem_or_orbitTypeOf_eq_iff {B : SubMulAction G X}
    (hBH : ∀ x ∈ fixedPoints H X, x ∉ B → stabilizer G x = H) (x : X) :
    (x ∈ B ∨ orbitTypeOf G x = OrbitType.mk H) ↔ x ∈ B ∨ ∃ g : G, g⁻¹ • x ∈ fixedPoints H X := by
  constructor
  · rintro (h | h)
    · exact .inl h
    · obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h
      refine .inr ⟨g⁻¹, fun l ↦ ?_⟩
      rw [inv_inv]
      have h1 : (l : G) ∈ stabilizer G (g • x) := by
        rw [stabilizer_smul_eq_stabilizer_map_conj]
        exact hg.ge l.2
      exact h1
  · rintro (h | ⟨g, hg⟩)
    · exact .inl h
    · by_cases hx : x ∈ B
      · exact .inl hx
      · refine .inr ?_
        have h1 := hBH _ hg fun h ↦ hx (by simpa using B.smul_mem g h)
        exact (orbitTypeOf_smul (G := G) g⁻¹ x).symm.trans (congrArg OrbitType.mk h1)

variable [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- **Gluing over one orbit type** (tom Dieck I(7.4)). Let `G` be a compact group and `B` a closed
invariant subspace of `X` such that all points of `X^H` outside `B` have isotropy group `H`. Let `φ`
be a `G`-map on `B` and `ψ` a `WH`-map on `X^H` which agree on `B ∩ X^H`, both with a parameter in
`T`. They have a common extension to a `G`-map on `B ∪ G X^H`. In
`TopComb.exists_glue_fixedPoints_of_compact` the subspace `B` is given by a closed family of
subgroups; here `B` is an arbitrary closed invariant subspace. -/
theorem exists_glue_fixedPoints_of_isClosed {T : Type} [TopologicalSpace T]
    {B : SubMulAction G X} (hB : IsClosed (B : Set X)) (hF : IsClosed (fixedPoints H X))
    (hBH : ∀ x ∈ fixedPoints H X, x ∉ B → stabilizer G x = H)
    (φ : T × X → Y) (hφ : ContinuousOn φ (univ ×ˢ (B : Set X)))
    (hφG : ∀ (g : G) t, ∀ x ∈ B, φ (t, g • x) = g • φ (t, x))
    (ψ : C(T × fixedPoints H X, fixedPoints H Y))
    (hψ : ∀ (w : NormalizerQuotient H) t x, ψ (t, w • x) = w • ψ (t, x))
    (hφψ : ∀ t (x : fixedPoints H X), (x : X) ∈ B → φ (t, x) = ψ (t, x)) :
    ∃ F : T × X → Y,
      ContinuousOn F (univ ×ˢ {x | x ∈ B ∨ orbitTypeOf G x = OrbitType.mk H}) ∧
      (∀ (g : G) t x, (x ∈ B ∨ orbitTypeOf G x = OrbitType.mk H) →
        F (t, g • x) = g • F (t, x)) ∧
      (∀ t, ∀ x ∈ B, F (t, x) = φ (t, x)) ∧ ∀ t (x : fixedPoints H X), F (t, x) = ψ (t, x) := by
  classical
  let F : T × X → Y := fun p ↦
    if p.2 ∈ B then φ p
    else if h : ∃ g : G, g⁻¹ • p.2 ∈ fixedPoints H X then
      h.choose • (ψ (p.1, ⟨_, h.choose_spec⟩) : Y)
    else φ p
  have hF1 : ∀ t, ∀ x ∈ B, F (t, x) = φ (t, x) := fun t x hx ↦ ite_eq_left hx
  have hBg (g : G) (x : X) : g • x ∈ B ↔ x ∈ B :=
    ⟨fun h ↦ by simpa using B.smul_mem g⁻¹ h, B.smul_mem g⟩
  have hF2 : ∀ (g : G) t (y : fixedPoints H X), F (t, g • (y : X)) = g • (ψ (t, y) : Y) := by
    intro g t y
    by_cases hy : (y : X) ∈ B
    · rw [hF1 _ _ ((hBg g _).2 hy), hφG g t _ hy, hφψ t y hy]
    · have h1 : g • (y : X) ∉ B := fun h ↦ hy ((hBg g _).1 h)
      have h2 : ∃ g' : G, g'⁻¹ • g • (y : X) ∈ fixedPoints H X :=
        ⟨g, by rw [inv_smul_smul]; exact y.2⟩
      have h3 : F (t, g • (y : X)) = h2.choose • (ψ (t, ⟨_, h2.choose_spec⟩) : Y) :=
        (ite_eq_right h1).trans (dite_eq_left h2)
      rw [h3]
      suffices h : ∀ (g' : G) (h4 : g'⁻¹ • g • (y : X) ∈ fixedPoints H X),
          g' • (ψ (t, ⟨_, h4⟩) : Y) = g • (ψ (t, y) : Y) from h _ h2.choose_spec
      intro g' h4
      have e1 := hBH _ y.2 hy
      have e2 := hBH _ h4 fun h ↦ h1 ((hBg _ _).1 h)
      have hn : g'⁻¹ * g ∈ Subgroup.normalizer (H : Set G) := by
        rw [smul_smul] at e2
        refine Subgroup.mem_normalizer_iff.2 fun h ↦ ?_
        conv_lhs => rw [← e1, mem_stabilizer_iff]
        conv_rhs => rw [← e2, mem_stabilizer_iff, ← mul_smul, inv_mul_cancel_right,
          mul_smul (g'⁻¹ * g) h, smul_left_cancel_iff]
      have h5 := congrArg Subtype.val
        (hψ ((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) t y)
      have h6 : (((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • y) =
          (⟨_, h4⟩ : fixedPoints H X) := Subtype.ext (mul_smul _ _ _)
      rw [h6] at h5
      rw [h5]
      change g' • (g'⁻¹ * g) • (ψ (t, y) : Y) = _
      rw [mul_smul, smul_inv_smul]
  have hF3 : ∀ t (x : fixedPoints H X), F (t, x) = ψ (t, x) := fun t x ↦ by
    have := hF2 1 t x
    rwa [one_smul, one_smul] at this
  refine ⟨F, ?_, ?_, hF1, hF3⟩
  · let m : G × T × fixedPoints H X → T × X := fun p ↦ (p.2.1, p.1 • (p.2.2 : X))
    have hm : IsClosedMap m := isClosedMap_smul_fixedPoints X H hF T
    have hFm : Continuous (F ∘ m) := by
      rw [show F ∘ m = fun p ↦ p.1 • (ψ p.2 : Y) from funext fun p ↦ hF2 p.1 p.2.1 p.2.2]
      fun_prop
    have hS : (univ ×ˢ {x | x ∈ B ∨ orbitTypeOf G x = OrbitType.mk H} : Set (T × X)) =
        univ ×ˢ (B : Set X) ∪ range m := by
      ext p
      refine (and_iff_right (mem_univ _)).trans ((mem_or_orbitTypeOf_eq_iff hBH p.2).trans
        (or_congr (and_iff_right (mem_univ _)).symm ⟨?_, ?_⟩))
      · rintro ⟨g, hg⟩
        exact ⟨(g, p.1, ⟨_, hg⟩), Prod.ext rfl (smul_inv_smul g p.2)⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.1, by
          change q.1⁻¹ • q.1 • (q.2.2 : X) ∈ _
          rw [inv_smul_smul]
          exact q.2.2.2⟩
    rw [hS]
    refine ContinuousOn.union_of_isClosed (hφ.congr fun p hp ↦ hF1 p.1 p.2 hp.2) ?_
      (isClosed_univ.prod hB) hm.isClosed_range
    refine (continuousOn_iff_isClosed).2 fun C hC ↦
      ⟨m '' ((F ∘ m) ⁻¹' C), hm _ (hC.preimage hFm), ?_⟩
    ext p
    constructor
    · rintro ⟨hp, q, rfl⟩
      exact ⟨⟨q, hp, rfl⟩, q, rfl⟩
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨hq, hp⟩
  · intro g t x hx
    rcases (mem_or_orbitTypeOf_eq_iff hBH x).1 hx with h | ⟨g', h⟩
    · rw [hF1 _ _ h, hF1 _ _ ((hBg g _).2 h), hφG g t x h]
    · have h1 := hF2 g' t ⟨_, h⟩
      have h2 := hF2 (g * g') t ⟨_, h⟩
      rw [mul_smul, smul_inv_smul] at h2
      rw [smul_inv_smul] at h1
      rw [h2, h1, mul_smul]

/-- **Extension of an equivariant homotopy over one orbit type.** Let `A ⊆ B'` be closed invariant
subspaces of `X` such that all points of `X^H` outside `B'` have isotropy group `H`, and let `B`
consist of `B'` and the points of the orbit type of `G/H`. An equivariant homotopy between the
restrictions of `f₀` and `f₁` which extends to `B'` extends to `B` if each `WH`-homotopy on
`B' ∩ X^H` between the restrictions of `f₀^H` and `f₁^H` extends to `X^H`. -/
theorem HomotopyExtends.of_fixedPoints {f₀ f₁ : C(X, Y)} (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) {A : SubMulAction G X} {h : C(A × I, Y)}
    {B' B : SubMulAction G X} (hAB : A ≤ B') (hB' : IsClosed (B' : Set X))
    (hF : IsClosed (fixedPoints H X)) (hBH : ∀ x ∈ fixedPoints H X, x ∉ B' → stabilizer G x = H)
    (hB : ∀ x, x ∈ B ↔ x ∈ B' ∨ orbitTypeOf G x = OrbitType.mk H)
    (hex : ∀ h' : I × fixedPoints H X → fixedPoints H Y,
      ContinuousOn h' (univ ×ˢ ((↑) ⁻¹' (B' : Set X))) →
      (∀ (w : NormalizerQuotient H) t, ∀ x ∈ ((↑) ⁻¹' (B' : Set X) : Set (fixedPoints H X)),
        h' (t, w • x) = w • h' (t, x)) →
      (∀ x ∈ ((↑) ⁻¹' (B' : Set X) : Set (fixedPoints H X)),
        h' (0, x) = GMap.fixed ⟨f₀, hf₀⟩ H x) →
      (∀ x ∈ ((↑) ⁻¹' (B' : Set X) : Set (fixedPoints H X)),
        h' (1, x) = GMap.fixed ⟨f₁, hf₁⟩ H x) →
      ∃ F : C(I × fixedPoints H X, fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = GMap.fixed ⟨f₀, hf₀⟩ H x) ∧ (∀ x, F (1, x) = GMap.fixed ⟨f₁, hf₁⟩ H x) ∧
        ∀ t, ∀ x ∈ ((↑) ⁻¹' (B' : Set X) : Set (fixedPoints H X)), F (t, x) = h' (t, x))
    (hP : HomotopyExtends f₀ f₁ h B') : HomotopyExtends f₀ f₁ h B := by
  classical
  obtain ⟨E, hEG, hE0, hE1, hEh⟩ := hP
  let φ : I × X → Y := fun p ↦ if hp : p.2 ∈ B' then E (⟨p.2, hp⟩, p.1) else f₀ p.2
  have hφ (t : I) (x : X) (hx : x ∈ B') : φ (t, x) = E (⟨x, hx⟩, t) := dite_eq_left hx
  have hφc : ContinuousOn φ (univ ×ˢ (B' : Set X)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (univ ×ˢ (B' : Set X)).domRestrict φ =
        fun p ↦ E (⟨p.1.2, p.2.2⟩, p.1.1) := funext fun p ↦ hφ p.1.1 p.1.2 p.2.2
    rw [h1]
    fun_prop
  have hφG (g : G) (t : I) (x : X) (hx : x ∈ B') : φ (t, g • x) = g • φ (t, x) := by
    rw [hφ t x hx, hφ t _ (B'.smul_mem g hx)]
    exact hEG g ⟨x, hx⟩ t
  have hfix (t : I) (x : fixedPoints H X) (hx : (x : X) ∈ B') : φ (t, x) ∈ fixedPoints H Y :=
    fun l ↦ (hφG l t x hx).symm.trans (congrArg (fun z ↦ φ (t, z)) (x.2 l))
  let h' : I × fixedPoints H X → fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ B' then ⟨φ (p.1, p.2), hfix p.1 p.2 hp⟩ else GMap.fixed ⟨f₀, hf₀⟩ H p.2
  have hv (t : I) (x : fixedPoints H X) (hx : (x : X) ∈ B') : (h' (t, x) : Y) = φ (t, x) :=
    congrArg Subtype.val (dite_eq_left hx)
  obtain ⟨F, hF', hF0, hF1, hFh⟩ := hex h' (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (hφc.comp (f := fun p : I × fixedPoints H X ↦ (p.1, (p.2 : X)))
        (by fun_prop) fun p hp ↦ hp).congr fun p hp ↦ hv p.1 p.2 hp.2) (by
      intro w t x hx
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hv t _ (B'.smul_mem (n : G) hx)).trans ?_)
      exact (hφG n t x hx).trans (congrArg _ (hv t x hx).symm))
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans ((hφ 0 x hx).trans (hE0 _))))
    fun x hx ↦ Subtype.ext ((hv 1 x hx).trans ((hφ 1 x hx).trans (hE1 _)))
  obtain ⟨K, hKc, hKG, hKh, hKF⟩ := exists_glue_fixedPoints_of_isClosed hB' hF hBH φ hφc hφG F hF'
    fun t x hx ↦ (hv t x hx).symm.trans (congrArg Subtype.val (hFh t x hx).symm)
  have hK (t : I) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
      (hfE : ∀ x, E (x, t) = f x) (hf' : ∀ x, F (t, x) = GMap.fixed ⟨f, hf⟩ H x) (x : X)
      (hx : x ∈ B) : K (t, x) = f x := by
    rcases (mem_or_orbitTypeOf_eq_iff hBH x).1 ((hB x).1 hx) with hx' | ⟨g, hg⟩
    · exact (hKh t x hx').trans ((hφ t x hx').trans (hfE _))
    · have h2 := hKG g t _ ((hB _).1 (B.smul_mem g⁻¹ hx))
      have h3 : K (t, g⁻¹ • x) = f (g⁻¹ • x) :=
        (hKF t ⟨_, hg⟩).trans (congrArg Subtype.val (hf' ⟨_, hg⟩))
      rw [h3, ← hf, smul_inv_smul] at h2
      exact h2
  refine ⟨⟨fun p ↦ K (p.2, p.1), ?_⟩, fun g x t ↦ hKG g t x ((hB x).1 x.2),
    fun x ↦ hK 0 f₀ hf₀ hE0 hF0 x x.2, fun x ↦ hK 1 f₁ hf₁ hE1 hF1 x x.2, fun a ha t ↦ ?_⟩
  · exact hKc.comp_continuous (f := fun p : B × I ↦ (p.2, (p.1 : X))) (by fun_prop)
      fun p ↦ ⟨mem_univ _, (hB _).1 p.1.2⟩
  · exact (hKh t a (hAB a.2)).trans ((hφ t a (hAB a.2)).trans (hEh a (hAB a.2) t))

end Glue

/-! ### Induction over the orbit types -/

section Induction

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [MulAction G M]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] in
/-- If all orbit types larger than `(G_x)` belong to `Φ`, the points of `M^K`, `K = G_x`, which do
not lie in `A` or have type in `Φ` have isotropy group `K`. -/
theorem stabilizer_eq_of_notMem_withTypesIn {A : SubMulAction G M} {Φ : Set (OrbitType G)}
    {K : Subgroup G} (hΦ : ∀ L, K < L → OrbitType.mk L ∈ Φ) {y : M} (hy : y ∈ fixedPoints K M)
    (hyΦ : y ∉ withTypesIn A Φ) : stabilizer G y = K := by
  by_contra h
  exact hyΦ (.inr (hΦ _ (lt_of_le_of_ne (fun k hk ↦ hy ⟨k, hk⟩) (Ne.symm h))))

/-- **Induction over the orbit types, for families.** Let `G` be a compact Lie group, `M` a `G`-ENR
and `A` a closed invariant subspace which is a `G`-ENR. For an upper set `Φ` of orbit types let
`M(Φ)` be the set of the points which lie in `A` or have type in `Φ`. Let `P` be a property which
holds for `A` and which passes from `M(Φ')` to `M(Φ' ∪ {(G_x)})`, if `x ∉ A`, `(G_x) ∉ Φ'` and `Φ'`
contains all types larger than `(G_x)`. Then `P` holds for all `M(Φ)`. In the induction step
`Φ' ∪ {(G_x)} ⊆ Φ` up to types which do not occur outside `A`. -/
theorem IsGENR.withTypesIn_induction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {A : SubMulAction G M} {P : SubMulAction G M → Prop} (base : P A)
    {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ)
    (step : ∀ (x : M) (Φ' : Set (OrbitType G)), x ∉ A → IsUpperSet Φ' → Φ' ⊆ Φ →
      orbitTypeOf G x ∈ Φ → orbitTypeOf G x ∉ Φ' → (∀ τ, orbitTypeOf G x < τ → τ ∈ Φ') →
      P (TopComb.withTypesIn A Φ') → P (TopComb.withTypesIn A (insert (orbitTypeOf G x) Φ'))) :
    P (TopComb.withTypesIn A Φ) := by
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  let T : Set (OrbitType G) := orbitTypeOf G '' (A : Set M)ᶜ
  have hT : T.Finite := (hM.finite_range_orbitTypeOf hG).subset (image_subset_range _ _)
  have key : ∀ (n : ℕ) (Ψ : Set (OrbitType G)), Ψ ⊆ Φ → IsUpperSet Ψ → (Ψ ∩ T).ncard = n →
      P (TopComb.withTypesIn A Ψ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro Ψ hΨΦ hΨ hn
    rcases (Ψ ∩ T).eq_empty_or_nonempty with h0 | h0
    · convert base using 1
      ext y
      refine ⟨fun hy ↦ hy.elim id fun hy ↦ ?_, Or.inl⟩
      by_contra hyA
      exact h0.subset ⟨hy, y, hyA, rfl⟩
    obtain ⟨_, ⟨⟨hxΨ, x, hxA, rfl⟩, hmin⟩⟩ :=
      (hT.subset (inter_subset_right (s := Ψ))).exists_minimal h0
    have heq : ∀ y, y ∉ A → orbitTypeOf G y ∈ Ψ → orbitTypeOf G y ≤ orbitTypeOf G x →
        orbitTypeOf G y = orbitTypeOf G x := fun y hyA hy hyx ↦
      orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul y) hyx
        (hmin ⟨hy, y, hyA, rfl⟩ hyx)
    let Φ' : Set (OrbitType G) := {τ ∈ Ψ | ¬ τ ≤ orbitTypeOf G x}
    have hΦ' : IsUpperSet Φ' := fun τ τ' hττ' hτ ↦
      ⟨hΨ hττ' hτ.1, fun h ↦ hτ.2 (hττ'.trans h)⟩
    have hlt : (Φ' ∩ T).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨inter_subset_inter_left _ (sep_subset _ _), fun h ↦ ?_⟩
        (hT.subset inter_subset_right)
      exact (h ⟨hxΨ, x, hxA, rfl⟩).1.2 (le_refl (orbitTypeOf G x))
    have h1 := step x Φ' hxA hΦ' ((sep_subset _ _).trans hΨΦ) (hΨΦ hxΨ)
      (fun h ↦ h.2 (le_refl (orbitTypeOf G x)))
      (fun τ hτ ↦ ⟨hΨ hτ.le hxΨ, fun h ↦ not_lt_of_ge h hτ⟩)
      (ih _ hlt Φ' ((sep_subset _ _).trans hΨΦ) hΦ' rfl)
    convert h1 using 1
    ext y
    refine ⟨?_, ?_⟩
    · rintro (hy | hy)
      · exact .inl hy
      · by_cases hyA : y ∈ A
        · exact .inl hyA
        · by_cases hle : orbitTypeOf G y ≤ orbitTypeOf G x
          · exact .inr (.inl (heq y hyA hy hle))
          · exact .inr (.inr ⟨hy, hle⟩)
    · rintro (hy | hy | hy)
      · exact .inl hy
      · exact .inr (hy ▸ hxΨ)
      · exact .inr hy.1
  exact key _ Φ subset_rfl hΦ rfl

end Induction

end TopComb
