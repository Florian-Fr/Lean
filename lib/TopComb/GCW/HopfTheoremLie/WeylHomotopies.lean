module

public import TopComb.GCW.HopfTheoremLie.TopologicalDimension

/-!
# Weyl group homotopies without obstructions

Let `X` be a `G`-complex for a compact Lie group `G`, `H` a closed subgroup and `f`, `h` two
`G`-maps `X → Y` which agree on `X^{>H}`. If the cells of type `G/H` have dimension at most `q` and
`Y^H` is `q`-connected, the maps `f^H` and `h^H` are homotopic as `WH`-maps relative to `X^{>H}`
(`TopComb.exists_weylHomotopy_of_isClosed`). If `WH` is infinite, the cells of type `G/H` have
dimension less than the topological dimension of `X^H`. So it suffices that `Y^H` is
`(dim X^H - 1)`-connected (`TopComb.exists_weylHomotopy_of_infinite`). See T. tom Dieck,
*Transformation Groups*, pp. 123 and 127.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul G X] [ContinuousSMul G Y] [T2Space X] {H : Subgroup G}

/-- If the cells of type `G/H` have dimension at most `q` and `πₖ(Y^H) = 0` for `k ≤ q`, then for
`G`-maps `f`, `h` which agree on `X^{>H}` the maps `f^H` and `h^H` are homotopic as `WH`-maps
relative to `X^{>H}`. -/
theorem exists_weylHomotopy_of_isClosed [T2Space G] [FiniteFixedOrbits G]
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (hH : IsClosed (H : Set G)) {q : ℕ}
    (hdim : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1))
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (f h : GMap G X Y) (hfh : ∀ x ∈ fixedAbove H X, f.1 x = h.1 x) :
    ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
      ∀ t (x : MulAction.fixedPoints H X), (x : X) ∈ fixedAbove H X →
        F (t, x) = f.fixed H x := by
  have hA := isClosedFamily_aboveFamily (H := H)
  have h1 : IsGHomotopyOn f h (aboveFamily H) fun p ↦ f.1 p.2 := by
    refine ⟨by fun_prop, fun g _ x _ ↦ f.2 g x, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    obtain ⟨g, hg⟩ := hx
    have h2 : g⁻¹ • x ∈ fixedAbove H X := by
      refine (isotropyIn_aboveFamily_inter hH).le ⟨(mem_isotropyIn_smul_iff hA g⁻¹ x).2 ⟨g, hg⟩, ?_⟩
      have h3 : x ∈ MulAction.fixedPoints (mapConjSubgroup g H) X := fun l ↦ hg.le l.2
      exact inv_smul_mem_fixedPoints g h3
    have h3 := hfh _ h2
    rw [f.2, h.2] at h3
    exact smul_left_cancel g⁻¹ h3
  obtain ⟨F, hF, hF'⟩ := exists_homotopy_addClass_of_isClosed hH hA
    (fun _ ↦ mem_aboveFamily_of_lt) hdim hne hY h1
  have hs (x : MulAction.fixedPoints H X) : (x : X) ∈ isotropyIn (X := X)
      (addClass (aboveFamily H) H) := by
    by_cases hx : MulAction.stabilizer G (x : X) = H
    · exact .inr ⟨1, (mapConjSubgroup_one H).trans hx.symm⟩
    · exact .inl (fixedAbove_subset_isotropyIn (fun _ ↦ mem_aboveFamily_of_lt) ⟨x.2, hx⟩)
  refine ⟨⟨fun p ↦ ⟨F (p.1, p.2), hF.mem_fixedPoints p.1 (hs p.2) p.2.2⟩, ?_⟩, fun w t x ↦ ?_,
    fun x ↦ Subtype.ext (hF.map_zero x (hs x)), fun x ↦ Subtype.ext (hF.map_one x (hs x)),
    fun t x hx ↦ Subtype.ext
      (hF' t x (fixedAbove_subset_isotropyIn (fun _ ↦ mem_aboveFamily_of_lt) hx))⟩
  · refine Continuous.subtype_mk ?_ _
    exact hF.continuousOn.comp_continuous (by fun_prop) fun p ↦ ⟨mem_univ _, hs p.2⟩
  · induction w using QuotientGroup.induction_on with | H g =>
    exact Subtype.ext (hF.map_smul g t x (hs x))

/-- **Infinite Weyl groups** (tom Dieck, pp. 123 and 127). Let `WH` be infinite, let the topological
dimension of `X^H` be at most `n`, and let `Y^H` be nonempty and `(n - 1)`-connected. If the
`G`-maps `f`, `h` agree on `X^{>H}`, then `f^H` and `h^H` are homotopic as `WH`-maps relative to
`X^{>H}`. -/
theorem exists_weylHomotopy_of_infinite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (hH : IsClosed (H : Set G))
    (hW : Infinite (NormalizerQuotient H)) {n : ℕ}
    (hdim : HasCoveringDimLE (MulAction.fixedPoints H X) n)
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < n, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (f h : GMap G X Y) (hfh : ∀ x ∈ fixedAbove H X, f.1 x = h.1 x) :
    ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
      ∀ t (x : MulAction.fixedPoints H X), (x : X) ∈ fixedAbove H X →
        F (t, x) = f.fixed H x := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have h1 := (K.fixedPoints_subset_of_infinite hG hH hW hdim).trans
    (union_subset_union_right _ (empty_union _).le)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- there are no cells of type `G/H`
    have h2 (x : MulAction.fixedPoints H X) : (x : X) ∈ fixedAbove H X := by
      refine (h1 x.2).resolve_right fun h ↦ ?_
      rwa [K.skeletonLT_zero] at h
    exact ⟨(f.fixed H).comp .snd, fun w _ x ↦ fixedPointsMap_smul f.1 f.2 H w x, fun _ ↦ rfl,
      fun x ↦ Subtype.ext (hfh x (h2 x)), fun _ _ _ ↦ rfl⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    exact exists_weylHomotopy_of_isClosed K hH h1 hne hY f h hfh

end TopComb
