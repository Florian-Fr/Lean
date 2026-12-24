module

public import TopComb.EquivariantHomotopy.Suspension.LoopRestriction
public import TopComb.EquivariantHomotopy.Suspension.LoopMap
public import TopComb.EquivariantHomotopy.SuspensionLie.StrataLifts

/-!
# Equivariant loop spaces and the homotopy extension and lifting property

Let `S` be a compact Hausdorff `G`-space with a fixed base point `s₀`, and `H` a subgroup of `G`.

* `TopComb.LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting`: the restriction
  from pointed `H`-maps `S → B` to pointed maps `S^H → B^H` has the disk lifting property in
  dimension `q` if the pair `(S, S^H)` has the `H`-homotopy extension and lifting property for the
  restriction `Map(D^q, B) → Map(S^{q-1}, B)`.
* `TopComb.hasDiskLifting_loopMap_of_hasExtensionLifting`: for a pointed `G`-map `f : B → B'` the
  map `(Ω^S f)^H` has the disk lifting property in dimension `q` if the pair `(S, {s₀})` has the
  `H`-homotopy extension and lifting property for the map from `Map(D^q, B)` to the space of pairs
  of maps `S^{q-1} → B`, `D^q → B'` which agree on `S^{q-1}`.

If `(S, S^H)` or `(S, {s₀})` is a relative `H`-complex, these are
`TopComb.LoopRestriction.hasDiskLifting_restrictFixed` and `TopComb.hasDiskLifting_loopMap`. For the
sphere `S^V` of a representation of a compact Lie group the hypothesis follows from
`TopComb.hasExtensionLifting_onePoint`; see `TopComb.hasDiskLifting_restrictFixed_onePoint` and
`TopComb.hasDiskLifting_loopMap_onePoint`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

universe u v

namespace TopComb

/-! ### Reduction to the homotopy extension and lifting property -/

section Restriction

variable {G : Type v} [Group G] {S : Type u} [TopologicalSpace S] [MulAction G S]
  [ContinuousConstSMul G S] {B : Type*} [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] {s₀ : S} {b₀ : B} {hs₀ : ∀ g : G, g • s₀ = s₀}
  {hb₀ : ∀ g : G, g • b₀ = b₀} (H : Subgroup G)

/-- **Restriction of equivariant maps to the fixed point set.** Let `S` be a compact Hausdorff
`G`-space such that `(S, S^H)` has the `H`-homotopy extension and lifting property for the
restriction `Map(D^q, B) → Map(S^{q-1}, B)`. Then the restriction from pointed `H`-maps `S → B` to
pointed maps `S^H → B^H` has the disk lifting property in dimension `q`. -/
theorem LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting [CompactSpace S]
    [T2Space S] {q : ℕ}
    (hE : HasExtensionLifting H (univ : Set S) (MulAction.fixedPoints H S) (resBoundary B q)) :
    HasDiskLifting (restrictFixed hs₀ hb₀ H) q := by
  classical
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  have : CompactSpace (MulAction.fixedPoints H S) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_continuousConstSMul H S).isCompact
  intro α β hαβ
  have hαβ' : ∀ (x : CubeDisk.boundary q) (s : MulAction.fixedPoints H S),
      ((β x).1 s : B) = (α x).1 s := fun x s ↦
    congrArg (fun w ↦ ((Subtype.val w) s : B)) (hαβ x)
  -- The data on the relative complex.
  let h : I × S → C(CubeDisk.boundary q, B) := fun p ↦
    ⟨fun x ↦ (α x).1 p.2, PointedMaps.continuous_apply (continuous_subtype_val.comp α.continuous)
      continuous_const⟩
  have hh : Continuous h := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk.boundary q)
      (continuous_subtype_val.comp (α.continuous.comp continuous_snd))
      (continuous_snd.comp continuous_fst)
  let κ : S → C(CubeDisk q, B) := fun s ↦
    if hs : s ∈ MulAction.fixedPoints H S then
      ⟨fun x ↦ ((β x).1 ⟨s, hs⟩ : B), by
        have h1 : Continuous fun x ↦ (β x).1 := continuous_subtype_val.comp β.continuous
        exact continuous_subtype_val.comp (h1.eval continuous_const)⟩
    else ContinuousMap.const _ b₀
  have hκe : ∀ (s : S) (hs : s ∈ MulAction.fixedPoints H S) (x : CubeDisk q),
      κ s x = ((β x).1 ⟨s, hs⟩ : B) := fun s hs x ↦ by
    simp only [κ, dite_eq_left hs]
    rfl
  have hκ : ContinuousOn κ (MulAction.fixedPoints H S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : MulAction.fixedPoints H S × CubeDisk q ↦ (β p.2).1 :=
      continuous_subtype_val.comp (β.continuous.comp continuous_snd)
    exact (continuous_subtype_val.comp (h1.eval continuous_fst)).congr
      fun p ↦ (hκe p.1 p.1.2 p.2).symm
  have hequiv : ∀ x (g : H) s, (α x).1 (g • s) = g • (α x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (α x).2 g g.2 s
  obtain ⟨F, L, hF, hFG, hFh, hL, hLG, hLκ, hFL⟩ := hE h hh.continuousOn
    (fun g t s _ ↦ ContinuousMap.ext fun x ↦ hequiv x g s) κ hκ
    (fun g s hs ↦ by
      rw [show g • s = s from hs g]
      refine ContinuousMap.ext fun x ↦ ?_
      change _ = g • κ s x
      rw [hκe s hs]
      exact (((β x).1 ⟨s, hs⟩).2 g).symm)
    (fun s hs ↦ ContinuousMap.ext fun x ↦ (hκe s hs x).trans (hαβ' x ⟨s, hs⟩))
  have hs₀' : s₀ ∈ MulAction.fixedPoints H S := fun g ↦ hs₀ g
  have hF' : Continuous F := by
    rwa [univ_prod_univ, continuousOn_univ] at hF
  have hL' : Continuous L := continuousOn_univ.1 hL
  -- The extension over the disk, with boundary values homotopic to the given ones.
  let Φ : C(CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun x ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ L s x, (by fun_prop)⟩ (by
        change L s₀ x = b₀
        rw [hLκ s₀ hs₀', hκe s₀ hs₀']
        exact congrArg Subtype.val ((β x).2 rfl)),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLG ⟨g, hg⟩ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : CubeDisk q × S ↦ L p.2 p.1
      fun_prop)) _⟩
  have hFs : ∀ t, ∀ s ∈ MulAction.fixedPoints H S, F (t, s) = h (t, s) := fun t s hs ↦
    hFh (t, s) (.inr ⟨mem_univ _, hs⟩)
  let Ψ : C(I × CubeDisk.boundary q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ F (σ p.1, s) p.2, (by fun_prop)⟩ (by
        change F (σ p.1, s₀) p.2 = b₀
        rw [hFs _ s₀ hs₀']
        exact (α p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk.boundary q, B) ↦ w p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk.boundary q) × S ↦ F (σ p.1.1, p.2) p.1.2
      fun_prop)) _⟩
  obtain ⟨Γ, hΓ0, hΓ⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension Φ Ψ fun x ↦ by
    refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
    change F (σ 0, s) x = L s x
    rw [symm_zero, ← hFL s (mem_univ s)]
    rfl
  refine ⟨Γ.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun x ↦ ?_,
    (restrictFixed hs₀ hb₀ H).comp Γ, fun x ↦ ?_, fun _ ↦ rfl, fun t x ↦ ?_⟩
  · refine (hΓ 1 x).trans (Subtype.ext (PointedMaps.ext fun s ↦ ?_))
    change F (σ 1, s) x = (α x).1 s
    rw [symm_one, hFh (0, s) (.inl ⟨rfl, mem_univ s⟩)]
    rfl
  · refine Subtype.ext (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
    change (Γ (0, x)).1 s = ((β x).1 s : B)
    rw [hΓ0]
    exact (congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLκ s s.2)).trans (hκe s s.2 x)
  · refine Subtype.ext (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
    change (Γ (t, (x : CubeDisk q))).1 s = ((β x).1 s : B)
    rw [hΓ t x]
    change F (σ t, s) x = _
    rw [hFs _ s s.2]
    exact (hαβ' x s).symm

end Restriction

section LoopMap

variable {G : Type v} [Group G] {S : Type u} [TopologicalSpace S] [MulAction G S]
  [ContinuousConstSMul G S] {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [MulAction G B] [MulAction G B'] [ContinuousConstSMul G B] [ContinuousConstSMul G B']
  {s₀ : S} {b₀ : B} {b₀' : B'} (hs₀ : ∀ g : G, g • s₀ = s₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
  (hb₀' : ∀ g : G, g • b₀' = b₀')

/-- **Connectivity of maps of loop spaces.** Let `S` be a compact Hausdorff `G`-space, `H` a
subgroup of `G` and `f : B → B'` a pointed `G`-map. If `(S, {s₀})` has the `H`-homotopy extension
and lifting property for the map from `Map(D^q, B)` to the space of pairs of maps `S^{q-1} → B`,
`D^q → B'` which agree on `S^{q-1}`, then `(Ω^S f)^H` has the disk lifting property in dimension
`q`. -/
theorem hasDiskLifting_loopMap_of_hasExtensionLifting [CompactSpace S] [T2Space S]
    (H : Subgroup G) (f : PointedEquivariantMap G B B' b₀ b₀') {q : ℕ}
    (hE : HasExtensionLifting H (univ : Set S) {s₀} (toResPair f.1.toContinuousMap
      (fun (h : H) y ↦ f.1.map_smul (h : G) y) q)) :
    HasDiskLifting (fixedSetMap (loopMap hs₀ hb₀ hb₀' f).1.toContinuousMap
      (loopMap hs₀ hb₀ hb₀' f).1.map_smul H) q := by
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  intro α β hαβ
  let fc : C(B, B') := f.1.toContinuousMap
  let fH : ∀ (h : H) y, fc (h • y) = h • fc y := fun h y ↦ f.1.map_smul (h : G) y
  have hαβ' : ∀ (x : CubeDisk.boundary q) s, fc ((α x).1 s) = (β x).1 s := fun x s ↦
    (congrArg (fun w : MulAction.fixedPoints H (PointedMaps hs₀ hb₀') ↦ w.1 s) (hαβ x)).symm
  have hαH : ∀ x (g : H) s, (α x).1 (g • s) = g • (α x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (α x).2 g g.2 s
  have hβH : ∀ x (g : H) s, (β x).1 (g • s) = g • (β x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (β x).2 g g.2 s
  -- The data on the relative complex.
  let h : I × S → ResPair fc fH q := fun p ↦
    ⟨(⟨fun x ↦ (α x).1 p.2, PointedMaps.continuous_apply
        (continuous_subtype_val.comp α.continuous) continuous_const⟩,
      ⟨fun x ↦ (β x).1 p.2, PointedMaps.continuous_apply
        (continuous_subtype_val.comp β.continuous) continuous_const⟩), fun x ↦ hαβ' x p.2⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk.boundary q)
        (continuous_subtype_val.comp (α.continuous.comp continuous_snd))
        (continuous_snd.comp continuous_fst)
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk q)
        (continuous_subtype_val.comp (β.continuous.comp continuous_snd))
        (continuous_snd.comp continuous_fst)
  obtain ⟨F, L, hF, hFG, hFh, hL, hLG, hLκ, hFL⟩ := hE h hh.continuousOn
    (fun g t s _ ↦ Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦ hαH x g s)
      (ContinuousMap.ext fun x ↦ hβH x g s)))
    (fun _ ↦ ContinuousMap.const _ b₀) continuousOn_const
    (fun g _ _ ↦ ContinuousMap.ext fun _ ↦ (hb₀ g).symm) (by
      rintro _ rfl
      exact Subtype.ext (Prod.ext (ContinuousMap.ext fun x ↦ (α x).1.apply_base.symm)
        (ContinuousMap.ext fun x ↦ f.2.trans (β x).1.apply_base.symm)))
  have hF' : Continuous F := by
    rwa [univ_prod_univ, continuousOn_univ] at hF
  have hL' : Continuous L := continuousOn_univ.1 hL
  have hF1 : Continuous fun p ↦ (F p).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hF')
  have hF2 : Continuous fun p ↦ (F p).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp hF')
  have hFs : ∀ t, F (t, s₀) = h (t, s₀) := fun t ↦ hFh (t, s₀) (.inr ⟨mem_univ _, rfl⟩)
  have hF0 : ∀ s, F (0, s) = h (0, s) := fun s ↦ hFh (0, s) (.inl ⟨rfl, mem_univ s⟩)
  -- The extension over the disk, with boundary values homotopic to the given ones.
  let Φ : C(CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun x ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ L s x, (by fun_prop)⟩
        (congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLκ s₀ rfl)),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLG ⟨g, hg⟩ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : CubeDisk q × S ↦ L p.2 p.1
      fun_prop)) _⟩
  let Ψ : C(I × CubeDisk.boundary q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ (F (σ p.1, s)).1.1 p.2, (by fun_prop)⟩ (by
        change (F (σ p.1, s₀)).1.1 p.2 = b₀
        rw [hFs]
        exact (α p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : ResPair fc fH q ↦ w.1.1 p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk.boundary q) × S ↦ (F (σ p.1.1, p.2)).1.1 p.1.2
      fun_prop)) _⟩
  obtain ⟨Γ, hΓ0, hΓ⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension Φ Ψ fun x ↦ by
    refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
    change (F (σ 0, s)).1.1 x = L s x
    rw [symm_zero, ← hFL s (mem_univ s)]
    rfl
  let E₁ : C(I × CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀')) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ (F (p.1, s)).1.2 p.2, (by fun_prop)⟩ (by
        change (F (p.1, s₀)).1.2 p.2 = b₀'
        rw [hFs]
        exact (β p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : ResPair fc fH q ↦ w.1.2 p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk q) × S ↦ (F (p.1.1, p.2)).1.2 p.1.2
      fun_prop)) _⟩
  let Λ := fixedSetMap (loopMap hs₀ hb₀ hb₀' f).1.toContinuousMap
      (loopMap hs₀ hb₀ hb₀' f).1.map_smul H
  obtain ⟨M, hM0, hM1, hMB⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_of_retracing E₁ (Λ.comp Γ)
    (fun x ↦ by
      refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
      change fc ((Γ (0, x)).1 s) = (F (1, s)).1.2 x
      rw [hΓ0, ← hFL s (mem_univ s)]
      rfl)
    (fun t x hx ↦ by
      refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
      change fc ((Γ (t, x)).1 s) = (F (σ t, s)).1.2 x
      rw [hΓ t ⟨x, hx⟩]
      exact (F (σ t, s)).2 ⟨x, hx⟩)
  have hE₁ : ∀ x, E₁ (0, x) = β x := fun x ↦ Subtype.ext (PointedMaps.ext fun s ↦
    congrArg (fun w : ResPair fc fH q ↦ w.1.2 x) (hF0 s))
  refine ⟨Γ.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun x ↦ ?_, M, fun x ↦ (hM0 x).trans (hE₁ x),
    hM1, fun t x ↦ (hMB t x x.2).trans (hE₁ x)⟩
  refine (hΓ 1 x).trans (Subtype.ext (PointedMaps.ext fun s ↦ ?_))
  change (F (σ 1, s)).1.1 x = (α x).1 s
  rw [symm_one, hF0]
  rfl

end LoopMap

/-! ### Representation spheres -/

/-- The map `f^K : univ ∩ Y^K → Z^K` and the map `f^K : Y^K → Z^K` have the same disk lifting
properties. -/
theorem HasDiskLifting.of_fixedRestrict_univ {G : Type*} [Group G] {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] {f : C(Y, Z)}
    {hfG : ∀ (g : G) y, f (g • y) = g • f y} {K : Subgroup G} {q : ℕ}
    (h : HasDiskLifting (fixedRestrict f hfG univ K) q) : HasDiskLifting (fixedSetMap f hfG K) q :=
  h.homeomorph_comp (Homeomorph.setCongr (univ_inter (MulAction.fixedPoints K Y))).symm
    (Homeomorph.refl _)

section OnePoint

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

include hG

/-- The subspace of the points of `S^V` which are fixed by the whole group is a `G`-ENR. -/
theorem isGENR_fixedPoints_onePoint (A : SubMulAction G (OnePoint V))
    (hA : ∀ x, x ∈ A ↔ x ∈ MulAction.fixedPoints G (OnePoint V)) :
    IsClosed (A : Set (OnePoint V)) ∧ IsGENR G A := by
  have hc : IsClosed (A : Set (OnePoint V)) := by
    rw [show (A : Set (OnePoint V)) = MulAction.fixedPoints G (OnePoint V) from ext hA]
    have := (isGENR_onePoint G V).continuousSMul
    exact isClosed_fixedPoints_of_continuousConstSMul G _
  refine ⟨hc, (isGENR_onePoint G V).of_isClosed_of_forall_le hG A hc fun x hx y hxy ↦
    (hA y).2 fun g ↦ ?_⟩
  exact MulAction.mem_stabilizer_iff.1 (hxy (MulAction.mem_stabilizer_iff.2 ((hA x).1 hx g)))

omit hG [NormedSpace ℝ V] [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- A point of `S^V` which is not fixed by `G` is a vector of `V` which is not fixed by `G`. -/
theorem exists_vector_of_notMem_fixedPoints {x : OnePoint V}
    (hx : x ∉ MulAction.fixedPoints G (OnePoint V)) :
    ∃ v : V, x = v ∧ v ∉ MulAction.fixedPoints G V := by
  have h : x ≠ ∞ := by
    rintro rfl
    exact hx onePoint_smul_infty
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact ⟨v, rfl, fun hv ↦ hx fun g ↦ congrArg _ (hv g)⟩

variable {B : Type*} [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] {b₀ : B}
  {hb₀ : ∀ g : G, g • b₀ = b₀}

/-- **Restriction of equivariant maps on `S^V` to the fixed sphere.** Let `V` be a representation of
the compact Lie group `G`, `H` a closed subgroup and `B` a `G`-space with a fixed base point. For
the isotropy groups `J` in `H` of the points of `V` which are not fixed by `H` let `B^J` be nonempty
and `πᵢ(B^J) = 0` for `i < dim V^J - dim W_H J + q`. Then the restriction from pointed `H`-maps
`S^V → B` to pointed maps `S^{V^H} → B^H` has the disk lifting property in dimension `q`. This is
the use of obstruction theory in the proof of II (2.10) of T. tom Dieck, *Transformation Groups*,
p. 109, with orbit spaces in place of cells. -/
theorem hasDiskLifting_restrictFixed_onePoint (H : Subgroup G) (hH : IsClosed (H : Set G)) {q : ℕ}
    (hB : ∀ v : V, v ∉ MulAction.fixedPoints H V → PiVanishBelow
      (finrank ℝ (repFixed V (MulAction.stabilizer H v)) - weylDim (MulAction.stabilizer H v) + q)
      (MulAction.fixedPoints (MulAction.stabilizer H v) B)) :
    HasDiskLifting (LoopRestriction.restrictFixed (S := OnePoint V) (s₀ := ∞) onePoint_smul_infty
      hb₀ H) q := by
  have hHG := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let A : SubMulAction H (OnePoint V) := ⟨MulAction.fixedPoints H (OnePoint V), fun g x hx ↦ by
    rwa [show g • x = x from hx g]⟩
  obtain ⟨hA, hAG⟩ := isGENR_fixedPoints_onePoint hHG A fun _ ↦ Iff.rfl
  refine LoopRestriction.hasDiskLifting_restrictFixed_of_hasExtensionLifting H
    (hasExtensionLifting_onePoint hHG hA hAG (LoopRestriction.resBoundary B q)
      (fun g ↦ LoopRestriction.resBoundary_smul g) fun x hx m hm ↦ ?_)
  obtain ⟨v, rfl, hv⟩ := exists_vector_of_notMem_fixedPoints hx
  rw [stabilizer_onePoint_coe] at hm ⊢
  exact (LoopRestriction.hasDiskLifting_resBoundary
    ((hB v hv).mono (by omega))).of_fixedRestrict_univ

variable {B' : Type*} [TopologicalSpace B'] [MulAction G B'] [ContinuousSMul G B'] {b₀' : B'}
  {hb₀' : ∀ g : G, g • b₀' = b₀'}

/-- **The effect of `Ω^V` on the connectivity of equivariant maps.** Let `V` be a representation of
the compact Lie group `G`, `H` a closed subgroup and `f : B → B'` a pointed `G`-map. For the
isotropy groups `J` in `H` of the points of `V` let `f^J` have the disk lifting property in the
dimensions `m + q`, `m ≤ dim V^J - dim W_H J`. Then `(Ω^V f)^H` has the disk lifting property in
dimension `q`. -/
theorem hasDiskLifting_loopMap_onePoint (H : Subgroup G) (hH : IsClosed (H : Set G))
    (f : PointedEquivariantMap G B B' b₀ b₀') {q : ℕ}
    (hf : ∀ v : V, ∀ m ≤ finrank ℝ (repFixed V (MulAction.stabilizer H v)) -
        weylDim (MulAction.stabilizer H v), HasDiskLifting (fixedSetMap f.1.toContinuousMap
      (fun (h : H) y ↦ f.1.map_smul (h : G) y) (MulAction.stabilizer H v)) (m + q)) :
    HasDiskLifting (fixedSetMap (loopMap (S := OnePoint V) (s₀ := ∞) onePoint_smul_infty hb₀ hb₀'
      f).1.toContinuousMap (loopMap onePoint_smul_infty hb₀ hb₀' f).1.map_smul H) q := by
  have hHG := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  refine hasDiskLifting_loopMap_of_hasExtensionLifting _ _ _ H f
    (hasExtensionLifting_onePoint hHG (A := inftySubMulAction H V) isClosed_singleton
      (isGENR_inftySubMulAction hHG V) _ (toResPair_smul _ _ q) fun x hx m hm ↦ ?_)
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [stabilizer_onePoint_coe] at hm ⊢
  exact (hasDiskLifting_toResPair _ _ (hf v m hm)).of_fixedRestrict_univ

end OnePoint

end TopComb
