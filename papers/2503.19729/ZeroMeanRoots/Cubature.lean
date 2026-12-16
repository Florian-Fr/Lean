module

public import ZeroMeanRoots.Scheme
public import TopComb.Connectivity.IJoin
public import TopComb.Index.JoinAction
public import TopComb.Index.GIndexExtension
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Cubature for compositions of affine functionals with equivariant maps (Theorem 1.4)

Theorem 1.4: let `X` be a `c`-connected compact space with a continuous action of a nontrivial
finite group `G`, let `γ : X → ℝ^n` be continuous and `G`-equivariant for a linear action on `ℝ^n`
that is free on `ℝ^n ∖ {0}`, and let `μ` be a probability measure on `X` with `∫ γ dμ = 0`. If
`k (c + 2) > n`, then the maps `x ↦ ⟪a, γ x⟫ + b` are integrated exactly by a weighted sum over
at most `k` points of `X`.

For `X = |K|`, the realization of a finite simplicial complex `K` with a simplicial action, the
proof follows the paper. The `k`-fold join `K^{∗k}` (`TopComb.iJoin`, on the vertices
`Σ _ : Fin k, ι`) is `(kc + 2k − 2)`-connected (`TopComb.isConnBelow_iJoin_const`), and `G` acts
on it diagonally. Its point with barycentric coordinates `λ_i x_i` on the `i`-th copy (`x_i ∈ |K|`)
is sent to `∑ λ_i γ(x_i)` (`joinMap`): in coordinates, each copy contributes the cone extension
`u ↦ s(u) γ(u / s(u))`, `s(u) = ∑ u` (`coneExt`), which is continuous on the cone over `|K|`
because `γ` is bounded. This map is equivariant, so it has a zero by Dold's theorem
(`TopComb.exists_eq_zero_of_freeRepresentation`), and the zero gives the points and weights.

For a general space `X` the paper uses the `k`-fold join `X^{∗k}` of the space `X` and its
connectivity. Here `X` is replaced by `E_{c+1} G = |G^{∗(c+2)}|` (`TopComb.GIndex.EG`), a finite
simplicial complex of dimension `c + 1` on which `G` acts freely and which is `c`-connected. Since
`X` is `c`-connected, there is a `G`-map `f : E_{c+1} G → X` (Lemma 6.2.2 of J. Matoušek, *Using
the Borsuk–Ulam Theorem*, `TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow`). The case of
complexes, applied to `γ ∘ f`, gives at most `k` points of `E_{c+1} G` with weights, and their
images under `f` are the points of `X` sought.

* `theorem_1_4_complex`: Theorem 1.4 for finite simplicial complexes, with `∫ γ dμ = 0`;
* `theorem_1_4_complex_invariant`: the same for a `G`-invariant `μ`, where `∫ γ dμ = 0` follows
  from the freeness of the action;
* `theorem_1_4`: Theorem 1.4 for `c`-connected compact spaces, with `∫ γ dμ = 0`;
* `theorem_1_4_invariant`: the same for a `G`-invariant `μ`.
-/

noncomputable section

namespace ZeroMeanRoots

open Set Filter Topology MeasureTheory Module AbstractSimplicialComplex TopComb

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-! ### The cone over `|K|` in coordinates -/

/-- The barycentric coordinate vectors of the points of `|K|`. -/
abbrev coordRange : Set (ι → ℝ) := range fun x : K.Realization => (x.1 : ι → ℝ)

/-- `|K|` is homeomorphic to its set of coordinate vectors. -/
def coordHomeo : K.Realization ≃ₜ coordRange K :=
  K.realizationHomeomorphRange (Set.toFinite _)

/-- The cone over `|K|` in coordinates: nonnegative vectors `u` with `u / s(u) ∈ |K|` whenever
`s(u) = ∑ u` is positive. -/
def coneSet : Set (ι → ℝ) :=
  {u | (∀ v, 0 ≤ u v) ∧ (0 < ∑ v, u v → (∑ v, u v)⁻¹ • u ∈ coordRange K)}

variable {K} {n : ℕ}

open Classical in
/-- The cone extension `u ↦ s(u) γ(u / s(u))` of `γ : |K| → ℝ^n`, with `s(u) = ∑ u`; it is `0`
where `s(u) ≤ 0` or `u / s(u) ∉ |K|`. -/
def coneExt (γ : K.Realization → V n) (u : ι → ℝ) : V n :=
  if h : 0 < ∑ v, u v ∧ (∑ v, u v)⁻¹ • u ∈ coordRange K then
    (∑ v, u v) • γ ((coordHomeo K).symm ⟨_, h.2⟩) else 0

theorem continuousOn_coneExt {γ : K.Realization → V n} (hγ : Continuous γ) :
    ContinuousOn (coneExt γ) (coneSet K) := by
  have hsum : Continuous fun u : ι → ℝ => ∑ v, u v :=
    continuous_finsetSum _ fun v _ => continuous_apply v
  intro u₀ hu₀
  by_cases hs : 0 < ∑ v, u₀ v
  · -- where `s(u) > 0` the cone extension is a composition of continuous maps
    set O := {u : ι → ℝ | 0 < ∑ v, u v}
    have hO : IsOpen O := isOpen_lt continuous_const hsum
    have hD : ContinuousOn (coneExt γ) (coneSet K ∩ O) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hs' : Continuous fun u : ↥(coneSet K ∩ O) => ∑ v, (u : ι → ℝ) v :=
        hsum.comp continuous_subtype_val
      have : (coneSet K ∩ O).domRestrict (coneExt γ) = fun u : ↥(coneSet K ∩ O) =>
          (∑ v, (u : ι → ℝ) v) • γ ((coordHomeo K).symm
            ⟨(∑ v, (u : ι → ℝ) v)⁻¹ • (u : ι → ℝ), u.2.1.2 u.2.2⟩) := by
        funext u
        simp only [domRestrict_apply, coneExt]
        rw [dite_eq_left ⟨u.2.2, u.2.1.2 u.2.2⟩]
      rw [this]
      refine hs'.smul (hγ.comp ((coordHomeo K).symm.continuous.comp ?_))
      exact ((hs'.inv₀ fun u => u.2.2.ne').smul continuous_subtype_val).subtype_mk _
    exact (hD u₀ ⟨hu₀, hs⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hO.mem_nhds hs))
  · -- at the apex the cone extension tends to `0`, since `‖coneExt γ u‖ ≤ M s(u)`
    have hs0 : ∑ v, u₀ v = 0 :=
      le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun v _ => hu₀.1 v)
    have h0 : coneExt γ u₀ = 0 := by
      rw [coneExt, dite_eq_right (show ¬(0 < ∑ v, u₀ v ∧ _) from fun h => hs h.1)]
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hγ.continuousOn
    have hbound : ∀ u ∈ coneSet K, ‖coneExt γ u‖ ≤ max M 0 * ∑ v, u v := by
      intro u hu
      have hpos : 0 ≤ ∑ v, u v := Finset.sum_nonneg fun v _ => hu.1 v
      rw [coneExt]
      split_ifs with h
      · rw [norm_smul, Real.norm_of_nonneg hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM _ (mem_univ _)).trans (le_max_left _ _)) hpos
      · rw [norm_zero]
        exact mul_nonneg (le_max_right _ _) hpos
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
    have hc : Continuous fun u : ι → ℝ => max M 0 * ∑ v, u v := continuous_const.mul hsum
    have := (hc.tendsto u₀).mono_left (nhdsWithin_le_nhds (s := coneSet K) (a := u₀))
    simp only [hs0, mul_zero] at this
    exact this

/-! ### The `k`-fold join and the map `∑ λ_i x_i ↦ ∑ λ_i γ(x_i)` -/

variable (K) in
/-- The `k`-fold join `K^{∗k}`, on the vertices `Σ _ : Fin k, ι` (`k` copies of `ι`). -/
abbrev joinPow (k : ℕ) : AbstractSimplicialComplex (Σ _ : Fin k, ι) :=
  iJoin fun _ : Fin k => K

/-- The barycentric coordinates of a point of `|K^{∗k}|` on the `i`-th copy of `ι`. -/
def fiberCoord {k : ℕ} (x : (joinPow K k).Realization) (i : Fin k) : ι → ℝ :=
  fun v => x.1 ⟨i, v⟩

omit [Fintype ι] in
theorem continuous_fiberCoord {k : ℕ} (i : Fin k) :
    Continuous fun x : (joinPow K k).Realization => fiberCoord x i :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_realization_coe _)

/-- The coordinates on one copy are a point of the cone over `|K|`. -/
theorem fiberCoord_mem_coneSet {k : ℕ} (x : (joinPow K k).Realization) (i : Fin k) :
    fiberCoord x i ∈ coneSet K := by
  classical
  refine ⟨fun v => Realization.nonneg _ x _, fun hs => ?_⟩
  set s := ∑ v, fiberCoord x i v
  rw [mem_range_realization_coe_iff]
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 hs.le) (Realization.nonneg _ x _), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · have hsupp : (Finsupp.equivFunOnFinite.symm (s⁻¹ • fiberCoord x i)).support =
        fiber x.1.support i := by
      ext v
      simp [mem_fiber, fiberCoord, Finsupp.mem_support_iff, hs.ne']
    rw [hsupp]
    rcases (mem_iJoin_iff.1 (support_mem _ x)).2 i with h | h
    · exfalso
      have h0 : ∀ v, fiberCoord x i v = 0 := fun v => by
        by_contra hv
        have hmem : v ∈ fiber x.1.support i := mem_fiber.2 (Finsupp.mem_support_iff.2 hv)
        rw [h] at hmem
        exact Finset.notMem_empty v hmem
      simp [s, h0] at hs
    · exact h

/-- The masses `λ_i` of the copies sum to one. -/
theorem sum_fiberCoord {k : ℕ} (x : (joinPow K k).Realization) :
    ∑ i, ∑ v, fiberCoord x i v = 1 := by
  have h := Realization.sum_eq_one _ x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rw [← h, Fintype.sum_sigma]
  rfl

/-- The map `|K^{∗k}| → ℝ^n`, `∑ λ_i x_i ↦ ∑ λ_i γ(x_i)`. -/
def joinMap (γ : K.Realization → V n) {k : ℕ} (x : (joinPow K k).Realization) : V n :=
  ∑ i, coneExt γ (fiberCoord x i)

theorem continuous_joinMap {γ : K.Realization → V n} (hγ : Continuous γ) (k : ℕ) :
    Continuous (joinMap γ (k := k)) :=
  continuous_finsetSum _ fun i _ => (continuousOn_coneExt hγ).comp_continuous
    (continuous_fiberCoord i) fun x => fiberCoord_mem_coneSet x i

/-! ### The diagonal action -/

variable {G : Type*} [Group G] [MulAction G ι]

/-- A simplicial action on `K` acts simplicially on `K^{∗k}`, diagonally on the copies. -/
instance joinPow_isSimplicialAction [K.IsSimplicialAction G] (k : ℕ) :
    (joinPow K k).IsSimplicialAction G where
  smul_mem g σ hσ := by
    classical
    refine ⟨hσ.1.map, fun i => ?_⟩
    have hfib : fiber (σ.map ⟨(g • ·), MulAction.injective g⟩) i =
        (fiber σ i).map ⟨(g • ·), MulAction.injective g⟩ := by
      ext a
      simp only [mem_fiber, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨j, b⟩, hb, hba⟩
        rw [Sigma.smul_mk] at hba
        obtain ⟨rfl, hb'⟩ := Sigma.mk.inj_iff.1 hba
        exact ⟨b, hb, eq_of_heq hb'⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨i, b⟩, hb, by rw [Sigma.smul_mk]⟩
    rw [hfib]
    rcases hσ.2 i with h | h
    · left
      rw [h, Finset.map_empty]
    · right
      exact IsSimplicialAction.smul_mem g h

omit [Fintype ι] in
theorem fiberCoord_smul [K.IsSimplicialAction G] {k : ℕ} (g : G) (x : (joinPow K k).Realization)
    (i : Fin k) :
    letI := (joinPow K k).realizationMulAction G
    fiberCoord (g • x) i = fun v => fiberCoord x i (g⁻¹ • v) := by
  let := (joinPow K k).realizationMulAction G
  funext v
  exact TopComb.SimplicialJoin.realization_smul_apply (joinPow K k) g x ⟨i, v⟩

/-- The cone extension of an equivariant map is equivariant. -/
theorem coneExt_smul [MulAction G K.Realization]
    (hact : ∀ (g : G) (x : K.Realization) (v : ι), (g • x).1 v = x.1 (g⁻¹ • v))
    (ρ : Representation ℝ G (V n)) {γ : K.Realization → V n}
    (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x)) {u : ι → ℝ} (hu : u ∈ coneSet K) (g : G) :
    coneExt γ (fun v => u (g⁻¹ • v)) = ρ g (coneExt γ u) := by
  have hsum : ∑ v, u (g⁻¹ • v) = ∑ v, u v :=
    Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl
  by_cases hs : 0 < ∑ v, u v
  · set y := (coordHomeo K).symm ⟨_, hu.2 hs⟩
    have hy : ∀ v, y.1 v = (∑ v, u v)⁻¹ * u v := fun v => by
      have := K.coe_realizationHomeomorphRange_symm_apply (Set.toFinite _) ⟨_, hu.2 hs⟩
      exact congrFun this v
    have hmem : (∑ v, u (g⁻¹ • v))⁻¹ • (fun v => u (g⁻¹ • v)) ∈ coordRange K :=
      ⟨g • y, by funext v; simp [hact, hy, hsum]⟩
    have hgy : (coordHomeo K).symm ⟨_, hmem⟩ = g • y := by
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      funext v
      simp [coordHomeo, hact, hy, hsum]
    simp only [coneExt]
    rw [dite_eq_left ⟨hsum ▸ hs, hmem⟩, dite_eq_left ⟨hs, hu.2 hs⟩, hgy, hγe, map_smul, hsum]
  · have hs' : ¬ 0 < ∑ v, u (g⁻¹ • v) := hsum ▸ hs
    simp only [coneExt]
    rw [dite_eq_right (fun h => hs' h.1), dite_eq_right (fun h => hs h.1), map_zero]

theorem joinMap_smul [K.IsSimplicialAction G] [MulAction G K.Realization]
    (hact : ∀ (g : G) (x : K.Realization) (v : ι), (g • x).1 v = x.1 (g⁻¹ • v))
    (ρ : Representation ℝ G (V n)) {γ : K.Realization → V n}
    (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x)) {k : ℕ} (g : G) (x : (joinPow K k).Realization) :
    letI := (joinPow K k).realizationMulAction G
    joinMap γ (g • x) = ρ g (joinMap γ x) := by
  let := (joinPow K k).realizationMulAction G
  simp only [joinMap, fiberCoord_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => coneExt_smul hact ρ hγe (fiberCoord_mem_coneSet x i) g

/-! ### Theorem 1.4 -/

/-- Collecting equal points: weights `l ≥ 0` on a finite family of points `p i`, `i ∈ S`, with
`∑ l i = 1` and `∑ l i γ(p i) = 0` give the set `A = p(S)` of at most `|S|` points and weights in
`[0, 1]` with the same sums. -/
theorem exists_finset_of_family {J X : Type*} (S : Finset J) (p : J → X) (l : J → ℝ)
    (hl0 : ∀ i ∈ S, 0 ≤ l i) (hl1 : ∑ i ∈ S, l i = 1) {γ : X → V n}
    (hγ : ∑ i ∈ S, l i • γ (p i) = 0) :
    ∃ (A : Finset X) (w : X → ℝ), A.card ≤ S.card ∧ (∀ y ∈ A, 0 ≤ w y ∧ w y ≤ 1) ∧
      ∑ y ∈ A, w y = 1 ∧ ∑ y ∈ A, w y • γ y = 0 := by
  classical
  set A := S.image p
  set w : X → ℝ := fun y => ∑ i ∈ S with p i = y, l i
  have hsum : ∀ f : X → V n, ∑ y ∈ A, w y • f y = ∑ i ∈ S, l i • f (p i) := by
    intro f
    simp only [w, Finset.sum_smul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := A)
      (fun i hi => Finset.mem_image_of_mem p hi)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hw1 : ∑ y ∈ A, w y = 1 := by
    simp only [w]
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem p hi), hl1]
  have hw0 : ∀ y, 0 ≤ w y := fun y =>
    Finset.sum_nonneg fun i hi => hl0 i (Finset.mem_filter.1 hi).1
  refine ⟨A, w, Finset.card_image_le, fun y hy => ⟨hw0 y, ?_⟩, hw1, by rw [hsum γ, hγ]⟩
  rw [← hw1]
  exact Finset.single_le_sum (fun z _ => hw0 z) hy

/-- A zero of `joinMap` gives at most `k` points of `|K|` and weights in `[0, 1]` summing to one
with `∑ w(y) γ(y) = 0`. -/
theorem exists_finset_of_joinMap_eq_zero {γ : K.Realization → V n} [Nonempty K.Realization]
    {k : ℕ} {x : (joinPow K k).Realization} (hx : joinMap γ x = 0) :
    ∃ (A : Finset K.Realization) (w : K.Realization → ℝ), A.card ≤ k ∧
      (∀ y ∈ A, 0 ≤ w y ∧ w y ≤ 1) ∧ ∑ y ∈ A, w y = 1 ∧ ∑ y ∈ A, w y • γ y = 0 := by
  classical
  -- the masses `λ_i` and the points `x_i` of the copies
  set l : Fin k → ℝ := fun i => ∑ v, fiberCoord x i v
  have hl0 : ∀ i, 0 ≤ l i := fun i => (fiberCoord_mem_coneSet x i).1 |> fun h =>
    Finset.sum_nonneg fun v _ => h v
  have hl1 : ∑ i, l i = 1 := sum_fiberCoord x
  set S := Finset.univ.filter fun i => 0 < l i
  let x₀ : K.Realization := Classical.arbitrary _
  let p : Fin k → K.Realization := fun i =>
    if h : 0 < l i then (coordHomeo K).symm ⟨_, (fiberCoord_mem_coneSet x i).2 h⟩ else x₀
  have hcone : ∀ i, coneExt γ (fiberCoord x i) = if 0 < l i then l i • γ (p i) else 0 := by
    intro i
    by_cases h : 0 < l i
    · simp only [coneExt, p, ite_eq_left h, dite_eq_left h]
      rw [dite_eq_left ⟨h, (fiberCoord_mem_coneSet x i).2 h⟩]
    · rw [ite_eq_right h, coneExt, dite_eq_right (fun h' => h h'.1)]
  have hS1 : ∑ i ∈ S, l i = 1 := by
    rw [Finset.sum_filter_of_ne fun i _ h => lt_of_le_of_ne (hl0 i) (Ne.symm h), hl1]
  have hS0 : ∑ i ∈ S, l i • γ (p i) = 0 := by
    rw [← hx, joinMap, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => (hcone i).symm
  obtain ⟨A, w, hA, hw⟩ := exists_finset_of_family S p l (fun i _ => hl0 i) hS1 hS0
  exact ⟨A, w, hA.trans ((Finset.card_filter_le _ _).trans (by simp)), hw⟩

/-- The topological core of Theorem 1.4 for finite simplicial complexes: if `|K|` is
`c`-connected, `γ : |K| → ℝ^n` is equivariant and `k (c + 2) > n`, then there are at most `k`
points of `|K|` and weights in `[0, 1]` summing to one with `∑ w(y) γ(y) = 0`. By Dold's theorem
on the `(k (c + 2) − 2)`-connected join `|K^{∗k}|`. -/
theorem exists_finset_sum_smul_eq_zero {G : Type} [Group G] [Finite G] [Nontrivial G]
    [MulAction G ι] [K.IsSimplicialAction G] [MulAction G K.Realization]
    (hact : ∀ (g : G) (x : K.Realization) (v : ι), (g • x).1 v = x.1 (g⁻¹ • v)) {c k : ℕ}
    (hK : TopologicalSpace.IsNConnected c K.Realization) (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : K.Realization → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x)) (hk : n < k * (c + 2)) :
    ∃ (A : Finset K.Realization) (w : K.Realization → ℝ), A.card ≤ k ∧
      (∀ y ∈ A, 0 ≤ w y ∧ w y ≤ 1) ∧ ∑ y ∈ A, w y = 1 ∧ ∑ y ∈ A, w y • γ y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hk)
  have : Nonempty K.Realization := by
    rw [TopologicalSpace.isNConnected_def] at hK
    exact hK.1
  -- `K^{∗(m+1)}` is `((m + 1)(c + 2) − 2)`-connected
  set N := (m + 1) * (c + 1) + m - 1
  have hN : (m + 1) * (c + 1) + m = N + 1 := by
    have : 1 ≤ (m + 1) * (c + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hJ : TopologicalSpace.IsNConnected N (joinPow K (m + 1)).Realization := by
    have h := isConnBelow_iJoin_const (n := m) K (isConnBelow_succ_iff_isNConnected'.2 hK)
    rw [hN] at h
    exact isConnBelow_succ_iff_isNConnected'.1 h
  have hdim : finrank ℝ (V n) ≤ N + 1 := by
    rw [finrank_euclideanSpace_fin, ← hN]
    have : (m + 1) * (c + 2) = (m + 1) * (c + 1) + m + 1 := by ring
    omega
  -- Dold's theorem gives a zero of `∑ λ_i x_i ↦ ∑ λ_i γ(x_i)`
  let := (joinPow K (m + 1)).realizationMulAction G
  have := continuousConstSMul_realization (joinPow K (m + 1)) G
  obtain ⟨x, hx⟩ := exists_eq_zero_of_freeRepresentation ρ hfree hdim hJ
    (continuous_joinMap hγ (m + 1)) (joinMap_smul hact ρ hγe)
  exact exists_finset_of_joinMap_eq_zero hx

/-- Weights with `∑ w(x) = 1` and `∑ w(x) γ(x) = 0` integrate every `⟪a, γ⟫ + b` exactly for a
probability measure `μ` with `∫ γ dμ = 0`. -/
theorem integral_eq_sum_of_sum_smul_eq_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : X → V n} (hγ : Continuous γ)
    (μ : Measure X) [IsProbabilityMeasure μ] (hmean : ∫ x, γ x ∂μ = 0) {A : Finset X}
    {w : X → ℝ} (hw1 : ∑ x ∈ A, w x = 1) (hwγ : ∑ x ∈ A, w x • γ x = 0) (a : V n) (b : ℝ) :
    ∫ x, (inner ℝ a (γ x) + b) ∂μ = ∑ x ∈ A, w x * (inner ℝ a (γ x) + b) := by
  have hint : Integrable γ μ := integrable_of_continuous_of_compact hγ μ
  rw [integral_add (hint.const_inner a) (integrable_const b), integral_inner hint, hmean,
    inner_zero_right, integral_const, probReal_univ, one_smul, zero_add]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  have : ∑ x ∈ A, w x * inner ℝ a (γ x) = inner ℝ a (∑ x ∈ A, w x • γ x) := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun x _ => (inner_smul_right _ _ _).symm
  rw [this, hwγ, inner_zero_right, zero_add]

/-- For a `G`-invariant probability measure `μ` and an equivariant `γ`, `∫ γ dμ` is fixed by
every `g ∈ G`, hence `0` when `G` is nontrivial and acts freely on `ℝ^n ∖ {0}`. -/
theorem integral_eq_zero_of_invariant {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : Type*} [Group G] [Nontrivial G] [MulAction G X]
    [ContinuousConstSMul G X] (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : X → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x)) (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : ∀ g : G, μ.map (fun x => g • x) = μ) :
    ∫ x, γ x ∂μ = 0 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hfix : ρ g (∫ x, γ x ∂μ) = ∫ x, γ x ∂μ := by
    have h := meanMap_map ρ hγ hγe g ⟨μ, inferInstance⟩
    change ∫ x, γ x ∂(Measure.map (fun x => g • x) μ) = ρ g (∫ x, γ x ∂μ) at h
    rw [hμ g] at h
    exact h.symm
  by_contra h0
  exact hg (hfree g _ h0 hfix)

/-- **Theorem 1.4** of arXiv:2503.19729, for the realization `X = |K|` of a finite simplicial
complex `K` with a simplicial action of a nontrivial finite group `G` (the action on `|K|`
permutes barycentric coordinates by the action on the vertices), and with the hypothesis
`∫ γ dμ = 0`. Let `|K|` be `c`-connected, let `G` act linearly on `ℝ^n`, freely on
`ℝ^n ∖ {0}`, let `γ : |K| → ℝ^n` be continuous and `G`-equivariant, and let `μ` be a probability
measure on `|K|` with `∫ γ dμ = 0`. If `k (c + 2) > n`, then there are a set `A ⊆ |K|` of at
most `k` points and weights `w : A → [0, 1]` with `∫ g dμ = ∑_{a ∈ A} w(a) g(a)` for every
`g = ⟪a, γ ·⟫ + b`. -/
theorem theorem_1_4_complex {G : Type} [Group G] [Finite G] [Nontrivial G] [MulAction G ι]
    [K.IsSimplicialAction G] [MulAction G K.Realization]
    (hact : ∀ (g : G) (x : K.Realization) (v : ι), (g • x).1 v = x.1 (g⁻¹ • v)) {c k : ℕ}
    (hK : TopologicalSpace.IsNConnected c K.Realization) (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : K.Realization → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    [MeasurableSpace K.Realization] [BorelSpace K.Realization] (μ : Measure K.Realization)
    [IsProbabilityMeasure μ] (hmean : ∫ x, γ x ∂μ = 0) (hk : n < k * (c + 2)) :
    ∃ (A : Finset K.Realization) (w : K.Realization → ℝ), A.card ≤ k ∧
      (∀ x ∈ A, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ (a : V n) (b : ℝ), ∫ x, (inner ℝ a (γ x) + b) ∂μ =
        ∑ x ∈ A, w x * (inner ℝ a (γ x) + b) := by
  obtain ⟨A, w, hA, hw, hw1, hwγ⟩ := exists_finset_sum_smul_eq_zero hact hK ρ hfree hγ hγe hk
  exact ⟨A, w, hA, hw, integral_eq_sum_of_sum_smul_eq_zero hγ μ hmean hw1 hwγ⟩

/-- **Theorem 1.4** of arXiv:2503.19729 for finite simplicial complexes and a `G`-invariant
probability measure `μ`: here `∫ γ dμ` is fixed by every `g ∈ G`, hence `0` by freeness. -/
theorem theorem_1_4_complex_invariant {G : Type} [Group G] [Finite G] [Nontrivial G]
    [MulAction G ι] [K.IsSimplicialAction G] [MulAction G K.Realization]
    (hact : ∀ (g : G) (x : K.Realization) (v : ι), (g • x).1 v = x.1 (g⁻¹ • v)) {c k : ℕ}
    (hK : TopologicalSpace.IsNConnected c K.Realization) (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : K.Realization → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    [MeasurableSpace K.Realization] [BorelSpace K.Realization] (μ : Measure K.Realization)
    [IsProbabilityMeasure μ] (hμ : ∀ g : G, μ.map (fun x => g • x) = μ)
    (hk : n < k * (c + 2)) :
    ∃ (A : Finset K.Realization) (w : K.Realization → ℝ), A.card ≤ k ∧
      (∀ x ∈ A, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ (a : V n) (b : ℝ), ∫ x, (inner ℝ a (γ x) + b) ∂μ =
        ∑ x ∈ A, w x * (inner ℝ a (γ x) + b) := by
  refine theorem_1_4_complex hact hK ρ hfree hγ hγe μ ?_ hk
  -- the action on `|K|` is continuous, since it permutes barycentric coordinates
  have hcont : ContinuousConstSMul G K.Realization := by
    refine ⟨fun g => ?_⟩
    rw [(K.isClosedEmbedding_realization_coe (Set.toFinite _)).isInducing.continuous_iff]
    refine continuous_pi fun v => ?_
    simp only [Function.comp_apply, hact]
    exact (continuous_apply _).comp (continuous_realization_coe K)
  exact integral_eq_zero_of_invariant ρ hfree hγ hγe μ hμ

/-! ### Theorem 1.4 for `c`-connected compact spaces -/

/-- A `c`-connected space `X` with an action of a finite group `G` receives a `G`-map from
`E_{c+1} G = |G^{∗(c+2)}|`, a free `G`-complex of dimension `c + 1` (Lemma 6.2.2 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*,
`TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow`). -/
theorem nonempty_equivariantMap_EG {X : Type*} [TopologicalSpace X] {G : Type} [Group G]
    [Finite G] [MulAction G X] [ContinuousConstSMul G X] {c : ℕ}
    (hX : TopologicalSpace.IsNConnected c X) :
    Nonempty (EquivariantMap G (GIndex.EG G (c + 1)) X) := by
  have := Fintype.ofFinite G
  exact GIndex.nonempty_equivariantMap_of_isConnBelow (GIndex.E G (c + 1))
    (GIndex.isFreeAction_E G (c + 1)) (GIndex.dimension_E_le G (c + 1))
    (isConnBelow_succ_iff_isNConnected'.2 hX)

/-- **Theorem 1.4** of arXiv:2503.19729, with the hypothesis `∫ γ dμ = 0`. Let `X` be a
`c`-connected compact space (the paper's compact metric spaces are a special case) with a
continuous action of a nontrivial finite group `G`, let `G` act linearly on `ℝ^n`, freely on
`ℝ^n ∖ {0}`, let `γ : X → ℝ^n` be continuous and `G`-equivariant, and let `μ` be a Borel
probability measure on `X` with `∫ γ dμ = 0`. If `k (c + 2) > n`, then there are a set `A ⊆ X` of
at most `k` points and weights `w : A → [0, 1]` with `∫ g dμ = ∑_{a ∈ A} w(a) g(a)` for every
`g = ⟪a, γ ·⟫ + b`. -/
theorem theorem_1_4 {X : Type*} [TopologicalSpace X] [CompactSpace X] {G : Type} [Group G]
    [Finite G] [Nontrivial G] [MulAction G X] [ContinuousConstSMul G X] {c k : ℕ}
    (hX : TopologicalSpace.IsNConnected c X) (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : X → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hmean : ∫ x, γ x ∂μ = 0) (hk : n < k * (c + 2)) :
    ∃ (A : Finset X) (w : X → ℝ), A.card ≤ k ∧ (∀ x ∈ A, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ (a : V n) (b : ℝ), ∫ x, (inner ℝ a (γ x) + b) ∂μ =
        ∑ x ∈ A, w x * (inner ℝ a (γ x) + b) := by
  have := Fintype.ofFinite G
  -- a `G`-map `f : E_{c+1} G → X`
  obtain ⟨f⟩ := nonempty_equivariantMap_EG (G := G) hX
  -- the case of complexes for `γ ∘ f` on `E_{c+1} G`, which is `c`-connected
  have hE : TopologicalSpace.IsNConnected c (GIndex.EG G (c + 1)) :=
    isConnBelow_succ_iff_isNConnected'.1 (GIndex.isConnBelow_E G (c + 1))
  have hfe : ∀ (g : G) y, γ (f (g • y)) = ρ g (γ (f y)) := fun g y => by
    rw [show f (g • y) = g • f y from f.map_smul' g y, hγe]
  obtain ⟨A, w, hA, hw, hw1, hwγ⟩ := exists_finset_sum_smul_eq_zero (K := GIndex.E G (c + 1))
    (fun g y v => SimplicialJoin.realization_smul_apply (GIndex.E G (c + 1)) g y v) hE ρ hfree
    (hγ.comp (map_continuous f)) hfe hk
  -- the images of the points under `f`, with the weights of equal images added
  obtain ⟨B, w', hB, hw', hw1', hwγ'⟩ :=
    exists_finset_of_family A f w (fun y hy => (hw y hy).1) hw1 hwγ
  exact ⟨B, w', hB.trans hA, hw', integral_eq_sum_of_sum_smul_eq_zero hγ μ hmean hw1' hwγ'⟩

/-- **Theorem 1.4** of arXiv:2503.19729 for `c`-connected compact spaces and a `G`-invariant
probability measure `μ`: here `∫ γ dμ` is fixed by every `g ∈ G`, hence `0` by freeness. -/
theorem theorem_1_4_invariant {X : Type*} [TopologicalSpace X] [CompactSpace X] {G : Type}
    [Group G] [Finite G] [Nontrivial G] [MulAction G X] [ContinuousConstSMul G X] {c k : ℕ}
    (hX : TopologicalSpace.IsNConnected c X) (ρ : Representation ℝ G (V n))
    (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1) {γ : X → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ g : G, μ.map (fun x => g • x) = μ) (hk : n < k * (c + 2)) :
    ∃ (A : Finset X) (w : X → ℝ), A.card ≤ k ∧ (∀ x ∈ A, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ (a : V n) (b : ℝ), ∫ x, (inner ℝ a (γ x) + b) ∂μ =
        ∑ x ∈ A, w x * (inner ℝ a (γ x) + b) :=
  theorem_1_4 hX ρ hfree hγ hγe μ (integral_eq_zero_of_invariant ρ hfree hγ hγe μ hμ) hk

end ZeroMeanRoots
