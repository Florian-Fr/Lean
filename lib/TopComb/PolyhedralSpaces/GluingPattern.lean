module

public import TopComb.PolyhedralSpaces.CellAtlas

/-!
# Spaces glued from cells in finitely many ways

A *gluing pattern* for a family of shapes `D t` consists of a finite set of types `t` and, for any
two types, of a finite set of partial isometries between the shapes. An atlas of cells has this
pattern if all its cells have one of the types and if all its changes of charts belong to the
pattern. The number of the cells may be infinite. If the shapes are compact, then the following
constants depend on the pattern only, or the statements hold for every atlas with the pattern.

* `GluingPattern.eventually_isStarRadius`: every point of a shape has a star radius that is valid at
  all points of glued spaces that correspond to it.
* `CellAtlas.HasPattern.emetricSpace`: the glued semi-metric is a metric.
* `CellAtlas.HasPattern.completeSpace`: the glued space is complete.
* `CellAtlas.HasPattern.joined_of_forall_lt`: for each `n` the infimum of the lengths of the strings
  with `n` steps between two points is attained.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal Topology

namespace TopComb.PolyhedralSpaces

/-- A **gluing pattern** for the shapes `D t ⊆ X t`: finitely many types, and for any two types
finitely many partial isometries between the shapes, given by their graphs, with closed domains and
closed images. -/
structure GluingPattern {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)]
    (D : ∀ t, Set (X t)) where
  /-- The types that occur. -/
  types : Set T
  finite_types : types.Finite
  /-- The partial isometries between two shapes. -/
  rel : ∀ s t, Set (Set (X s × X t))
  finite_rel : ∀ s t, (rel s t).Finite
  subset_prod : ∀ {s t} {R}, R ∈ rel s t → R ⊆ D s ×ˢ D t
  dist_eq : ∀ {s t} {R}, R ∈ rel s t → ∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R →
    dist p p' = dist q q'
  isClosed_fst : ∀ {s t} {R}, R ∈ rel s t → IsClosed (Prod.fst '' R)
  isClosed_snd : ∀ {s t} {R}, R ∈ rel s t → IsClosed (Prod.snd '' R)

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*}

namespace GluingPattern

variable (𝓡 : GluingPattern D) {s t : T} {R : Set (X s × X t)}

theorem isClosed (hR : R ∈ 𝓡.rel s t) : IsClosed R := by
  refine IsSeqClosed.isClosed fun z w hz hw => ?_
  have h1 : Tendsto (fun n => (z n).1) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hw
  have h2 : Tendsto (fun n => (z n).2) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hw
  obtain ⟨⟨p, q⟩, hpq, hp⟩ : w.1 ∈ Prod.fst '' R :=
    (𝓡.isClosed_fst hR).mem_of_tendsto h1 (Eventually.of_forall fun n => mem_image_of_mem _ (hz n))
  have h3 : Tendsto (fun n => (z n).2) atTop (𝓝 q) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h := tendsto_iff_dist_tendsto_zero.1 h1
    refine h.congr fun n => ?_
    rw [← show p = w.1 from hp]
    exact 𝓡.dist_eq hR (hz n) hpq
  have : w = (p, q) := Prod.ext hp.symm (tendsto_nhds_unique h2 h3)
  rwa [this]

/-- The **positions** of a point `u` of the shape `D t` in the shapes of the pattern: the points
that correspond to `u` under a partial isometry of the pattern. -/
def positions (u : X t) : Set (Σ s, X s) :=
  {q | q.1 ∈ 𝓡.types ∧ ∃ R ∈ 𝓡.rel t q.1, (u, q.2) ∈ R}

theorem finite_positions (u : X t) : (𝓡.positions u).Finite := by
  refine Set.Finite.subset (𝓡.finite_types.biUnion fun s _ => (𝓡.finite_rel t s).biUnion
    (t := fun R => Sigma.mk s '' {v | (u, v) ∈ R}) fun R hR => Finite.image _ ?_) ?_
  · refine Set.Subsingleton.finite fun v hv v' hv' => dist_eq_zero.1 ?_
    exact (𝓡.dist_eq hR hv hv').symm.trans (dist_self u)
  · rintro ⟨s, v⟩ ⟨hs, R, hR, h⟩
    exact mem_biUnion hs (mem_biUnion hR ⟨v, h, rfl⟩)

theorem mem_of_mem_positions {u : X t} {q : Σ s, X s} (h : q ∈ 𝓡.positions u) : q.2 ∈ D q.1 := by
  obtain ⟨-, R, hR, h⟩ := h
  exact (𝓡.subset_prod hR h).2

/-- The number `ε` is a star radius of the pattern at a point `u` of a shape: if the domain of a
partial isometry comes closer than `ε` to a position of `u`, then it contains this position. -/
def IsStarRadius (u : X t) (ε : ℝ) : Prop :=
  ∀ q ∈ 𝓡.positions u, ∀ s ∈ 𝓡.types, ∀ R ∈ 𝓡.rel q.1 s, ∀ p ∈ Prod.fst '' R,
    dist q.2 p < ε → q.2 ∈ Prod.fst '' R

/-- All sufficiently small positive numbers are star radii. -/
theorem eventually_isStarRadius (u : X t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 𝓡.IsStarRadius u ε := by
  refine (𝓡.finite_positions u).eventually_all.2 fun q hq =>
    𝓡.finite_types.eventually_all.2 fun s _ => (𝓡.finite_rel q.1 s).eventually_all.2 fun R hR => ?_
  by_cases hmem : q.2 ∈ Prod.fst '' R
  · exact Eventually.of_forall fun _ _ _ _ => hmem
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (𝓡.isClosed_fst hR).isOpen_compl q.2 hmem
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ p hp hd
    exact absurd hp (hball (Metric.mem_ball'.2 (hd.trans hδ.2)))

/-- Different positions of a point in the same shape have a positive distance. -/
theorem eventually_dist_positions (u : X t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (s : T) (v v' : X s),
    ⟨s, v⟩ ∈ 𝓡.positions u → ⟨s, v'⟩ ∈ 𝓡.positions u → dist v v' < ε → v = v' := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ 𝓡.positions u, ∀ q' ∈ 𝓡.positions u,
      ∀ h : q.1 = q'.1, dist (h ▸ q.2) q'.2 < ε → q = q' := by
    refine (𝓡.finite_positions u).eventually_all.2 fun q _ =>
      (𝓡.finite_positions u).eventually_all.2 fun q' _ => ?_
    obtain ⟨s, v⟩ := q
    obtain ⟨s', v'⟩ := q'
    by_cases hs : s = s'
    · subst hs
      by_cases hv : v = v'
      · subst hv
        exact Eventually.of_forall fun _ _ _ => rfl
      · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 hv)] with ε hε _ hd
        exact absurd hd (not_lt.2 hε.2.le)
    · exact Eventually.of_forall fun _ h => absurd h hs
  filter_upwards [h] with ε hε s v v' hv hv' hd
  exact eq_of_heq (Sigma.mk.inj (hε _ hv _ hv' rfl hd)).2

end GluingPattern

namespace CellAtlas

variable (C : CellAtlas P D A)

/-- An atlas **has the gluing pattern** `𝓡` if the types of its cells and its changes of charts
belong to `𝓡`. -/
structure HasPattern (𝓡 : GluingPattern D) : Prop where
  mem_types : ∀ {t}, A t → t ∈ 𝓡.types
  trans_mem : ∀ {s t} (a : A s) (b : A t), C.trans a b ∈ 𝓡.rel s t

variable {C} {𝓡 : GluingPattern D} {s t : T} {a : A s} {b : A t} {p : X s} {q : X t} {x y : P}
  {ε L : ℝ} {n : ℕ}

namespace HasPattern

variable (h : C.HasPattern 𝓡)
include h

theorem mem_positions (ha : C.Carries a p x) (hb : C.Carries b q x) :
    ⟨t, q⟩ ∈ 𝓡.positions p :=
  ⟨h.mem_types b, _, h.trans_mem a b, ha.mem_trans hb⟩

theorem isStarRadius (hε : 𝓡.IsStarRadius p ε) (ha : C.Carries a p x) : C.IsStarRadius x ε := by
  intro r r' c d u u' v y hu hu' hv hd
  obtain ⟨⟨w, w'⟩, hw, hwu⟩ := hε ⟨r, u⟩ (h.mem_positions ha hu) r' (h.mem_types d) _
    (h.trans_mem c d) u' ⟨(u', v), hu'.mem_trans hv, rfl⟩ hd
  have hwu : w = u := hwu
  exact ⟨w', hu.trans_right (hwu ▸ hw)⟩

theorem exists_isStarRadius (x : P) : ∃ ε > 0, C.IsStarRadius x ε := by
  obtain ⟨t, a, p, ha⟩ := C.exists_eq_carries x
  obtain ⟨ε, hε, h0⟩ := ((𝓡.eventually_isStarRadius p).and self_mem_nhdsWithin).exists
  exact ⟨ε, h0, h.isStarRadius hε ha⟩

variable [PseudoEMetricSpace P] (hC : C.IsGlued)
include hC

/-- The semi-metric that is glued from finitely many compact shapes in finitely many ways is a
metric. -/
theorem eq_of_edist_eq_zero (hxy : edist x y = 0) : x = y := by
  obtain ⟨ε, hε, hx⟩ := h.exists_isStarRadius x
  exact hx.eq_of_edist_eq_zero hC hε hxy

/-- The glued semi-metric as an extended metric. -/
@[instance_reducible] def emetricSpace : EMetricSpace P :=
  C.emetricSpace hC h.exists_isStarRadius

/-- **Completeness** (M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999,
Theorem I.7.13): a space that is glued from finitely many compact shapes in finitely many ways is
complete. -/
theorem completeSpace (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) : CompleteSpace P := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- infinitely many points lie in cells of the same type
  obtain ⟨t, ht, hinf⟩ : ∃ t ∈ 𝓡.types, 
      {n | ∃ (a : A t) (p : X t), C.Carries a p (u n)}.Infinite := by
    by_contra! hcon
    refine (𝓡.finite_types.biUnion hcon).not_infinite ?_
    convert infinite_univ (α := ℕ)
    refine eq_univ_of_forall fun n => ?_
    obtain ⟨t, a, p, hp⟩ := C.exists_eq_carries (u n)
    exact mem_biUnion (h.mem_types a) ⟨a, p, hp⟩
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  choose a p hp using hφ'
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := (hD t ht).tendsto_subseq fun n => (hp n).mem
  choose y hy using fun n => C.exists_carries hq (a (ψ n))
  have hdist : Tendsto (fun n => edist (u (φ (ψ n))) (y n)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.1 hlim)
    rw [ENNReal.ofReal_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => hC.edist_le_dist (hp (ψ n)) (hy n)
  have hsub : CauchySeq (u ∘ φ ∘ ψ) := hu.comp_tendsto (hφ.comp hψ).tendsto_atTop
  -- the points `y n` are equal for large `n`
  obtain ⟨ε, ⟨hε, hδ⟩, h0⟩ := (((𝓡.eventually_isStarRadius q).and
    (𝓡.eventually_dist_positions q)).and self_mem_nhdsWithin).exists
  have h0 : 0 < ε := h0
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, y n = y N := by
    have hε3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by linarith)
    obtain ⟨N₁, hN₁⟩ := EMetric.cauchySeq_iff.1 hsub _ hε3
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hdist.eventually_lt_const hε3)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hm := le_max_right N₁ N₂
    have hmn := hN₁ _ (le_max_left N₁ N₂) n (le_of_max_le_left hn)
    generalize max N₁ N₂ = m at hm hmn ⊢
    have hlt : edist (y m) (y n) < ENNReal.ofReal ε := by
      calc edist (y m) (y n) ≤ edist (y m) (u (φ (ψ m))) + edist (u (φ (ψ m))) (u (φ (ψ n))) +
            edist (u (φ (ψ n))) (y n) := edist_triangle4 _ _ _ _
        _ < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
            refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ hmn) (hN₂ n (le_of_max_le_right hn))
            rw [edist_comm]
            exact hN₂ m hm
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
    have hstar := h.isStarRadius hε (hy m)
    obtain ⟨q', hq'⟩ := hstar.exists_carries_of_edist_lt hC hlt (hy n)
    have h1 := hstar.edist_eq hC hlt hq' (hy n)
    have h2 : q' = q := hδ t q' q (h.mem_positions (hy m) hq') (h.mem_positions (hy m) (hy m))
      ((ENNReal.ofReal_lt_ofReal_iff h0).1 (h1 ▸ hlt))
    rw [h2] at hq'
    exact (hy n).eq hq'
  refine ⟨y N, tendsto_nhds_of_cauchySeq_of_subseq hu (hφ.comp hψ).tendsto_atTop ?_⟩
  refine EMetric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hdist.eventually_lt_const hδ)
  refine ⟨max M N, fun n hn => ?_⟩
  rw [← hN n (le_of_max_le_right hn)]
  exact hM n (le_of_max_le_left hn)

end HasPattern

/-! ### Strings with a given number of steps -/

/-- The positions of the points of the cell `a` that are joined to `y` by a string with `n` steps,
with the possible lengths. -/
private def reach (C : CellAtlas P D A) (y : P) (n : ℕ) (a : A t) : Set (X t × ℝ) :=
  {w | ∃ z, C.Carries a w.1 z ∧ C.Joined n z y w.2}

/-- One step in a shape after a change of charts. -/
private def stepSet (R : Set (X s × X t)) (U : Set (X t × ℝ)) : Set (X s × ℝ) :=
  {w | ∃ p q, (w.1, p) ∈ R ∧ (q, w.2 - dist p q) ∈ U}

private theorem isClosed_stepSet {R : Set (X s × X t)} {U : Set (X t × ℝ)} (hR : IsClosed R)
    (hU : IsClosed U) (hD : IsCompact (D t)) (hRD : R ⊆ D s ×ˢ D t)
    (hUD : U ⊆ D t ×ˢ univ) : IsClosed (stepSet R U) := by
  have := isCompact_iff_compactSpace.1 hD
  let Z : Set ((X s × ℝ) × (D t × D t)) :=
    {w | (w.1.1, (w.2.1 : X t)) ∈ R ∧ ((w.2.2 : X t), w.1.2 - dist (w.2.1 : X t) w.2.2) ∈ U}
  have hZ : IsClosed Z := by
    refine (hR.preimage (by fun_prop)).inter (hU.preimage (by fun_prop))
  convert isClosedMap_fst_of_compactSpace Z hZ
  ext w
  constructor
  · rintro ⟨p, q, hp, hq⟩
    exact ⟨(w, ⟨p, (hRD hp).2⟩, ⟨q, (hUD hq).1⟩), ⟨hp, hq⟩, rfl⟩
  · rintro ⟨⟨w', p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact ⟨p, q, hp, hq⟩

private theorem reach_succ (y : P) (n : ℕ) (a : A t) : reach C y (n + 1) a =
    ⋃₀ {S | ∃ (s : T) (b : A s), S = stepSet (C.trans a b) (reach C y n b)} := by
  ext ⟨w, L⟩
  constructor
  · rintro ⟨z, hz, s, b, p, q, z', hp, hq, h⟩
    exact ⟨_, ⟨s, b, rfl⟩, p, q, hz.mem_trans hp, z', hq, h⟩
  · rintro ⟨_, ⟨s, b, rfl⟩, p, q, ⟨z, hz, hp⟩, z', hq, h⟩
    exact ⟨z, hz, s, b, p, q, z', hp, hq, h⟩

private theorem HasPattern.finite_and_isClosed_reach (h : C.HasPattern 𝓡)
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) (y : P) (n : ℕ) (t : T) :
    (range fun a : A t => reach C y n a).Finite ∧ ∀ a : A t, IsClosed (reach C y n a) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨s, b, v, hb⟩ := C.exists_eq_carries y
    have key (a : A t) : reach C y 0 a = {w | (v, w) ∈ C.trans b a} ×ˢ Ici 0 := by
      ext ⟨w, L⟩
      constructor
      · rintro ⟨z, hz, rfl, hL⟩
        exact ⟨hb.mem_trans hz, hL⟩
      · rintro ⟨hw, hL⟩
        exact ⟨y, hb.trans_right hw, rfl, hL⟩
    constructor
    · refine ((𝓡.finite_rel s t).image fun R => {w | (v, w) ∈ R} ×ˢ Ici (0 : ℝ)).subset ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨_, h.trans_mem b a, (key a).symm⟩
    · intro a
      rw [key]
      exact ((𝓡.isClosed (h.trans_mem b a)).preimage (by fun_prop)).prod isClosed_Ici
  | succ n ih =>
    let 𝒢 : Set (Set (X t × ℝ)) := ⋃ s ∈ 𝓡.types,
      image2 stepSet (𝓡.rel t s) (range fun b : A s => reach C y n b)
    have h𝒢 : 𝒢.Finite := 𝓡.finite_types.biUnion fun s _ => (𝓡.finite_rel t s).image2 _ (ih s).1
    have hsub (a : A t) :
        {S | ∃ (s : T) (b : A s), S = stepSet (C.trans a b) (reach C y n b)} ⊆ 𝒢 := by
      rintro _ ⟨s, b, rfl⟩
      exact mem_biUnion (h.mem_types b) ⟨_, h.trans_mem a b, _, ⟨b, rfl⟩, rfl⟩
    constructor
    · refine (h𝒢.finite_subsets.image sUnion).subset ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hsub a, (reach_succ y n a).symm⟩
    · intro a
      rw [reach_succ]
      refine (h𝒢.subset (hsub a)).isClosed_sUnion ?_
      rintro _ ⟨s, b, rfl⟩
      refine isClosed_stepSet (𝓡.isClosed (h.trans_mem a b)) ((ih s).2 b)
        (hD s (h.mem_types b)) (𝓡.subset_prod (h.trans_mem a b)) ?_
      rintro ⟨w, L⟩ ⟨z, hz, -⟩
      exact ⟨hz.mem, mem_univ _⟩

/-- **The minimum over strings with `n` steps is attained** (M. R. Bridson, A. Haefliger, *Metric
Spaces of Non-Positive Curvature*, 1999, Section I.7): in a space that is glued from finitely many
compact shapes in finitely many ways, if there are strings with `n` steps between two points of all
lengths greater than `L`, then there is one of length `L`. -/
theorem HasPattern.joined_of_forall_lt (h : C.HasPattern 𝓡)
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) (hL : ∀ L' > L, C.Joined n x y L') :
    C.Joined n x y L := by
  obtain ⟨t, a, p, hp⟩ := C.exists_eq_carries x
  have hcl := ((h.finite_and_isClosed_reach hD y n t).2 a).preimage
    (f := fun L : ℝ => (p, L)) (by fun_prop)
  have hmem : L ∈ closure (Ioi L) := by simp
  have hsub : Ioi L ⊆ (fun L : ℝ => (p, L)) ⁻¹' reach C y n a :=
    fun L' hL' => ⟨x, hp, hL L' hL'⟩
  obtain ⟨z, hz, h⟩ := closure_minimal hsub hcl hmem
  exact hp.eq hz ▸ h

end CellAtlas

end TopComb.PolyhedralSpaces
