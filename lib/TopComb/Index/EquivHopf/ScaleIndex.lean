module

public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Local index and positive rescaling

The interpolation between a map and a pointwise positive multiple fixes
the zero set. The local index is therefore unchanged. This applies to the
normal models for the cylinder in Kushkuley and Balanov, Chapter 3.
-/

@[expose] public section

open Filter Set Topology TauCeti Module unitInterval

namespace TopComb.EquivHopf

variable {M X E A : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {p : ℕ}

section Homotopy

variable [TopologicalSpace X] [T2Space X] [ChartedSpace A X]
  (s : HomologicalOrientation M E p) (u : HomologicalOrientation X A p)
  (he : finrank ℝ E = p) (ha : finrank ℝ A = p)

include he ha in
/-- The local index is unchanged by a homotopy with fixed fibre on
a neighbourhood. In the isolated case the homotopy restricted to that
neighbourhood has compact fibre, and in the other case both indices vanish. -/
theorem localIndex_eq_of_homotopy_fibre {f g : C(M, X)}
    (H : f.Homotopy g) (x : M)
    (h : ∀ᶠ z in 𝓝 x, ∀ t, H (t, z) = f x ↔ f z = f x) :
    s.localIndex u f x = s.localIndex u g x := by
  have hg₀ (z : M) (hz : ∀ t, H (t, z) = f x ↔ f z = f x) (hf : f z = f x) :
      g z = f x := (H.map_one_left z).symm.trans ((hz 1).mpr hf)
  have hg : g x = f x := hg₀ x h.self_of_nhds rfl
  by_cases hx : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x
  swap
  · have hx' : ∃ᶠ z in 𝓝[≠] x, f z = f x := hx
    have hy : ∃ᶠ z in 𝓝[≠] x, g z = g x :=
      (hx'.and_eventually (eventually_nhdsWithin_of_eventually_nhds h)).mono fun z hz =>
        (hg₀ z hz.2 hz.1).trans hg.symm
    rw [s.localIndex_of_frequently_eq u f hx', s.localIndex_of_frequently_eq u g hy]
  obtain ⟨U, hU, ho, hxU⟩ := eventually_nhds_iff.mp (h.and (eventually_nhdsWithin_iff.mp hx))
  let _ : ChartedSpace E U := TopologicalSpace.Opens.instChartedSpace ⟨U, ho⟩
  let a : U := ⟨x, hxU⟩
  have hfU (z : U) (hz : f z = f x) : z = a :=
    Subtype.ext (by_contra fun hne => (hU z z.2).2 hne hz)
  let D : (f.restrict U).Homotopy (g.restrict U) :=
    { toFun := fun t => H (t.1, t.2.val)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => H.map_zero_left z
      map_one_left := fun z => H.map_one_left z }
  have hD : IsCompact (D ⁻¹' {f x}) := by
    refine (isCompact_univ.prod (isCompact_singleton (x := a))).of_isClosed_subset
      (isClosed_singleton.preimage D.continuous) fun t ht =>
        ⟨mem_univ _, hfU t.2 (((hU t.2 t.2.2).1 t.1).mp ht)⟩
  have he₀ : f.restrict U ⁻¹' {f x} = {a} :=
    Subset.antisymm (fun z hz => hfU z hz) (singleton_subset_iff.mpr rfl)
  have he₁ : g.restrict U ⁻¹' {f x} = {a} := by
    refine Subset.antisymm (fun z hz => hfU z ?_) (singleton_subset_iff.mpr hg)
    exact ((hU z z.2).1 1).mp ((H.map_one_left z).trans hz)
  have hi := ho.isOpenEmbedding_subtypeVal
  have hr (F : C(M, X)) : (s.comap hi).localIndex u (F.restrict U) a = s.localIndex u F x := by
    have hh := HomologicalOrientation.localIndex_comap ha s u hi IsOpenEmbedding.id
      (f := F.restrict U) (g := F) (x := a) (Eventually.of_forall fun _ => rfl)
    rwa [u.comap_id] at hh
  have hdeg := (s.comap hi).localDegree_eq_of_homotopy_of_isCompact u he ha D hD
  rwa [(s.comap hi).localDegree_eq_localIndex u he ha _ he₀,
    (s.comap hi).localDegree_eq_localIndex u he ha _ he₁, hr, hr] at hdeg

end Homotopy

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace A X]
  (s : HomologicalOrientation M E p) (u : HomologicalOrientation X A p)
  (he : finrank ℝ E = p) (ha : finrank ℝ A = p)

include he ha

/-- If two maps lie on the same positive ray near a zero, their local
indices agree. No continuity of the rescaling factor is needed. -/
theorem localIndex_eq_of_eventually_pos_smul (f g : C(M, X)) (x : M) (hfx : f x = 0)
    (h : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧ g y = r • f y) :
    s.localIndex u g x = s.localIndex u f x := by
  let H : f.Homotopy g :=
    { toFun := fun t => (1 - (t.1 : ℝ)) • f t.2 + (t.1 : ℝ) • g t.2
      continuous_toFun := by fun_prop
      map_zero_left := by simp
      map_one_left := by simp }
  symm
  apply localIndex_eq_of_homotopy_fibre s u he ha H
  filter_upwards [h] with y hy
  obtain ⟨r, hr, hry⟩ := hy
  intro t
  have hp : 0 < 1 - (t : ℝ) + t * r := by
    rcases t.property.1.eq_or_lt with heq | ht
    · rw [← heq, sub_zero, zero_mul, add_zero]
      exact one_pos
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hr)
  change (1 - (t : ℝ)) • f y + (t : ℝ) • g y = _ ↔ _
  rw [hfx, hry, ← mul_smul, ← add_smul, smul_eq_zero, or_iff_right hp.ne']

/-- Multiplication by a positive continuous function preserves the local index at a zero. -/
theorem localIndex_smul_of_pos (c : C(M, ℝ)) (hc : ∀ y, 0 < c y) (f : C(M, X))
    (x : M) (hfx : f x = 0) : s.localIndex u (c • f) x = s.localIndex u f x :=
  localIndex_eq_of_eventually_pos_smul s u he ha f (c • f) x hfx
    (Eventually.of_forall fun y => ⟨c y, hc y, rfl⟩)

end TopComb.EquivHopf
