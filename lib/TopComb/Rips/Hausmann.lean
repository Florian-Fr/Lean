module

public import TopComb.Nerve.FiberLemma
public import TopComb.Connectivity.CompactSubsets
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Hausmann's theorem: Rips complexes of crushable spaces are contractible

* `TopComb.cwType_realization`: the weak realization of every abstract simplicial complex has CW
  type, with the cells of `AbstractSimplicialComplex.realizationCWComplex` for a well-order of
  the vertices.
* `TopComb.contractibleSpace_realization_of_nullhomotopic`: a weak realization is contractible
  if the realization of its restriction to every finite set of vertices is null-homotopic in it
  (through `TopComb.contractibleSpace_of_isCompact_subset_nullhomotopic`, Whitehead's theorem).
* `TopComb.Rips.IsCrushing`: a crushing of a pseudometric space `X` to a point `o`, after
  J.-C. Hausmann (*On the Vietoris–Rips complexes and a cohomology theory for metric spaces*,
  Ann. of Math. Stud. 138 (1995), p. 177), in the parametrization of arXiv:1602.04131, Lemma 5.1:
  a homotopy `H : X × [0, 1] → X` from the constant map at `o` (time `0`) to the identity
  (time `1`) along which the distance of any two points does not decrease. Hausmann's crushings
  to `o` run in the opposite direction of time and also fix `o`; `IsCrushing` does not require
  `H(o, t) = o`, so its hypothesis is weaker.
* `TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing`: **Hausmann's theorem** (loc.
  cit., (2.3)) for crushings to a point: the Vietoris–Rips complex of a crushable pseudometric
  space is contractible at every positive scale.

The proof of Hausmann's theorem: the realization is weak, so a compact subset uses only finitely
many vertices, a finite set `V`. On `V`, the crushing is uniformly continuous in time, and
the strict distance condition leaves a positive slack on the finitely many faces. For a fine
enough partition `0 = t₀ < ⋯ < t_m = 1` the vertex maps `H(·, t_k)` are simplicial maps from the
Rips complex of `V` to that of `X`, and consecutive ones are contiguous. The straight-line homotopy
joins consecutive ones, so the inclusion of the realization of the Rips complex on `V` is
homotopic to the constant map at `o`.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContinuousMap unitInterval Topology.Homotopy

namespace TopComb

/-! ### Weak realizations -/

section Realization

variable {ι : Type*}

/-- **The weak realization of an abstract simplicial complex has CW type**, for any vertex type:
its cells are the open simplices, enumerated along a well-order of the vertices. -/
theorem cwType_realization (K : AbstractSimplicialComplex ι) :
    TauCeti.CWType (Realization K) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ := K.realizationCWComplex
  infer_instance

attribute [local instance] Classical.decEq

/-- A weak realization with nonempty vertex set is contractible if, for every finite set `V` of
vertices, the realization of the restriction to `V` is null-homotopic in it. -/
theorem contractibleSpace_realization_of_nullhomotopic [Nonempty ι]
    (K : AbstractSimplicialComplex ι)
    (h : ∀ V : Finset ι, (K.restrictInclusion (V : Set ι)).realizationMap.Nullhomotopic) :
    ContractibleSpace (Realization K) := by
  have := cwType_realization K
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nonempty (Realization K) := ⟨vertex K i⟩
  refine contractibleSpace_of_isCompact_subset_nullhomotopic fun s hs => ?_
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hs
  refine ⟨{x | (x.1.support : Set ι) ⊆ (V : Set ι)}, fun x hx => Finset.coe_subset.2 (hV x hx),
    ?_⟩
  let e := K.restrictRealizationHomeomorph (V : Set ι)
  have hcomp : (ContinuousMap.mk (Subtype.val : {x : Realization K |
      (x.1.support : Set ι) ⊆ (V : Set ι)} → Realization K) continuous_subtype_val) =
      (K.restrictInclusion (V : Set ι)).realizationMap.comp
        (e.symm : C({x : Realization K // (x.1.support : Set ι) ⊆ (V : Set ι)}, _)) := by
    refine ContinuousMap.ext fun x => ?_
    change x.1 = (K.restrictInclusion (V : Set ι)).realizationMap (e.symm x)
    rw [← restrictRealizationHomeomorph_apply, Homeomorph.apply_symm_apply]
  rw [hcomp]
  exact (h V).comp_left _

end Realization

/-! ### Crushings and Hausmann's theorem -/

namespace Rips

section Hausmann

variable {X : Type*} [PseudoMetricSpace X]

/-- A **crushing** of a pseudometric space `X` to the point `o` (after Hausmann, p. 177, in the
parametrization of arXiv:1602.04131, Lemma 5.1): a homotopy `H` from the constant map at `o`
(time `0`) to the identity (time `1`) such that the distance of `H(x, t)` and `H(y, t)` does not
decrease in `t`. Hausmann's crushings to `o` run in the opposite direction of time and also fix
`o`; `IsCrushing` does not require `H(o, t) = o`. -/
structure IsCrushing (H : C(X × I, X)) (o : X) : Prop where
  apply_one : ∀ x, H (x, 1) = x
  apply_zero : ∀ x, H (x, 0) = o
  dist_le : ∀ x y : X, ∀ s t : I, s ≤ t → dist (H (x, s)) (H (y, s)) ≤ dist (H (x, t)) (H (y, t))

attribute [local instance] Classical.decEq

/-- A face of the restriction of the Rips complex to `S`: a nonempty set of points of `S` at
pairwise distance below `r`. -/
private theorem mem_restrict_vietorisRips {r : ℝ} {hr : 0 < r} {S : Set X} {ρ : Finset S} :
    ρ ∈ ((vietorisRipsComplex X r hr).restrict S).toPreAbstractSimplicialComplex ↔
      ρ.Nonempty ∧ ∀ a ∈ ρ, ∀ b ∈ ρ, dist (a : X) b < r := by
  rw [restrict_toPreAbstractSimplicialComplex, mem_restrict_iff_map,
    mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff, Finset.map_nonempty]
  refine and_congr_right fun _ => ⟨fun h a ha b hb => h _ (Finset.mem_map_of_mem _ ha) _
    (Finset.mem_map_of_mem _ hb), fun h x hx y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
  exact h a ha b hb

variable {H : C(X × I, X)} {o : X} {r : ℝ} {hr : 0 < r}

/-- The vertex map `H(·, t)` on the points of `S`, a simplicial map from the Rips complex on `S`
to the Rips complex of `X`. -/
private def crushMap (hH : IsCrushing H o) (S : Set X) (t : I) :
    SimplicialMap ((vietorisRipsComplex X r hr).restrict S).toPreAbstractSimplicialComplex
      (vietorisRipsComplex X r hr).toPreAbstractSimplicialComplex where
  toFun a := H (a.1, t)
  map_face' ρ hρ := by
    rw [mem_restrict_vietorisRips] at hρ
    rw [mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff]
    refine ⟨hρ.1.image _, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    refine (hH.dist_le a.1 b.1 t 1 t.2.2).trans_lt ?_
    rw [hH.apply_one, hH.apply_one]
    exact hρ.2 a ha b hb

private theorem crushMap_apply (hH : IsCrushing H o) (S : Set X) (t : I) (a : S) :
    crushMap (hr := hr) hH S t a = H (a.1, t) :=
  rfl

/-- The support of the image of a point of a closed simplex under a realized simplicial map lies
in the image of the simplex. -/
private theorem support_realizationMap_faceInclusion_subset {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (ρ : Face K) (x : StandardSimplex ρ.1) :
    (φ.realizationMap (faceInclusion K ρ x)).1.support ⊆ ρ.1.image φ := by
  rw [SimplicialMap.realizationMap_val, faceInclusion_val]
  exact Finsupp.mapDomain_support.trans
    (Finset.image_subset_image (StandardSimplex.support_subset x))

/-- **Contiguity.** If `H(·, s)` and `H(·, t)` move each point of the finite set `V` by less than
the slack `κ`, and every two points of `V` at distance below `r` are at distance at most `r - κ`,
the two vertex maps have homotopic realizations. -/
private theorem homotopic_crushMap (hH : IsCrushing H o) (V : Finset X) {κ : ℝ}
    (hκ : ∀ a ∈ V, ∀ b ∈ V, dist a b < r → dist a b + κ ≤ r) {s t : I}
    (hst : ∀ a ∈ V, dist (H (a, s)) (H (a, t)) < κ) :
    ((crushMap (hr := hr) hH (V : Set X) s).realizationMap).Homotopic
      (crushMap (hr := hr) hH (V : Set X) t).realizationMap := by
  refine Nerve.homotopic_of_forall_support_subset _ _ fun ρ => ?_
  have hρ : ρ.1 ∈ ((vietorisRipsComplex X r hr).restrict
      (V : Set X)).toPreAbstractSimplicialComplex := ρ.2
  rw [mem_restrict_vietorisRips] at hρ
  -- Cross distances: going back to time `1` does not decrease distances, then move one point.
  have hcross : ∀ u v : I, (∀ a ∈ V, dist (H (a, u)) (H (a, v)) < κ) →
      ∀ a ∈ ρ.1, ∀ b ∈ ρ.1, dist (H ((a : X), u)) (H ((b : X), v)) < r := by
    intro u v huv a ha b hb
    have hab := hρ.2 a ha b hb
    have h1 : dist (H ((a : X), u)) (H ((b : X), u)) ≤ dist (a : X) b := by
      have := hH.dist_le a.1 b.1 u 1 u.2.2
      rwa [hH.apply_one, hH.apply_one] at this
    calc dist (H ((a : X), u)) (H ((b : X), v))
        ≤ dist (H ((a : X), u)) (H ((b : X), u)) + dist (H ((b : X), u)) (H ((b : X), v)) :=
          dist_triangle _ _ _
      _ < dist (a : X) b + κ := add_lt_add_of_le_of_lt h1 (huv b b.2)
      _ ≤ r := hκ a a.2 b b.2 hab
  have hts : ∀ a ∈ V, dist (H (a, t)) (H (a, s)) < κ := fun a ha => by
    rw [dist_comm]
    exact hst a ha
  refine ⟨ρ.1.image (crushMap (hr := hr) hH (V : Set X) s) ∪
    ρ.1.image (crushMap (hr := hr) hH (V : Set X) t), ?_, fun x =>
    ⟨(support_realizationMap_faceInclusion_subset _ ρ x).trans Finset.subset_union_left,
      (support_realizationMap_faceInclusion_subset _ ρ x).trans Finset.subset_union_right⟩⟩
  rw [mem_vietorisRipsComplex_iff]
  refine ⟨(hρ.1.image _).mono Finset.subset_union_left, fun x hx y hy => ?_⟩
  have hsame : ∀ u : I, ∀ a ∈ ρ.1, ∀ b ∈ ρ.1, dist (H ((a : X), u)) (H ((b : X), u)) < r := by
    intro u a ha b hb
    have := hH.dist_le a.1 b.1 u 1 u.2.2
    rw [hH.apply_one, hH.apply_one] at this
    exact this.trans_lt (hρ.2 a ha b hb)
  rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy <;>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx <;> obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  · exact hsame s a ha b hb
  · exact hcross s t hst a ha b hb
  · exact hcross t s hts a ha b hb
  · exact hsame t a ha b hb

/-- **Hausmann's theorem** (J.-C. Hausmann, *On the Vietoris–Rips complexes and a cohomology
theory for metric spaces*, (2.3), for crushings to a point): the Vietoris–Rips complex of a
crushable pseudometric space is contractible at every positive scale. -/
theorem contractibleSpace_vietorisRipsComplex_of_isCrushing (hH : IsCrushing H o) (r : ℝ)
    (hr : 0 < r) : ContractibleSpace (Realization (vietorisRipsComplex X r hr)) := by
  have : Nonempty X := ⟨o⟩
  refine contractibleSpace_realization_of_nullhomotopic _ fun V => ?_
  -- The slack of the strict distance condition on `V`.
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ > 0, ∀ a ∈ V, ∀ b ∈ V, dist a b < r → dist a b + κ ≤ r := by
    let T := (V ×ˢ V).filter (fun p : X × X => dist p.1 p.2 < r)
    by_cases hT : T.Nonempty
    · obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun p => dist p.1 p.2) hT
      refine ⟨r - dist p.1 p.2, sub_pos.2 (Finset.mem_filter.1 hp).2, fun a ha b hb hab => ?_⟩
      have := hmax (a, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩)
      linarith
    · exact ⟨1, one_pos, fun a ha b hb hab =>
        absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩ hT⟩
  -- Uniform continuity in time on the finite set `V`.
  let g : I → (↥(V : Set X) → X) := fun t a => H (a.1, t)
  have hg : Continuous g :=
    continuous_pi fun a => H.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) κ hκ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  let m : ℝ := n + 1
  have hm : 0 < m := by positivity
  let τ : ℕ → I := fun k => Set.projIcc 0 1 zero_le_one (k / m)
  have hτ0 : τ 0 = 0 := by
    simp only [τ, Nat.cast_zero, zero_div]
    exact Set.projIcc_left _
  have hτm : τ (n + 1) = 1 := by
    simp only [τ, m, Nat.cast_add, Nat.cast_one]
    rw [div_self hm.ne']
    exact Set.projIcc_right _
  have hstep : ∀ k, ∀ a ∈ V, dist (H (a, τ k)) (H (a, τ (k + 1))) < κ := by
    intro k a ha
    refine lt_of_le_of_lt (dist_le_pi_dist (g (τ k)) (g (τ (k + 1))) ⟨a, ha⟩) (hgη ?_)
    rw [Subtype.dist_eq, Real.dist_eq]
    refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans_lt ?_
    rw [show (k : ℝ) / m - ((k + 1 : ℕ) : ℝ) / m = -(1 / m) by push_cast; ring, abs_neg,
      abs_of_pos (by positivity)]
    exact hn
  -- Chain of contiguous maps from the constant map at `o` to the inclusion.
  have hchain : ∀ k, ((crushMap (hr := hr) hH (V : Set X) (τ k)).realizationMap).Homotopic
      (crushMap (hr := hr) hH (V : Set X) (τ 0)).realizationMap := by
    intro k
    induction k with
    | zero => exact ContinuousMap.Homotopic.refl _
    | succ k ih =>
      exact (homotopic_crushMap hH V hκle (hstep k)).symm.trans ih
  have hincl : (crushMap (hr := hr) hH (V : Set X) (τ (n + 1))).realizationMap =
      ((vietorisRipsComplex X r hr).restrictInclusion (V : Set X)).realizationMap := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val]
    congr 1
    funext a
    rw [crushMap_apply, coe_restrictInclusion, hτm, hH.apply_one]
  have hconst : (crushMap (hr := hr) hH (V : Set X) (τ 0)).realizationMap =
      ContinuousMap.const _ (vertex (vietorisRipsComplex X r hr) o) := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    rw [SimplicialMap.realizationMap_val, ContinuousMap.const_apply, vertex_val]
    have hfun : ⇑(crushMap (hr := hr) hH (V : Set X) (τ 0)) = fun _ => o := by
      funext a
      rw [crushMap_apply, hτ0, hH.apply_zero]
    rw [hfun]
    ext w
    have hsum := Realization.sum_eq_one _ x
    by_cases hw : o = w
    · subst hw
      simpa [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Finsupp.sum] using hsum
    · simp [Finsupp.mapDomain, Finsupp.sum_apply, hw]
  refine ⟨vertex (vietorisRipsComplex X r hr) o, ?_⟩
  rw [← hincl, ← hconst]
  exact hchain (n + 1)

end Hausmann

end Rips

end TopComb
