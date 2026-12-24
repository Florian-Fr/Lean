module

public import TopComb.Probability.RandomGraph.InducedLimits
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.Covering.JoinSphereHomeomorph
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.CategoryTheory.Retract

/-!
# A sphere retract of a random clique complex

M. Kahle, *Topology of random clique complexes*, Discrete Math. 309 (2009), 1658–1671,
Theorem 3.5. If `np^k → ∞` and `np^{k+1} → 0`, with high probability the clique complex of
`G(n,p)` retracts onto a `k`-sphere. Its reduced integral homology in degree `k` is nonzero
and contains a direct summand isomorphic to `ℤ`. This includes the power law `p = n^{-α}`
with `k ≥ 1` and `1/(k+1) < α < 1/k`.

The graph of the cross-polytope has two vertices on each of `k+1` axes. The second-moment
theorem `whp_exists_induced_free_of_limits` gives an induced copy in which every outside vertex misses
a vertex of the positive facet. Send each outside vertex to the negative vertex on such an
axis, fixing the copy. This gives a simplicial retraction. Its realization gives the
topological retraction and hence the homology conclusion.
-/

@[expose] public section

noncomputable section

open scoped Classical
open Finset SimpleGraph PreAbstractSimplicialComplex CategoryTheory.Limits

namespace TopComb.RandomGraph.Kahle

open JoinSphere

variable {k : ℕ} {V : Type}

/-- Signed axes of the `(k+1)`-dimensional cross-polytope. Sign `0` is positive. -/
abbrev Signed (k : ℕ) := Vert 2 (k + 1)

/-- An induced cross-polytope graph for which each outside vertex misses a positive vertex. -/
def FreeCopy (G : SimpleGraph V) (f : Signed k ↪ V) : Prop :=
  (∀ x y, G.Adj (f x) (f y) ↔ x.1 ≠ y.1) ∧
  ∀ v, v ∉ Set.range f → ∃ j, ¬ G.Adj v (f ⟨j, 0⟩)

private theorem same_axis {σ : Finset (Signed k)} (hσ : σ ∈ joinSphereCx 2 (k + 1) k)
    {x y : Signed k} (hx : x ∈ σ) (hy : y ∈ σ) (he : x.1 = y.1) : x = y := by
  obtain ⟨i, u⟩ := x
  obtain ⟨j, v⟩ := y
  change i = j at he
  subst j
  obtain ⟨t, ht⟩ := (mem_joinSphereCx.1 hσ).2.1 i
  have hu : u ≠ t := fun h => ht (h ▸ hx)
  have hv : v ≠ t := fun h => ht (h ▸ hy)
  have htwo : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
  rw [htwo u v t hu hv]

variable {G : SimpleGraph V} {f : Signed k ↪ V}

/-- A choice of antipodes of missed positive vertices gives a left inverse of the copy.
Each positive vertex has exactly one preimage and every preimage of its antipode is
nonadjacent to that preimage. -/
private theorem FreeCopy.vertex_retraction (h : FreeCopy G f) :
    ∃ r : V → Signed k, Function.LeftInverse r f ∧
      (∀ v, (r v).2 = 0 → v = f (r v)) ∧
      ∀ v, (r v).2 = 1 → ¬ G.Adj v (f ⟨(r v).1, 0⟩) := by
  have hex : ∀ v, ∃ w : Signed k, (∀ x, f x = v → w = x) ∧
      (w.2 = 0 → v = f w) ∧ (w.2 = 1 → ¬ G.Adj v (f ⟨w.1, 0⟩)) := by
    intro v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hv
      exact ⟨x, fun _ hx => f.injective hx.symm, fun _ => rfl,
        fun _ ha => (h.1 _ _).1 ha rfl⟩
    · obtain ⟨j, hj⟩ := h.2 v hv
      exact ⟨⟨j, 1⟩, fun x hx => (hv ⟨x, hx⟩).elim, fun he => (one_ne_zero he).elim,
        fun _ => hj⟩
  choose r hr hpos hneg using hex
  exact ⟨r, fun x => hr _ x rfl, hpos, hneg⟩

/-- The inclusion and the collapse onto the induced sphere are simplicial maps. -/
theorem FreeCopy.simplicial_retraction (h : FreeCopy G f) :
    ∃ (i : SimplicialMap (joinSphereCx 2 (k + 1) k).toPreAbstractSimplicialComplex
          G.cliqueComplex.toPreAbstractSimplicialComplex)
      (q : SimplicialMap G.cliqueComplex.toPreAbstractSimplicialComplex
          (joinSphereCx 2 (k + 1) k).toPreAbstractSimplicialComplex),
      (∀ x, i x = f x) ∧ q.comp i = SimplicialMap.id _ := by
  obtain ⟨r, hr, hpos, hneg⟩ := h.vertex_retraction
  have hi : ∀ ⦃σ : Finset (Signed k)⦄, σ ∈ joinSphereCx 2 (k + 1) k →
      σ.image f ∈ G.cliqueComplex := by
    intro σ hσ
    refine mem_cliqueComplex_iff.2 ⟨(mem_joinSphereCx.1 hσ).1.image _, ?_⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (show x ∈ σ.image f from hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (show y ∈ σ.image f from hy)
    exact (h.1 a b).2 fun he => hne (congrArg f (same_axis hσ ha hb he))
  have hq : ∀ ⦃σ : Finset V⦄, σ ∈ G.cliqueComplex →
      σ.image r ∈ joinSphereCx 2 (k + 1) k := by
    intro σ hσ
    obtain ⟨hne, hcl⟩ := mem_cliqueComplex_iff.1 hσ
    have hmiss : ∀ j, ∃ t, (⟨j, t⟩ : Signed k) ∉ σ.image r := by
      intro j
      by_cases hj : (⟨j, 0⟩ : Signed k) ∈ σ.image r
      · refine ⟨1, fun hj' => ?_⟩
        obtain ⟨x, hx, hx'⟩ := mem_image.1 hj
        obtain ⟨y, hy, hy'⟩ := mem_image.1 hj'
        have hp := hpos x (by rw [hx'])
        have hn := hneg y (by rw [hy'])
        rw [hx'] at hp
        rw [hy'] at hn
        have hne' : y ≠ x := by
          intro he
          subst y
          rw [hx'] at hy'
          exact zero_ne_one (congrArg (fun a : Signed k => a.2) hy')
        exact hn (hp ▸ hcl hy hx hne')
      · exact ⟨0, hj⟩
    exact mem_joinSphereCx.2 ⟨hne.image _, hmiss,
      by simpa using card_le_of_forall_exists_not_mem hmiss⟩
  refine ⟨⟨f, hi⟩, ⟨r, hq⟩, fun _ => rfl, ?_⟩
  refine DFunLike.ext _ _ fun x => ?_
  rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
  exact hr x

/-- A free induced copy yields an actual retraction onto the round sphere. -/
theorem FreeCopy.sphere_retraction (h : FreeCopy G f) :
    ∃ (i : C(Examples.Sphere k, G.cliqueComplex.Realization))
      (q : C(G.cliqueComplex.Realization, Examples.Sphere k)),
      q.comp i = ContinuousMap.id _ := by
  obtain ⟨i, q, -, hqi⟩ := h.simplicial_retraction
  have hleft : q.realizationMap.comp i.realizationMap = ContinuousMap.id _ := by
    rw [← SimplicialMap.realizationMap_comp, hqi, SimplicialMap.realizationMap_id]
  let e := realizationHomeomorphSphere k
  refine ⟨i.realizationMap.comp (e.symm : C(_, _)), (e : C(_, _)).comp q.realizationMap, ?_⟩
  apply ContinuousMap.ext
  intro x
  change e ((q.realizationMap.comp i.realizationMap) (e.symm x)) = x
  rw [hleft, ContinuousMap.id_apply, Homeomorph.apply_symm_apply]

/-! ## The balance condition -/

/-- Number the signed axes to apply the induced copy theorem on `Fin m`. -/
def number (k : ℕ) : Signed k ≃ Fin ((k + 1) * 2) :=
  Fintype.equivFinOfCardEq (by simp [Signed, Vert, Fintype.card_sigma, ZMod.card])

/-- The cross-polytope graph, with edges joining exactly the different axes. -/
def crossGraph (k : ℕ) : SimpleGraph (Fin ((k + 1) * 2)) where
  Adj x y := ((number k).symm x).1 ≠ ((number k).symm y).1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem crossGraph_adj (x y : Signed k) :
    (crossGraph k).Adj (number k x) (number k y) ↔ x.1 ≠ y.1 := by
  change ((number k).symm (number k x)).1 ≠ ((number k).symm (number k y)).1 ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem choose_two (j : ℕ) : 2 * j.choose 2 + j = j * j := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
  cases j with
  | zero => rfl
  | succ j => simp only [Nat.add_sub_cancel]; ring

/-- A proper subset has at most `2k+1` vertices, so even a complete graph on it satisfies
the bound. On the full set, subtract the `k+1` antipodal pairs. -/
theorem crossGraph_balanced (k : ℕ) (U : Finset (Fin ((k + 1) * 2))) :
    1 * eIn (crossGraph k) U ≤ k * #U := by
  rw [one_mul]
  by_cases hc : #U ≤ 2 * k + 1
  · have hm := Nat.mul_le_mul_right #U hc
    nlinarith only [hm, choose_two #U, eIn_le_choose (crossGraph k) U]
  have heq : #U = (k + 1) * 2 := by
    have := card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  have hall : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using heq.ge)
  let A := univ.image fun j : Fin (k + 1) =>
    s(number k ⟨j, 0⟩, number k ⟨j, 1⟩)
  have hA : #A = k + 1 := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact congrArg (fun v : Signed k => v.1) ((number k).injective h)
  have hsub : A ⊆ pairsIn U := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rw [mk_mem_pairsIn, hall]
    exact ⟨mem_univ _, mem_univ _, fun h => zero_ne_one
      (congrArg (fun v : Signed k => v.2) ((number k).injective h))⟩
  have hdisj : (crossGraph k).edgeFinset ∩ pairsIn U ⊆ pairsIn U \ A := by
    intro e he
    obtain ⟨hE, hP⟩ := mem_inter.1 he
    refine mem_sdiff.2 ⟨hP, fun h => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 h
    rw [mem_edgeFinset, mem_edgeSet, crossGraph_adj] at hE
    exact hE rfl
  have hbound := card_le_card hdisj
  rw [card_sdiff_of_subset hsub, card_pairsIn, hA] at hbound
  have hC : (#U).choose 2 = k * #U + (k + 1) := by
    rw [heq]
    nlinarith only [choose_two ((k + 1) * 2)]
  rw [hC, Nat.add_sub_cancel] at hbound
  exact hbound

/-- The positive facet, numbered as in `crossGraph`. -/
def positiveFacet (k : ℕ) : Finset (Fin ((k + 1) * 2)) :=
  univ.image fun j : Fin (k + 1) => number k ⟨j, 0⟩

theorem card_positiveFacet (k : ℕ) : #(positiveFacet k) = k + 1 := by
  rw [positiveFacet, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  exact congrArg (fun v : Signed k => v.1) ((number k).injective h)

private theorem freeCopy_of_induced {n : ℕ} {G : SimpleGraph (Fin n)}
    (e : Fin ((k + 1) * 2) ↪o Fin n) (hI : Induced (crossGraph k) G e.toEmbedding)
    (hfree : ∀ v, v ∉ Set.range e → ¬ ∀ i ∈ positiveFacet k, G.Adj v (e i)) :
    ∃ f : Signed k ↪ Fin n, FreeCopy G f := by
  refine ⟨(number k).toEmbedding.trans e.toEmbedding, ?_, ?_⟩
  · intro x y
    exact (hI (number k x) (number k y)).trans (crossGraph_adj x y)
  · intro v hv
    have hvr : v ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      refine hv ⟨(number k).symm i, ?_⟩
      change e (number k ((number k).symm i)) = e i
      rw [Equiv.apply_symm_apply]
    by_contra h
    refine hfree v hvr fun i hi => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    by_contra ha
    exact h ⟨j, ha⟩

/-- With high probability there is a free induced cross-polytope in the power law regime. -/
theorem whp_freeCopy {α : ℝ} (hlo : 1 < α * (k + 1)) (hhi : α * k < 1) :
    WHP (pw α) fun _ G => ∃ f : Signed k ↪ _, FreeCopy G f := by
  have hα : 0 < α := by linarith
  have hX : 1 < α * #(positiveFacet k) := by
    rw [card_positiveFacet]
    push_cast
    exact hlo
  refine (whp_exists_induced_free (crossGraph k) (a := 1) (b := k) (by decide)
    (crossGraph_balanced k) hα (by simpa using hhi) (by omega)
    (positiveFacet k) (positiveFacet k) hX hX).mono ?_
  rintro n G ⟨e, hI, hfree⟩
  exact freeCopy_of_induced e hI fun v hv => (hfree v hv).1

/-- In degree zero we only need an isolated vertex and one other vertex. -/
private theorem freeCopy_zero_of_isolated {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Signed 0 ↪ Fin n) (h : ∀ v, ¬ G.Adj (f ⟨0, 0⟩) v) : FreeCopy G f := by
  have hx : ∀ x : Signed 0, x = ⟨0, 0⟩ ∨ x = ⟨0, 1⟩ := by decide
  refine ⟨fun x y => ⟨fun he => ?_, fun hne => (hne (Fin.ext (by omega))).elim⟩,
    fun v _ => ⟨0, fun he => h v he.symm⟩⟩
  rcases hx x with rfl | rfl
  · exact (h _ he).elim
  rcases hx y with rfl | rfl
  · exact (h _ he.symm).elim
  · exact (he.ne rfl).elim

open Filter unitInterval

open MeasureTheory ProbabilityTheory in
/-- A fixed vertex is isolated with probability at least `1 - np`. -/
private theorem whp_freeCopy_zero {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (nhds 0)) :
    WHP p fun n G => ∃ f : Signed 0 ↪ Fin n, FreeCopy G f := by
  rw [whp_iff_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let f : Signed 0 ↪ Fin n := (number 0).toEmbedding.trans (Fin.castLEEmb hn)
  let v := f ⟨0, 0⟩
  calc (G(Fin n, p n)).real {G | ¬ ∃ f : Signed 0 ↪ Fin n, FreeCopy G f}
      ≤ (G(Fin n, p n)).real (⋃ y, {G | G.Adj v y}) := by
        refine measureReal_mono (fun G hG => ?_) (measure_ne_top _ _)
        by_contra ha
        exact hG ⟨f, freeCopy_zero_of_isolated f fun y h => ha (Set.mem_iUnion.2 ⟨y, h⟩)⟩
    _ ≤ ∑ y, (G(Fin n, p n)).real {G | G.Adj v y} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin n, (p n : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : v = y
      · subst y
        simpa using (p n).2.1
      · have h := real_forall_mem_edgeSet (p n) (A := {s(v, y)}) (by simp [hy])
        simpa using h.le
    _ = (n : ℝ) * (p n : ℝ) := by simp

/-- Under Kahle's two limit conditions, a free induced cross-polytope exists with high
probability. For positive `k` the density bound is `k` and the facet size is `k+1`. -/
theorem whp_freeCopy_of_limits {p : ℕ → I}
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ k) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (k + 1)) atTop (nhds 0)) :
    WHP p fun n G => ∃ f : Signed k ↪ Fin n, FreeCopy G f := by
  by_cases hk : k = 0
  · subst k
    exact whp_freeCopy_zero (by simpa using hhi)
  refine (whp_exists_induced_free_of_limits (crossGraph k) (by omega) (by omega)
    (crossGraph_balanced k) (positiveFacet k) (card_positiveFacet k) hlo hhi).mono ?_
  rintro n G ⟨e, hI, hfree⟩
  exact freeCopy_of_induced e hI hfree

/-- Reduced singular homology with integer coefficients. -/
abbrev reducedIntHomology (k : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℤ :=
  (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj (TopCat.of Y)

/-- The fundamental class of the retract generates an integral summand. -/
theorem summand_of_sphere_retraction {Y : Type} [TopologicalSpace Y]
    (i : C(Examples.Sphere k, Y)) (q : C(Y, Examples.Sphere k))
    (h : q.comp i = ContinuousMap.id _) :
    Nonempty (CategoryTheory.Retract (ModuleCat.of ℤ ℤ) (reducedIntHomology k Y)) := by
  let r : CategoryTheory.Retract (TopCat.of (Examples.Sphere k))
      (TopCat.of Y) :=
    ⟨TopCat.ofHom i, TopCat.ofHom q, by
      ext x : 1
      exact congrArg (fun g : C(Examples.Sphere k, Examples.Sphere k) => g x) h⟩
  let e := TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
  exact ⟨(CategoryTheory.Retract.ofIso e.symm).trans
    (r.map (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k))⟩

private theorem retraction_and_homology_of_freeCopy {p : ℕ → I}
    (hc : WHP p fun n G => ∃ f : Signed k ↪ Fin n, FreeCopy G f) :
    WHP p fun _ G =>
      (∃ (i : C(Examples.Sphere k, G.cliqueComplex.Realization))
        (q : C(G.cliqueComplex.Realization, Examples.Sphere k)),
        q.comp i = ContinuousMap.id _) ∧
      ¬ IsZero (reducedIntHomology k G.cliqueComplex.Realization) := by
  refine hc.mono ?_
  rintro n G ⟨f, hf⟩
  obtain ⟨i, q, h⟩ := hf.sphere_retraction
  refine ⟨⟨i, q, h⟩, fun hz => ?_⟩
  obtain ⟨r⟩ := summand_of_sphere_retraction i q h
  have hzero : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero, ← r.retract, hz.eq_of_tgt r.i 0, zero_comp]
  exact (one_ne_zero : (1 : ℤ) ≠ 0) ((ModuleCat.subsingleton_of_isZero hzero).elim _ _)

/-- **Kahle, Theorem 3.5.** If `np^k → ∞` and `np^{k+1} → 0`, with high probability
the clique complex retracts onto a `k`-sphere and has nonzero reduced integral homology
in degree `k`. -/
theorem whp_sphere_retraction_and_homology_of_limits {p : ℕ → I}
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ k) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (k + 1)) atTop (nhds 0)) :
    WHP p fun _ G =>
      (∃ (i : C(Examples.Sphere k, G.cliqueComplex.Realization))
        (q : C(G.cliqueComplex.Realization, Examples.Sphere k)),
        q.comp i = ContinuousMap.id _) ∧
      ¬ IsZero (reducedIntHomology k G.cliqueComplex.Realization) := by
  exact retraction_and_homology_of_freeCopy (whp_freeCopy_of_limits hlo hhi)

/-- **The integral summand in Kahle's Theorem 3.5.** With high probability a copy of
`ℤ` splits off the reduced integral homology in degree `k`. -/
theorem whp_homology_summand_of_limits {p : ℕ → I}
    (hlo : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ k) atTop atTop)
    (hhi : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (k + 1)) atTop (nhds 0)) :
    WHP p fun _ G =>
      Nonempty (CategoryTheory.Retract (ModuleCat.of ℤ ℤ)
        (reducedIntHomology k G.cliqueComplex.Realization)) := by
  refine (whp_sphere_retraction_and_homology_of_limits hlo hhi).mono ?_
  rintro n G ⟨⟨i, q, h⟩, -⟩
  exact summand_of_sphere_retraction i q h

/-- **Kahle, Theorem 3.5 (power law)**. For `k ≥ 1` and `1/(k+1) < α < 1/k`, with high
probability the clique complex of `G(n,n^{-α})` retracts onto a `k`-sphere and has nonzero
reduced integral singular homology in degree `k`. -/
theorem whp_sphere_retraction_and_homology {α : ℝ} (hk : 1 ≤ k)
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    WHP (pw α) fun _ G =>
      (∃ (i : C(Examples.Sphere k, G.cliqueComplex.Realization))
        (q : C(G.cliqueComplex.Realization, Examples.Sphere k)),
        q.comp i = ContinuousMap.id _) ∧
      ¬ IsZero (reducedIntHomology k G.cliqueComplex.Realization) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  exact retraction_and_homology_of_freeCopy (whp_freeCopy (k := k)
    ((div_lt_iff₀ (by positivity)).1 hlo) ((lt_div_iff₀ hk').1 hhi))

/-- **The integral summand in the power law case.** With high probability a copy of
`ℤ` splits off the reduced integral homology in degree `k`. -/
theorem whp_homology_summand {α : ℝ} (hk : 1 ≤ k)
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    WHP (pw α) fun _ G =>
      Nonempty (CategoryTheory.Retract (ModuleCat.of ℤ ℤ)
        (reducedIntHomology k G.cliqueComplex.Realization)) := by
  refine (whp_sphere_retraction_and_homology hk hlo hhi).mono ?_
  rintro n G ⟨⟨i, q, h⟩, -⟩
  exact summand_of_sphere_retraction i q h

end TopComb.RandomGraph.Kahle
