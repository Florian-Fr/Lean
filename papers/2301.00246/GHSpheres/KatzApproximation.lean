module

public import GHSpheres.KatzRadius

/-!
# Approximating the map from the subdivision

Take a reconstruction of a point of the vertex space on each chain of
cliques. Its value is related to the vertices of the least clique.
Sampling it at variable precision keeps all sampled vertices in this common
neighborhood. The result is homotopic both to the subdivision homeomorphism
and to the sample taken at the default precision.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz.Approx

open AbstractSimplicialComplex TopComb TopComb.Nerve TauCeti.SetLike
open scoped Classical Topology

variable {X : Type*} [MetricSpace X] {G : FlagComplex.Data X} (g : FlagComplex.Refl G)

def sampler (a : C(Params X, (FlagComplex.complex G g).Realization)) :
    C(X, (FlagComplex.complex G g).Realization) :=
  a.comp ⟨fun x => (x, ⟨1, zero_lt_one⟩), continuous_id.prodMk continuous_const⟩

variable (ho : IsOpen {p : X × X | G.R p.1 p.2})
  (a : C(Params X, (FlagComplex.complex G g).Realization))
  (ha : ∀ z u, u ∈ (a z).1.support → dist z.1 u < min (size G z.1) z.2.val)
  (hfin : ∀ z, ∃ T, ∀ᶠ y in 𝓝 z, (a y).1.support ⊆ T)

include g ha hfin in
private theorem vary {Y : Type*} [TopologicalSpace Y] (u v : C(Y, Params X))
    (he : ∀ y, (u y).1 = (v y).1) : (a.comp u).Homotopic (a.comp v) := by
  have hm (y : Y) :
      ∃ s ∈ FlagComplex.complex G g, (a (u y)).1.support ⊆ s ∧ (a (v y)).1.support ⊆ s := by
    let T := (a (u y)).1.support ∪ (a (v y)).1.support
    have hn (i : X) (hi : i ∈ T) : dist (v y).1 i < size G (v y).1 := by
      rcases Finset.mem_union.mp hi with h | h
      · rw [← he y]
        exact (lt_min_iff.mp (ha _ _ h)).1
      · exact (lt_min_iff.mp (ha _ _ h)).1
    exact ⟨T, ⟨(support_mem _ (a (u y))).1.mono Finset.subset_union_left,
      fun i hi j hj => relates (hn i hi) (hn j hj).le⟩, Finset.subset_union_left,
      Finset.subset_union_right⟩
  refine ⟨(Simplicial.straightLineHomotopy (a.comp u) (a.comp v) hm ?_ ∅ (by simp)).toHomotopy⟩
  intro y
  obtain ⟨U, hu⟩ := hfin (u y)
  obtain ⟨V, hv⟩ := hfin (v y)
  refine ⟨U ∪ V, ?_⟩
  filter_upwards [u.continuous.continuousAt.eventually hu,
    v.continuous.continuousAt.eventually hv] with z hz hz'
  exact ⟨hz.trans Finset.subset_union_left, hz'.trans Finset.subset_union_right⟩

include ho in
theorem open_neighbors (s : Finset X) : IsOpen (neighbors G s) := by
  have h : neighbors G s = ⋂ i ∈ s, {x | G.R x i} := by ext; simp [neighbors]
  rw [h]
  exact isOpen_biInter_finset fun _ _ => ho.preimage (continuous_id.prodMk continuous_const)


local notation "K" => FlagComplex.complex G g
include g ho ha hfin in
/-- Sampling the reconstruction is homotopic to the subdivision homeomorphism. -/
theorem sample_reconstruction (f : C((sd K).Realization, X))
    (hf : ∀ x, ∃ s ∈ x.val.support, f x ∈ neighbors G s.val) :
    ((sampler g a).comp f).Homotopic (baryHomeo K : C((sd K).Realization, (K).Realization)) := by
  let D := antitoneCarrier K (neighborhood g)
    (fun _ _ _ _ h => neighborhood_antitone g h)
    (fun _ h => contractible_neighborhood g (cones_of_face g h))
  obtain ⟨δ, hδ⟩ := radius (sd K) f (fun s => neighbors G s.1)
    (fun _ => open_neighbors ho _) hf
  let u : C((sd K).Realization, Params X) :=
    ⟨fun x => (f x, ⟨δ x, (hδ x).1⟩), f.continuous.prodMk (δ.continuous.subtype_mk _)⟩
  let v : C((sd K).Realization, Params X) :=
    ⟨fun x => (f x, ⟨1, zero_lt_one⟩), f.continuous.prodMk continuous_const⟩
  refine (vary g a ha hfin v u (fun _ => rfl)).trans (D.homotopic ?_ ?_)
  · intro x
    obtain ⟨s, hs, hw⟩ := (hδ x).2
    refine ⟨s, hs, ?_⟩
    intro y hy
    exact mem_of_dist_lt ((lt_min_iff.mp (ha (u x) y hy)).2.trans_le hw)
  · intro x
    obtain ⟨s, hs, he, -⟩ := bary_support x
    refine ⟨s, hs, ?_⟩
    intro y hy
    change y ∈ (baryHomeo K x).1.support at hy
    rw [he] at hy
    exact s.2.2 y hy

end GHSpheres.Katz.Approx
