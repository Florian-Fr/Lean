module

public import TopComb.Covering.ClassifyingConnectivity
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.Topology.CWComplex.Classical.Finite
public import TopComb.Covering.Classification
public import TopComb.Covering.Dold
public import TopComb.Index.Connectivity

@[expose] public section

/-!
# The obstruction for cyclic groups

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CyclicObstruction.lean`.
-/

noncomputable section

namespace TopComb.ConnectedCover

open TauCeti Topology CategoryTheory AlgebraicTopology Set
open Topology.RelCWComplex
open scoped Pointwise

set_option maxHeartbeats 800000 in
private theorem subsingleton_image_of_epi {R : Type} [CommRing R] {A B C : ModuleCat.{0} R}
    (f : A ⟶ B) (g : B ⟶ C) [Epi (f ≫ g)] (h : CategoryTheory.Limits.IsZero B) : Subsingleton C := by
  have hs := (ModuleCat.epi_iff_surjective (f ≫ g)).mp inferInstance
  have hB := ModuleCat.subsingleton_of_isZero h
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  exact congrArg (fun z : B => g z) (hB.elim (f a) (f b))

/-- The coefficient ring detects every positive degree of the classifying space of
a nontrivial finite cyclic group, including even degrees. -/
theorem cyclic_homology_nontrivial (H : Type) [Group H] [Fintype H] [IsCyclic H] [Nontrivial H]
    (n : ℕ) (hn : 0 < n) :
    Nontrivial (((singularChains (ZMod (Nat.card H))).obj (TopCat.of (classifyingSpace H))).homology n) := by
  classical
  let _ := IsCyclic.commGroup (α := H)
  let R := ZMod (Nat.card H)
  let _ : Fact (1 < Nat.card H) := ⟨by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := H)⟩
  have hz : (Nat.card H : R) = 0 := ZMod.natCast_self _
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H)
  rcases Nat.even_or_odd n with h|h
  · let _ : NeZero n := ⟨hn.ne'⟩
    let e := classifyingSpaceSingularHomologyLinearEquivEven R g hg n h
    have h1 : (1 : R) ∈ Submodule.torsionBy R R (Nat.card H : R) := by
      rw [Submodule.mem_torsionBy_iff, hz, zero_smul]
    exact ⟨e.symm ⟨1,h1⟩, e.symm 0, fun h => one_ne_zero (congrArg Subtype.val (e.symm.injective h))⟩
  · let e := classifyingSpaceSingularHomologyLinearEquivOdd R g hg n h
    have hb : (Nat.card H : R) • (⊤ : Submodule R R) = ⊥ := by rw [hz, zero_smul]; rfl
    exact (e.trans (Submodule.quotEquivOfEqBot _ hb)).toEquiv.symm.injective.nontrivial

set_option maxHeartbeats 800000 in
/-- A highly connected principal source cannot map equivariantly into a cyclic cover
of an `m`-dimensional compact Hausdorff CW base when `d > m`. -/
theorem cyclic_cover_dimension {H E B W Y : Type} [Group H] [Fintype H] [IsCyclic H] [Nontrivial H]
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace W] [TopologicalSpace Y]
    [MulAction H E] [MulAction H W] [T2Space Y] [CompactSpace Y]
    [CWComplex (univ : Set Y)] {m d : ℕ}
    (dim : ∀ k, m < k → IsEmpty (cell (univ : Set Y) k))
    {p : C(E,B)} (hp : IsQuotientCoveringMap p H) (hd : ConnectedBelow E d)
    {q : C(W,Y)} (hq : IsQuotientCoveringMap q H) (v : C(E,W)) (hv : Equivariant H v) : d ≤ m := by
  classical
  by_contra! hlt
  obtain ⟨c,s,hs,hc⟩ := classifying_compact hq
  have hf : Function.FactorsThrough (q.comp v) p := by
    intro x y h
    obtain ⟨a,ha⟩ := hp.apply_eq_iff_mem_orbit.mp h
    rw [← ha]
    change q (v (a • y)) = q (v y)
    rw [hv,hq.map_smul]
  let f := hp.toIsQuotientMap.lift (q.comp v) hf
  have hfv (x : E) : f (p x) = q (v x) :=
    DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp (q.comp v) hf) x
  have hconn := classifying_connected hp (c.comp f) (s.comp v)
    (fun a x => (congrArg s (hv a x)).trans (hs a _))
    (fun x => (hc (v x)).trans (congrArg c (hfv x).symm)) hd
  let R := ZMod (Nat.card H)
  let F := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} R) d).obj (ModuleCat.of R R)
  have hz : CategoryTheory.Limits.IsZero (F.obj (TopCat.of Y)) :=
    isZero_singularHomology_univ_of_isEmpty_cell_gt Y (ModuleCat.of R R) dim hlt
  have comp_epi : Epi (F.map (TopCat.ofHom (c.comp f))) := hconn.epi_singularHomologyMap R le_rfl
  have hcomp := F.map_comp (TopCat.ofHom f) (TopCat.ofHom c)
  have : Epi (F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom c)) := hcomp ▸ comp_epi
  have hsub := subsingleton_image_of_epi (F.map (TopCat.ofHom f)) (F.map (TopCat.ofHom c)) hz
  exact (not_subsingleton_iff_nontrivial.mpr (cyclic_homology_nontrivial H d (by omega))) hsub

end TopComb.ConnectedCover
