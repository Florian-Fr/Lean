module

public import TopComb.Index.FlagComplex
public import Mathlib.Topology.Homotopy.Contractible
import TopComb.Rips.Hausmann

@[expose] public section

/-!
# Common neighborhoods of faces

A flag complex is contractible if every finite set of vertices has a common
neighbor. The realization of each finite restriction then contracts to that
neighbor in the whole complex. We apply the criterion inside the complex on
the common neighbors of a face.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*}

/-- All vertices joined to every vertex of `s`, for a reflexive symmetric relation. -/
def neighbors (G : FlagComplex.Data ι) (s : Finset ι) : Set ι :=
  {x | ∀ y ∈ s, G.R x y}

/-- The realization of the induced complex on the common neighbors, inside
the original realization. -/
def neighborhood {G : FlagComplex.Data ι} (h : FlagComplex.Refl G) (s : Finset ι) :
    Set (FlagComplex.complex G h).Realization :=
  {x | (x.1.support : Set ι) ⊆ neighbors G s}

variable {G : FlagComplex.Data ι} (h : FlagComplex.Refl G)

theorem neighborhood_antitone : Antitone (neighborhood h) := by
  intro s t hst x hx i hi a ha
  exact hx hi a (hst ha)

/-- Every finite set of common neighbors admits a cone in the induced complex. -/
def Cones (G : FlagComplex.Data ι) (s : Finset ι) : Prop :=
  ∀ B : Finset ι, (↑B : Set ι) ⊆ neighbors G s →
    ∃ x ∈ neighbors G s, ∀ y ∈ B, G.R x y

theorem cones_of_face {s : Finset ι} (hs : s ∈ FlagComplex.complex G h) :
    Cones G s := by
  obtain ⟨x, hx⟩ := hs.1
  intro B hB
  exact ⟨x, hs.2 x hx, fun y hy => G.symm y x (hB hy x hx)⟩

private theorem null_finite (K : AbstractSimplicialComplex ι)
    (hcone : ∀ V : Finset ι, ∃ v : ι, ∀ s ∈ K, s ⊆ V → insert v s ∈ K) :
    ContractibleSpace K.Realization := by
  have : Nonempty ι := ⟨(hcone ∅).choose⟩
  apply contractibleSpace_realization_of_nullhomotopic
  intro V
  obtain ⟨v, hv⟩ := hcone V
  refine ⟨vertex K v, Nerve.homotopic_of_forall_support_subset _ _ fun s => ?_⟩
  let f := K.restrictInclusion (V : Set ι)
  have hs : s.1 ∈ (K.restrict (V : Set ι)).toPreAbstractSimplicialComplex := s.2
  have hi : s.1.image f ∈ K := f.map_face' hs
  have hm : s.1.image f ⊆ V := by
    intro u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    unfold f
    rw [AbstractSimplicialComplex.coe_restrictInclusion]
    exact a.2
  refine ⟨insert v (s.1.image f), hv _ hi hm, fun x => ?_⟩
  constructor
  · rw [SimplicialMap.realizationMap_val, faceInclusion_val]
    exact Finsupp.mapDomain_support.trans
      ((Finset.image_subset_image (StandardSimplex.support_subset x)).trans
        (Finset.subset_insert _ _))
  · change (vertex K v).1.support ⊆ _
    rw [support_vertex]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)

private theorem mem_restricted {S : Set ι} {s : Finset S} :
    s ∈ (FlagComplex.complex G h).restrict S ↔
      s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, G.R x.val y.val := by
  rw [← mem_toPreAbstractSimplicialComplex, restrict_toPreAbstractSimplicialComplex,
    mem_restrict_iff_map, mem_toPreAbstractSimplicialComplex]
  constructor
  · intro hs
    exact ⟨Finset.map_nonempty.mp hs.1, fun x hx y hy =>
      hs.2 _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy)⟩
  rintro ⟨hs, hr⟩
  refine ⟨hs.map, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hr _ ha _ hb

/-- Common neighborhoods satisfying the finite cone condition are contractible. -/
theorem contractible_neighborhood {s : Finset ι} (hc : Cones G s) :
    ContractibleSpace (neighborhood h s) := by
  let K := FlagComplex.complex G h
  have : ContractibleSpace (K.restrict (neighbors G s)).Realization := by
    let : DecidableEq (neighbors G s) := Classical.decEq _
    apply null_finite
    intro V
    have hV : (↑(V.image Subtype.val) : Set ι) ⊆ neighbors G s := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    obtain ⟨v, hv, he⟩ := hc _ hV
    refine ⟨⟨v, hv⟩, fun t ht hsub => ?_⟩
    obtain ⟨-, ht'⟩ := (mem_restricted h).mp ht
    refine (mem_restricted h).mpr ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h _
    · exact he _ (Finset.mem_image_of_mem _ (hsub hy))
    · exact G.symm _ _ (he _ (Finset.mem_image_of_mem _ (hsub hx)))
    · exact ht' _ hx _ hy
  exact (K.restrictRealizationHomeomorph (neighbors G s)).symm.contractibleSpace

end GHSpheres.Katz
