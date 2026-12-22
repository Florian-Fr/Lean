module

public import TopComb.TransformationGroups.TubesSlices

/-!
# Open slices at finite orbits

For a compact group acting on a Hausdorff space, a point with finite orbit
has an open slice. In particular this gives the slices needed in the finite-orbit
case of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps*, Lemma 1.1 (p. 15).
-/

@[expose] public section

open Set MulAction Pointwise

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- Separate `x` from the rest of its orbit, then require all translates by the
stabilizer to stay on the side of `x`, and the other translates on the other side.
Both families of translates are indexed by compact sets. -/
theorem exists_isSlice_of_finite_orbit {x : X} (hx : (orbit G x).Finite) :
    ∃ S : Set X, IsOpen S ∧ IsSlice G x S := by
  have hfin : (orbit G x \ {x}).Finite := hx.sdiff
  obtain ⟨U, V, hU, hV, hrest, hxV, hd⟩ :=
    hfin.isCompact.separation_of_notMem (x := x) (fun h => h.2 rfl)
  let A : Set G := {g | g • x = x}
  let B : Set G := {g | g • x ≠ x}
  have hc : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  have hA : IsCompact A := (isClosed_singleton.preimage hc).isCompact
  have hB : IsCompact B := by
    have : B = (fun g : G => g • x) ⁻¹' (orbit G x \ {x}) := by
      ext g
      exact ⟨fun h => ⟨mem_orbit x g, h⟩, fun h => h.2⟩
    rw [this]
    exact (hfin.isClosed.preimage hc).isCompact
  let S : Set X := {y | (∀ g ∈ A, g • y ∈ V) ∧ (∀ g ∈ B, g • y ∈ U)}
  have hxS : x ∈ S := by
    refine ⟨fun g (hg : g • x = x) => hg.symm ▸ hxV, fun g hg => hrest ⟨mem_orbit x g, hg⟩⟩
  have hS : IsOpen S := by
    have ht : Continuous (fun z : X × G => z.2 • z.1) := continuous_snd.smul continuous_fst
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    exact Filter.inter_mem
      (hA.eventually_forall_of_forall_eventually (P := fun z g => g • z ∈ V)
        fun g hg => (hV.preimage ht).mem_nhds (hy.1 g hg))
      (hB.eventually_forall_of_forall_eventually (P := fun z g => g • z ∈ U)
        fun g hg => (hU.preimage ht).mem_nhds (hy.2 g hg))
  have hinv (g : G) (hg : g ∈ stabilizer G x) (s : X) (hs : s ∈ S) : g • s ∈ S := by
    rw [mem_stabilizer_iff] at hg
    constructor
    · intro k hk
      rw [← mul_smul]
      exact hs.1 _ (show (k * g) • x = x by rw [mul_smul, hg]; exact hk)
    · intro k hk
      rw [← mul_smul]
      exact hs.2 _ (show (k * g) • x ≠ x by rw [mul_smul, hg]; exact hk)
  have hsep (g : G) (s : X) (hs : s ∈ S) (hgs : g • s ∈ S) : g ∈ stabilizer G x := by
    by_contra hg
    have hgsV := hgs.1 1 (one_smul G x)
    rw [one_smul] at hgsV
    exact disjoint_left.mp hd (hs.2 g hg) hgsV
  refine ⟨S, hS, (isSlice_iff hxS).mpr ⟨?_, hS.smul_left, hinv, hsep⟩⟩
  rintro _ ⟨g, -, s, hs, rfl⟩ hcl
  have ho : IsOpen (g • S) := hS.smul g
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff.mp hcl _ ho (smul_mem_smul_set hs)
  obtain ⟨z, hz, rfl⟩ := hy
  exact hinv g (hsep g z hz hyS) s hs

end TopComb
