module

public import TopComb.GCW.BorelCellCover
public import TopComb.GCW.BorelCofibration
public import TopComb.Cohomology.BorelCofibration

/-!
# Localization for relative equivariant CW complexes of bounded dimension

For a discrete group, a retraction onto each skeleton supplies an orbit cover
of the complement with one patch per dimension and isotropy label. For finite
groups only the dimension bound is needed. The base of the complex is taut
by homotopy extension. This proves tom Dieck III.(3.8) in singular Borel
cohomology.
-/

@[expose] public section

noncomputable section

open Set AlgebraicTopology

namespace TopComb.OrbitCover

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : SubMulAction G X} (K : RelGCWComplex G univ (A : Set X))

/-- All cells in a given dimension with a common isotropy label are covered
by one open subset of the complement admitting a map to their orbit. -/
theorem layer (n : ℕ) (H : Subgroup G) :
    ∃ W : SubMulAction G (subMulActionCompl A), IsOpen (W : Set (subMulActionCompl A)) ∧
      Nonempty (EquivariantMap G W (DiscreteOrbit H)) ∧
      ∀ j : K.cell n, K.isotropy n j = H → ∀ x : subMulActionCompl A,
        x.val ∈ K.openCell n j → x ∈ W := by
  obtain ⟨V, hV, ho, r, hr⟩ := exists_open_retraction (stage K n)
    (K.relSkeletonLT (n + 1)).isGCofibration
  let J := {j : K.cell n // K.isotropy n j = H}
  have hf (j : J) : Nonempty (EquivariantMap G (patch K r j.val) (DiscreteOrbit H)) := by
    obtain ⟨i, hi⟩ := j
    exact hi ▸ (show Nonempty (EquivariantMap G (patch K r i)
      (DiscreteOrbit (K.isotropy n i))) from ⟨orbitMap K r i⟩)
  obtain ⟨U, hU, ⟨f⟩, hc⟩ := merge (fun j : J => patch K r j.val) (fun _ => patch_open _ _ _)
    (fun _ _ hn => patch_disjoint _ _ _ _ fun he => hn (Subtype.ext he)) hf
  obtain ⟨W, hW, hmap, hcov⟩ := transfer (subMulActionCompl A) ho hU f
  refine ⟨W, hW, hmap, fun j hj x hx => ?_⟩
  have hx' : x.val ∈ stage K n := K.openCell_subset_skeletonLT n j hx
  apply hcov x (hV hx')
  apply hc ⟨j, hj⟩
  change (r ⟨x.val, hV hx'⟩).val ∈ K.openCell n j
  rwa [hr _ hx']

variable {k : Type} [CommRing k] {S : Set (BorelClass G k)}

/-- Finite `S`-type on the complement of the base. -/
theorem finiteType_cells {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ borelFamily k S) :
    IsFiniteSType k S (subMulActionCompl A) := by
  classical
  let L := {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}
  let : Fintype ↥L := hfin.fintype
  let e := (Fintype.equivFin (Fin d × ↥L)).symm
  choose W ho hf hc using layer K
  refine ⟨_, fun i => W (e i).1.val (e i).2.val, fun i => (e i).2.val,
    fun i => ho _ _, ?_, ?_, fun i => hf _ _⟩
  · intro x
    obtain ⟨n, hn, j, hx⟩ := (K.mem_base_or_exists_mem_openCell
      (hd.symm.subset (mem_univ x.val))).resolve_left x.property
    let t : Fin d × ↥L := (⟨n, hn⟩, ⟨K.isotropy n j, n, j, rfl⟩)
    refine ⟨e.symm t, ?_⟩
    change x ∈ W (e (e.symm t)).1.val (e (e.symm t)).2.val
    rw [Equiv.apply_symm_apply]
    exact hc n _ j rfl x hx
  · intro i
    obtain ⟨n, j, he⟩ := (e i).2.property
    change (e i).2.val ∈ borelFamily k S
    rw [← he]
    exact h n j

/-- The relative G-CW localization theorem. The number of cells is unrestricted. -/
theorem localization (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  borelLocalization M hS K.isClosed_base (isBorelTaut_of_cofibration M A K.isGCofibration)
    (finiteType_cells K hd hfin h)

end TopComb.OrbitCover
