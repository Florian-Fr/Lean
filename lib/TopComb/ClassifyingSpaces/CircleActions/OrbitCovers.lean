module

public import TopComb.GCW.BorelCellCover
public import TopComb.GCW.BorelCofibration
public import TopComb.Cohomology.BorelCofibration

/-!
# Orbit covers of relative equivariant CW complexes for topological groups

Let `(X, A)` be a relative `G`-complex of bounded dimension in whose cells only finitely many
isotropy groups occur; the number of cells is not restricted. Then `X ∖ A` has a finite cover by
open invariant sets, each with an equivariant map to an orbit `G/H`, where `H` is the isotropy group
of a cell. This is the geometric part of T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
III.(3.8), for an arbitrary topological group `G`.

* `TopComb.JoinBorel.exists_orbitCover`: the cover;
* `TopComb.JoinBorel.exists_stabilizer_eq_isotropy`: the isotropy groups of the cells are isotropy
  groups of points of `X ∖ A`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.JoinBorel

open OrbitCover

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- An open invariant subset of an open invariant subset `V`, restricted to an invariant subspace
`Z`, together with its equivariant map. -/
theorem transfer_orbitMap (Z : SubMulAction G X) {V : SubMulAction G X} (ho : IsOpen (V : Set X))
    {U : SubMulAction G V} (hU : IsOpen (U : Set V)) {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G U Y) :
    ∃ W : SubMulAction G Z, IsOpen (W : Set Z) ∧ Nonempty (EquivariantMap G W Y) ∧
      ∀ (x : Z) (h : x.val ∈ V), (⟨x.val, h⟩ : V) ∈ U → x ∈ W := by
  let W : SubMulAction G Z := {
    carrier := Subtype.val ⁻¹' (Subtype.val '' (U : Set V))
    smul_mem' := by
      rintro g x ⟨v, hv, he⟩
      exact ⟨g • v, U.smul_mem g hv, congrArg (g • ·) he⟩ }
  have hV (x : W) : x.val.val ∈ V := by
    obtain ⟨v, _, he⟩ := x.property
    exact he ▸ v.property
  have h (x : W) : (⟨x.val.val, hV x⟩ : V) ∈ U := by
    obtain ⟨v, hv, he⟩ := x.property
    exact (show v = ⟨x.val.val, hV x⟩ from Subtype.ext he) ▸ hv
  let g : EquivariantMap G W U := {
    toFun x := ⟨⟨x.val.val, hV x⟩, h x⟩
    continuous_toFun := by fun_prop
    map_smul' _ _ := rfl }
  exact ⟨W, (ho.isOpenEmbedding_subtypeVal.isOpenMap _ hU).preimage continuous_subtype_val,
    ⟨f.comp g⟩, fun x hx hy ↦ ⟨⟨x, hx⟩, hy, rfl⟩⟩

variable [TopologicalSpace G] {A : SubMulAction G X} (K : RelGCWComplex G univ (A : Set X))

/-- The orbit coordinate on the preimage of an open cell under an equivariant map to a
skeleton. -/
def cellOrbitMap {V : SubMulAction G X} {n : ℕ} (r : EquivariantMap G V (stage K n))
    (j : K.cell n) : EquivariantMap G (patch K r j) (G ⧸ K.isotropy n j) where
  toFun x := ((K.cells n).openCellCoord j (r x).val).1
  continuous_toFun := by
    have hc := (K.cells n).continuousOn_openCellCoord (K.isClosed_skeletonLT n) j
    have h : Continuous (fun x : patch K r j ↦ (r x).val) :=
      continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)
    exact (hc.comp_continuous h (fun x ↦ x.property)).fst
  map_smul' g x := by
    change ((K.cells n).openCellCoord j (r (g • x.val)).val).1 =
      g • ((K.cells n).openCellCoord j (r x.val).val).1
    rw [r.map_smul]
    exact congrArg Prod.fst ((K.cells n).openCellCoord_smul
      (show (r x.val).val ∈ (K.cells n).openCell j from x.property) g)

variable [ContinuousSMul G X]

/-- The cells of dimension `n` with isotropy group `H` are covered by one open invariant subset of
`X ∖ A` with an equivariant map to `G/H`. -/
theorem exists_orbitCover_layer (n : ℕ) (H : Subgroup G) :
    ∃ W : SubMulAction G (subMulActionCompl A), IsOpen (W : Set (subMulActionCompl A)) ∧
      Nonempty (EquivariantMap G W (G ⧸ H)) ∧
      ∀ j : K.cell n, K.isotropy n j = H → ∀ x : subMulActionCompl A,
        x.val ∈ K.openCell n j → x ∈ W := by
  obtain ⟨V, hV, ho, r, hr⟩ := exists_open_retraction (stage K n)
    (K.relSkeletonLT (n + 1)).isGCofibration
  let J := {j : K.cell n // K.isotropy n j = H}
  have hf (j : J) : Nonempty (EquivariantMap G (patch K r j.val) (G ⧸ H)) := by
    obtain ⟨i, rfl⟩ := j
    exact ⟨cellOrbitMap K r i⟩
  obtain ⟨U, hU, ⟨f⟩, hc⟩ := merge (fun j : J ↦ patch K r j.val) (fun _ ↦ patch_open _ _ _)
    (fun _ _ hn ↦ patch_disjoint _ _ _ _ fun he ↦ hn (Subtype.ext he)) hf
  obtain ⟨W, hW, hmap, hcov⟩ := transfer_orbitMap (subMulActionCompl A) ho hU f
  refine ⟨W, hW, hmap, fun j hj x hx ↦ ?_⟩
  have hx' : x.val ∈ stage K n := K.openCell_subset_skeletonLT n j hx
  apply hcov x (hV hx')
  apply hc ⟨j, hj⟩
  change (r ⟨x.val, hV hx'⟩).val ∈ K.openCell n j
  rwa [hr _ hx']

/-- **Finite orbit covers of relative complexes** (T. tom Dieck, *Transformation Groups*,
III.(3.8)). If `(X, A)` is a relative `G`-complex of bounded dimension in whose cells finitely many
isotropy groups occur, then `X ∖ A` is covered by finitely many open invariant sets with equivariant
maps to orbits `G/H`, where the groups `H` are isotropy groups of cells. -/
theorem exists_orbitCover {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite) :
    ∃ (r : ℕ) (U : Fin r → SubMulAction G (subMulActionCompl A)) (H : Fin r → Subgroup G),
      (∀ i, IsOpen (U i : Set (subMulActionCompl A))) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i, ∃ n, ∃ j : K.cell n, K.isotropy n j = H i) ∧
      ∀ i, Nonempty (EquivariantMap G (U i) (G ⧸ H i)) := by
  classical
  let L := {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}
  let : Fintype ↥L := hfin.fintype
  let e := (Fintype.equivFin (Fin d × ↥L)).symm
  choose W ho hf hc using exists_orbitCover_layer K
  refine ⟨_, fun i ↦ W (e i).1.val (e i).2.val, fun i ↦ (e i).2.val,
    fun i ↦ ho _ _, fun x ↦ ?_, fun i ↦ (e i).2.property, fun i ↦ hf _ _⟩
  obtain ⟨n, hn, j, hx⟩ := (K.mem_base_or_exists_mem_openCell
    (hd.symm.subset (mem_univ x.val))).resolve_left x.property
  let t : Fin d × ↥L := (⟨n, hn⟩, ⟨K.isotropy n j, n, j, rfl⟩)
  refine ⟨e.symm t, ?_⟩
  change x ∈ W (e (e.symm t)).1.val (e (e.symm t)).2.val
  rw [Equiv.apply_symm_apply]
  exact hc n _ j rfl x hx

omit [ContinuousSMul G X] in
/-- The isotropy group of a cell of `(X, A)` is the isotropy group of a point of `X ∖ A`. -/
theorem exists_stabilizer_eq_isotropy (n : ℕ) (j : K.cell n) :
    ∃ x : X, x ∉ A ∧ MulAction.stabilizer G x = K.isotropy n j :=
  ⟨_, fun h ↦ (K.charMap_center_mem n j).2 (K.base_subset_skeletonLT n h),
    K.stabilizer_charMap_center n j⟩

end TopComb.JoinBorel
