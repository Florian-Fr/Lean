module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.SubspaceForms

/-!
# Unit spheres of representations of finite groups relative to unions of linear subspheres

Let a finite group `G` act by linear isometries on the finite-dimensional real vector space `E`, and
let `S_i`, `i ∈ ι`, be a finite family of linear subspaces of `E`. The linear forms in
`TopComb.RepSphere.subspaceForms`, restricted to `E`, give a complex of order cones on the unit
sphere `S(E)` for which every closed invariant union of pieces of the arrangement of the spheres
`S(S_i)` is a subcomplex.

* `TopComb.UnitSphere.exists_relGCWComplex`: the pair `(S(E), D)` is a relative `G`-complex with
  cells of dimension at most `dim E - 1`, and `H^q(D; ℤ) = 0` if `D` lies in the union of the
  subspaces `S_i` of dimension at most `q`.

`TopComb.RepSphere.exists_relGCWComplex_subspaces` is the corresponding statement for the spheres
`S^E = E ∪ {∞}`. The complex is used for the pairs consisting of `S(V^H)` and its points with
isotropy group larger than `H`, for the finite group `WH`, `H` a subgroup of a compact Lie group
(T. tom Dieck, *Transformation Groups*, II.5, pp. 137–138).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric Topology Module Filter TauCeti
open TopComb.CW TopComb.CW.ConeCell TopComb.CW.ConeComplex

universe u v

namespace TopComb.UnitSphere

open RepSphere (RepPlus SubspaceFormIndex subspaceForms)

variable {G : Type v} [Group G] {ι : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]

variable (G) in
/-- The finite invariant family of linear forms on `E` for a family of linear subspaces `S_i`: the
restrictions of the forms `TopComb.RepSphere.subspaceForms` on `E ⊕ ℝ`. -/
def forms (S : ι → Submodule ℝ E) (i : SubspaceFormIndex G ι (finrank ℝ E)) : E →L[ℝ] ℝ :=
  (subspaceForms G S i).comp (ContinuousLinearMap.inl ℝ E ℝ)

variable (S : ι → Submodule ℝ E)

/-- The values of the linear forms. -/
theorem forms_apply (i : SubspaceFormIndex G ι (finrank ℝ E)) (x : E) :
    forms G S i x = subspaceForms G S i ((x, 0) : E × ℝ) := rfl

/-- The linear forms and the action of the group: the group permutes the forms. -/
theorem forms_smul (g : G) (i : SubspaceFormIndex G ι (finrank ℝ E)) (x : E) :
    forms G S (g • i) (g • x) = forms G S i x :=
  RepSphere.subspaceForms_smul S g i ((x, 0) : E × ℝ)

/-- The linear forms separate the points. -/
theorem eq_of_forms_eq {x y : E} (h : ∀ i, forms G S i x = forms G S i y) : x = y :=
  congrArg Prod.fst (RepSphere.eq_of_subspaceForms_eq (G := G) S (x := ((x, 0) : E × ℝ))
    (y := ((y, 0) : E × ℝ)) h)

/-- A subspace of the family is a union of order cones. -/
theorem mem_iff_of_mem_orderCone (i : ι) {x y : E}
    (h : y ∈ OrderCone.orderCone (forms G S) x) : y ∈ S i ↔ x ∈ S i :=
  RepSphere.mem_iff_of_mem_orderCone (G := G) S i (x := ((x, 0) : E × ℝ)) (y := ((y, 0) : E × ℝ)) h

section Complex

variable (G) [Finite G] [Finite ι]

/-- The cones of the linear forms are a partition into open cones. -/
theorem isConePartition_forms : IsConePartition (OrderCone.orderCones (forms G S)) :=
  OrderCone.isConePartition (.base .zero) (ContinuousLinearMap.ext fun _ ↦ rfl) fun _ hx ↦
    eq_of_forms_eq (G := G) S fun i ↦ (hx i).trans (map_zero _).symm

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The unit sphere consists of the vectors of norm one. -/
theorem mem_sphere_iff_norm (x : E) : x ∈ sphere (0 : E) 1 ↔ ‖x‖ = 1 := mem_sphere_zero_iff_norm

/-- The complex of order cones on the unit sphere. -/
abbrev sphereCW : CWComplex (univ : Set (sphere (0 : E) 1)) :=
  cw (isConePartition_forms G S) isRadial_norm mem_sphere_iff_norm

variable {G S}

/-- Every open cell is the part of the sphere in an order cone. -/
theorem exists_openCell_eq {n : ℕ} :
    letI := sphereCW G S
    ∀ i : RelCWComplex.cell (univ : Set (sphere (0 : E) 1)) n, ∃ z : E,
      finrank ℝ (Submodule.span ℝ (OrderCone.orderCone (forms G S) z)) = n + 1 ∧
      ∀ x : sphere (0 : E) 1, x ∈ RelCWComplex.openCell n i ↔
        x.1 ∈ OrderCone.orderCone (forms G S) z := by
  let _ := sphereCW G S
  rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (OrderCone.orderCones (forms G S)) n)
  have ho := openCell_eq (T := sphere (0 : E) 1) (isConePartition_forms G S) isRadial_norm
    mem_sphere_iff_norm n ⟨_, ⟨z, rfl⟩, h0, hn⟩
  exact ⟨z, hn, fun x ↦ ⟨fun h ↦ ho.le h, fun h ↦ ho.ge h⟩⟩

end Complex

/-- **The unit sphere `S(E)` relative to a union of linear subspheres.** Let the finite discrete
group `G` act by linear isometries on `E`, and let `X` be a `G`-space with an equivariant
homeomorphism `e` to the unit sphere of `E`. Let `S_i` be a finite family of linear subspaces of `E`
and `D` a closed invariant subspace of `X` with the property: if `x ∈ D` and `e(y)` belongs to the
same subspaces `S_i` as `e(x)`, then `y ∈ D`. Then `(X, D)` is a relative `G`-complex with cells of
dimension less than `dim E`. If for each `x ∈ D` the vector `e(x)` lies in a subspace `S_i` of
dimension at most `q`, `q > 0`, then `H^q(D; ℤ) = 0`. -/
theorem exists_relGCWComplex {ι : Type*} [Finite ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type} [Group G] [Finite G] [DistribMulAction G E]
    [SMulCommClass G ℝ E] [TopologicalSpace G] [DiscreteTopology G] {X : Type} [TopologicalSpace X]
    [MulAction G X] (hnorm : ∀ (g : G) (v : E), ‖g • v‖ = ‖v‖)
    (e : X ≃ₜ sphere (0 : E) 1) (he : ∀ (g : G) x, (e (g • x) : E) = g • (e x : E))
    (S : ι → Submodule ℝ E) {D : Set X} (hcl : IsClosed D)
    (hinv : ∀ (g : G), ∀ x ∈ D, g • x ∈ D)
    (hD : ∀ x y : X, (∀ i, (e x : E) ∈ S i ↔ (e y : E) ∈ S i) → x ∈ D → y ∈ D) :
    ∃ K : RelGCWComplex.{0, 0} G (univ : Set X) D,
      univ ⊆ K.skeletonLT (finrank ℝ E) ∧
      ∀ q, 0 < q → (∀ x ∈ D, ∃ i, (e x : E) ∈ S i ∧ finrank ℝ (S i) ≤ q) →
        IsZero (integralCohomology D q) := by
  let _ := OrderCone.sphereAction (G := G) (T := sphere (0 : E) 1) mem_sphere_iff_norm hnorm
  let _ := sphereCW G S
  have hact : IsCellularAction G (univ : Set (sphere (0 : E) 1)) :=
    OrderCone.isCellularAction (isConePartition_forms G S) isRadial_norm mem_sphere_iff_norm
      hnorm (forms_smul S) (fun _ _ h ↦ eq_of_forms_eq S h) fun g ↦
        ⟨{  toFun := fun x ↦ g • x
            invFun := fun x ↦ g⁻¹ • x
            map_add' := smul_add g
            map_smul' := fun c x ↦ smul_comm g c x
            left_inv := inv_smul_smul g
            right_inv := smul_inv_smul g }, fun _ ↦ rfl⟩
  have : ContinuousConstSMul G (sphere (0 : E) 1) := ⟨fun g ↦ by
    let L : E →ₗ[ℝ] E := DistribSMul.toLinearMap ℝ E g
    exact (L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  have : ContinuousSMul G (sphere (0 : E) 1) := continuousSMul_of_discreteTopology G _
  have he' : ∀ (g : G) x, e (g • x) = g • e x := fun g x ↦ Subtype.ext (he g x)
  let D' : Set (sphere (0 : E) 1) := e.symm ⁻¹' D
  have hD' (x : X) : e x ∈ D' ↔ x ∈ D := by
    change e.symm (e x) ∈ D ↔ _
    rw [e.symm_apply_apply]
  have hcell : ∀ z, ∀ x ∈ D', x.1 ∈ OrderCone.orderCone (forms G S) z →
      ∀ y : sphere (0 : E) 1, y.1 ∈ OrderCone.orderCone (forms G S) z → y ∈ D' := by
    intro z x hx hxz y hyz
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    rw [hD'] at hx ⊢
    exact hD p q (fun i ↦ (mem_iff_of_mem_orderCone S i hxz).trans
      (mem_iff_of_mem_orderCone S i hyz).symm) hx
  have hcl' : IsClosed D' := hcl.preimage e.symm.continuous
  have hinv' : ∀ (g : G), ∀ x ∈ D', g • x ∈ D' := by
    intro g x hx
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [← he', hD']
    exact hinv g p ((hD' p).1 hx)
  let F : RelCWComplex.Subcomplex (univ : Set (sphere (0 : E) 1)) :=
    { carrier := D'
      I := fun n ↦ {i | RelCWComplex.openCell n i ⊆ D'}
      closed' := hcl'
      union' := by
        rw [empty_union]
        refine Subset.antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ i.2) fun x hx ↦ ?_
        have hxu : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set (sphere (0 : E) 1)) n),
            RelCWComplex.openCell n j := by
          rw [CWComplex.iUnion_openCell_eq_complex]
          exact mem_univ x
        simp only [mem_iUnion] at hxu ⊢
        obtain ⟨n, i, hi⟩ := hxu
        obtain ⟨z, -, hz⟩ := exists_openCell_eq i
        exact ⟨n, ⟨i, fun y hy ↦ hcell z x hx ((hz x).1 hi) y ((hz y).1 hy)⟩, hi⟩ }
  let K := ((hact.toRelGCWComplex F hinv').preimageHomeomorph e he').copy (C' := univ) (D' := D)
    preimage_univ.symm (ext fun x ↦ (hD' x).symm)
  refine ⟨K, fun x _ ↦ ?_, fun q hq hDq ↦ ?_⟩
  · change e x ∈ (hact.toRelGCWComplex F hinv').skeletonLT _
    rw [IsCellularAction.toRelGCWComplex_skeletonLT]
    refine .inr ?_
    have hxu : e x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set (sphere (0 : E) 1)) n),
        RelCWComplex.openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    simp only [mem_iUnion] at hxu
    obtain ⟨n, i, hi⟩ := hxu
    obtain ⟨z, hn, -⟩ := exists_openCell_eq i
    have h1 := Submodule.finrank_le (Submodule.span ℝ (OrderCone.orderCone (forms G S) z))
    rw [SetLike.mem_coe, RelCWComplex.mem_skeletonLT_iff]
    exact .inr ⟨n, by exact_mod_cast (show n < finrank ℝ E by omega), i, hi⟩
  · let _ : CWComplex D' := inferInstanceAs (CWComplex (F : Set (sphere (0 : E) 1)))
    have h1 : IsZero (integralCohomology D' q) := by
      refine isZero_singularCohomology_of_isEmpty_cell_gt D' Fundamental.Z Fundamental.Z
        (d := q - 1) (fun m hm ↦ ⟨fun j ↦ ?_⟩) (by omega)
      obtain ⟨i, hi⟩ : {i : RelCWComplex.cell (univ : Set (sphere (0 : E) 1)) m //
        RelCWComplex.openCell m i ⊆ D'} := j
      obtain ⟨z, hn, hz⟩ := exists_openCell_eq i
      obtain ⟨p, hp⟩ := e.surjective (RelCWComplex.map m i 0)
      have hpi : e p ∈ RelCWComplex.openCell m i := hp ▸ RelCWComplex.map_zero_mem_openCell m i
      obtain ⟨k, hk, hkq⟩ := hDq p ((hD' p).1 (hi hpi))
      have h2 : finrank ℝ (Submodule.span ℝ (OrderCone.orderCone (forms G S) z)) ≤
          finrank ℝ (S k) := Submodule.finrank_mono (Submodule.span_le.2 fun y hy ↦ by
        rw [← OrderCone.orderCone_eq_of_mem ((hz _).1 hpi)] at hy
        exact (mem_iff_of_mem_orderCone S k hy).2 hk)
      omega
    let i : TopCat.of D ≅ TopCat.of D' := TopCat.isoOfHomeo (e.subtype fun x ↦ (hD' x).symm)
    exact h1.of_iso ((singularCohomologyFunctor Fundamental.Z ℤ Fundamental.Z q).mapIso i.symm.op)

end TopComb.UnitSphere
