module

public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Representation spheres of finite groups relative to unions of linear subspheres

Let a finite group `G` act linearly on the finite-dimensional real vector space `V`, and let `S_i`,
`i ∈ ι`, be a finite family of linear subspaces of `V`. The complex of order cones on
`S^V = V ∪ {∞}` for the family of linear forms in `TopComb.RepSphere.forms` can be refined by forms
which define the subspaces `S_i`. Then every closed invariant subspace `D` of `S^V` for which
`D ∩ V` is a union of some of the `S_i` is a subcomplex.

* `TopComb.RepSphere.subspaceForms`: the refined family of linear forms.
* `TopComb.RepSphere.exists_relGCWComplex_subspaces`: the pair `(S^V, D)` is a relative
  `G`-complex of dimension at most `dim V`, and `H^q(D; ℤ) = 0` if `D ∩ V` is a union of subspaces
  of dimension less than `q`.

This is used for the pairs consisting of the sphere `S^{V^K}` and its points with isotropy group
larger than `K`, for the finite group `WK`, `K` a subgroup of a compact Lie group (T. tom Dieck,
*Transformation Groups*, II (4.11), pp. 126–127).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric Topology Module Filter OnePoint TauCeti
open TopComb.CW TopComb.CW.ConeCell TopComb.CW.ConeComplex

universe u v

namespace TopComb

/-- Each linear subspace of a vector space is the kernel of an endomorphism. -/
theorem exists_linearMap_ker_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : Submodule k V) : ∃ p : V →ₗ[k] V, LinearMap.ker p = S := by
  obtain ⟨s, hs⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  refine ⟨s.comp S.mkQ, ?_⟩
  rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.2 (LinearMap.injective_of_comp_eq_id _ _ hs),
    Submodule.comap_bot, S.ker_mkQ]

namespace RepSphere

/-- The indices of the refined family of linear forms: the indices of `TopComb.RepSphere.forms`, and
one index for each `g ∈ G`, each subspace of the family and each coordinate. -/
inductive SubspaceFormIndex (G : Type v) (ι : Type*) (n : ℕ)
  /-- The forms of `TopComb.RepSphere.forms`. -/
  | base (i : FormIndex G n) : SubspaceFormIndex G ι n
  /-- The coordinates of `p_i(g⁻¹ v)`, where `p_i` is an endomorphism with kernel `S_i`. -/
  | sub (g : G) (i : ι) (j : Fin n) : SubspaceFormIndex G ι n

variable {G : Type v} [Group G] {ι : Type*}

instance (n : ℕ) : MulAction G (SubspaceFormIndex G ι n) where
  smul g x := match x with
    | .base i => .base (g • i)
    | .sub h i j => .sub (g * h) i j
  one_smul x := by
    cases x with
    | base i => exact congrArg SubspaceFormIndex.base (one_smul G i)
    | sub h i j => exact congrArg (SubspaceFormIndex.sub · i j) (one_mul h)
  mul_smul g g' x := by
    cases x with
    | base i => exact congrArg SubspaceFormIndex.base (mul_smul g g' i)
    | sub h i j => exact congrArg (SubspaceFormIndex.sub · i j) (mul_assoc g g' h)

instance [Finite G] [Finite ι] (n : ℕ) : Finite (SubspaceFormIndex G ι n) :=
  Finite.of_surjective (α := FormIndex G n ⊕ G × ι × Fin n)
    (Sum.elim .base fun p ↦ .sub p.1 p.2.1 p.2.2) (by
      rintro (i | ⟨g, i, j⟩)
      exacts [⟨.inl i, rfl⟩, ⟨.inr (g, i, j), rfl⟩])

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

variable (G) in
/-- The refined finite invariant family of linear forms on `V ⊕ ℝ` for a family of linear subspaces
`S_i` of `V`. -/
def subspaceForms (S : ι → Submodule ℝ V) :
    SubspaceFormIndex G ι (finrank ℝ V) → RepPlus V →L[ℝ] ℝ
  | .base i => forms G V i
  | .sub g i j => (LinearMap.toContinuousLinearMap (((LinearMap.proj j).comp
      (finBasis ℝ V).equivFun.toLinearMap).comp ((exists_linearMap_ker_eq (S i)).choose.comp
        (DistribSMul.toLinearMap ℝ V g⁻¹)))).comp (ContinuousLinearMap.fst ℝ V ℝ)

variable (S : ι → Submodule ℝ V)

theorem subspaceForms_sub (g : G) (i : ι) (j : Fin (finrank ℝ V)) (x : RepPlus V) :
    subspaceForms G S (.sub g i j) x =
      (finBasis ℝ V).equivFun ((exists_linearMap_ker_eq (S i)).choose (g⁻¹ • x.1)) j := rfl

theorem subspaceForms_smul (g : G) (i : SubspaceFormIndex G ι (finrank ℝ V)) (x : RepPlus V) :
    subspaceForms G S (g • i) (g • x) = subspaceForms G S i x := by
  cases i with
  | base i => exact forms_smul g i x
  | sub h i j =>
    refine (subspaceForms_sub S (g * h) i j (g • x)).trans ?_
    rw [subspaceForms_sub, smul_def, smul_smul, mul_inv_rev, inv_mul_cancel_right]

theorem eq_of_subspaceForms_eq {x y : RepPlus V}
    (h : ∀ i, subspaceForms G S i x = subspaceForms G S i y) : x = y :=
  eq_of_forms_eq fun i ↦ h (.base i)

/-- A subspace of the family is a union of order cones, after adding the summand `ℝ`. -/
theorem mem_iff_of_mem_orderCone (i : ι) {x y : RepPlus V}
    (h : y ∈ OrderCone.orderCone (subspaceForms G S) x) : y.1 ∈ S i ↔ x.1 ∈ S i := by
  have h1 (z : RepPlus V) : z.1 ∈ S i ↔ ∀ j, subspaceForms G S (.sub 1 i j) z =
      subspaceForms G S (.base .zero) z := by
    conv_lhs => rw [← (exists_linearMap_ker_eq (S i)).choose_spec, LinearMap.mem_ker,
      ← (finBasis ℝ V).equivFun.map_eq_zero_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [subspaceForms_sub, inv_one, one_smul]
    rfl
  rw [h1, h1]
  exact forall_congr' fun j ↦ OrderCone.eq_iff_of_mem h _ _

section Complex

variable (G) [Finite G] [Finite ι]

theorem isConePartition_subspaceForms :
    IsConePartition (OrderCone.orderCones (subspaceForms G S)) :=
  OrderCone.isConePartition (.base .zero) rfl fun _ hx ↦
    eq_of_subspaceForms_eq (G := G) S fun i ↦ (hx i).trans (map_zero _).symm

variable [ContinuousConstSMul G V]

/-- The complex of order cones of the refined family on the invariant sphere of `V ⊕ ℝ`. -/
abbrev subspaceCW : CWComplex (univ : Set (sphere G V)) :=
  cw (isConePartition_subspaceForms G S) (isRadial_radius (G := G) (V := V)) fun _ ↦ Iff.rfl

theorem isCellularAction_subspaceCW :
    letI := subspaceCW G S
    IsCellularAction G (univ : Set (sphere G V)) :=
  OrderCone.isCellularAction (isConePartition_subspaceForms G S) isRadial_radius (fun _ ↦ Iff.rfl)
    radius_smul (subspaceForms_smul S) (fun _ _ h ↦ eq_of_subspaceForms_eq S h) fun g ↦
      ⟨{  toFun := fun x ↦ g • x
          invFun := fun x ↦ g⁻¹ • x
          map_add' := fun x y ↦ Prod.ext (smul_add g x.1 y.1) rfl
          map_smul' := fun c x ↦ Prod.ext (smul_comm g c x.1) rfl
          left_inv := inv_smul_smul g
          right_inv := smul_inv_smul g }, fun _ ↦ rfl⟩

variable {G S}

/-- Every open cell is the part of the sphere in an order cone. -/
theorem exists_openCell_subspaceCW_eq {n : ℕ} :
    letI := subspaceCW G S
    ∀ i : RelCWComplex.cell (univ : Set (sphere G V)) n, ∃ z : RepPlus V,
      finrank ℝ (Submodule.span ℝ (OrderCone.orderCone (subspaceForms G S) z)) = n + 1 ∧
      ∀ x : sphere G V, x ∈ RelCWComplex.openCell n i ↔
        x.1 ∈ OrderCone.orderCone (subspaceForms G S) z := by
  let _ := subspaceCW G S
  rintro (⟨_, ⟨z, rfl⟩, h0, hn⟩ : Cell (OrderCone.orderCones (subspaceForms G S)) n)
  have ho := openCell_eq (T := sphere G V) (isConePartition_subspaceForms G S) isRadial_radius
    (fun _ ↦ Iff.rfl) n ⟨_, ⟨z, rfl⟩, h0, hn⟩
  exact ⟨z, hn, fun x ↦ ⟨fun h ↦ ho.le h, fun h ↦ ho.ge h⟩⟩

omit [Finite G] [Finite ι] [ContinuousConstSMul G V] in
/-- The dimension of a cell with first coordinates in the subspace `F` is at most `dim F`. -/
theorem le_finrank_of_forall_mem {n : ℕ} {z : RepPlus V} (F : Submodule ℝ V)
    (hn : finrank ℝ (Submodule.span ℝ (OrderCone.orderCone (subspaceForms G S) z)) = n + 1)
    (hF : ∀ y ∈ OrderCone.orderCone (subspaceForms G S) z, y.1 ∈ F) : n ≤ finrank ℝ F := by
  let F' : Submodule ℝ (RepPlus V) := (F.prod ⊤ : Submodule ℝ (V × ℝ))
  have h1 := Submodule.finrank_mono (Submodule.span_le.2 fun y hy ↦ ⟨hF y hy, trivial⟩ :
    Submodule.span ℝ (OrderCone.orderCone (subspaceForms G S) z) ≤ F')
  have h2 : finrank ℝ F' ≤ finrank ℝ (F × ℝ) := by
    let L : F' →ₗ[ℝ] F × ℝ :=
      { toFun := fun y ↦ (⟨y.1.1, y.2.1⟩, y.1.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := L) fun y y' h ↦ ?_
    exact Subtype.ext (Prod.ext (congrArg (fun z : F × ℝ ↦ z.1.1) h)
      (congrArg (fun z : F × ℝ ↦ z.2) h))
  rw [finrank_prod, finrank_self] at h2
  omega

omit [Finite ι] in
/-- The first coordinate vanishes on the cone of the point `(0, 1)`. -/
theorem fst_eq_zero_of_mem_orderCone_pole {y : RepPlus V}
    (hy : y ∈ OrderCone.orderCone (subspaceForms G S) (pole G V).1) : y.1 = 0 := by
  refine (finBasis ℝ V).equivFun.injective (funext fun i ↦ ?_)
  have h2 := (OrderCone.eq_iff_of_mem hy (.base (.coord 1 i)) (.base .zero)).2 (by
    change forms G V (.coord 1 i) (pole G V).1 = 0
    rw [forms_coord, coe_pole, smul_zero, map_zero]
    rfl)
  change forms G V (.coord 1 i) y = 0 at h2
  rw [forms_coord, inv_one, one_smul] at h2
  rw [h2, map_zero]
  rfl

omit [Finite ι] in
/-- The point `(0, 1)` is a cell. -/
theorem eq_pole_of_mem_orderCone {z : RepPlus V} {y : sphere G V}
    (hz : (pole G V).1 ∈ OrderCone.orderCone (subspaceForms G S) z)
    (hy : y.1 ∈ OrderCone.orderCone (subspaceForms G S) z) : y = pole G V := by
  rw [← OrderCone.orderCone_eq_of_mem hz] at hy
  have h5 := fst_eq_zero_of_mem_orderCone_pole hy
  have h4 : 0 < y.1.2 := (OrderCone.lt_iff_of_mem hy (.base .zero) (.base .height)).2 (by
    change (0 : ℝ) < 1
    exact one_pos)
  have h6 := mem_sphere_iff.1 y.2
  rw [h5, invNorm_zero] at h6
  have h7 : y.1.2 = 1 := by nlinarith
  exact Subtype.ext (Prod.ext h5 h7)

/-- The inverse stereographic projection preserves linear subspaces. -/
theorem homeomorph_coe_mem_iff (F : Submodule ℝ V) (v : V) :
    (homeomorph G V v).1.1 ∈ F ↔ v ∈ F := by
  change (2 / (invNorm G v ^ 2 + 1)) • v ∈ F ↔ v ∈ F
  exact F.smul_mem_iff (by positivity)

end Complex

/-- **The sphere `S^V` relative to a union of linear subspheres.** Let `G` be a finite discrete
group, `S_i` a finite family of linear subspaces of the representation `V`, and `D` a closed
invariant subspace of `S^V` such that `D ∩ V` is a union of some of the `S_i`: if `v ∈ D` and `w`
belongs to the same subspaces `S_i` as `v`, then `w ∈ D`. The pair `(S^V, D)` is a relative
`G`-complex of dimension at most `dim V`. If each point of `D ∩ V` lies in a subspace `S_i` of
dimension less than `q`, `q > 0`, then `H^q(D; ℤ) = 0`. -/
theorem exists_relGCWComplex_subspaces {ι : Type*} [Finite ι] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : Type} [Group G] [Finite G] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G V]
    (S : ι → Submodule ℝ V) {D : Set (OnePoint V)} (hcl : IsClosed D)
    (hinv : ∀ (g : G), ∀ x ∈ D, g • x ∈ D)
    (hD : ∀ v w : V, (∀ i, v ∈ S i ↔ w ∈ S i) → (v : OnePoint V) ∈ D → (w : OnePoint V) ∈ D) :
    ∃ K : RelGCWComplex.{0, 0} G (univ : Set (OnePoint V)) D,
      univ ⊆ K.skeletonLT (finrank ℝ V + 1) ∧
      ∀ q, 0 < q → (∀ v : V, (v : OnePoint V) ∈ D → ∃ i, v ∈ S i ∧ finrank ℝ (S i) < q) →
        IsZero (integralCohomology D q) := by
  have : ContinuousSMul G (sphere G V) := continuousSMul_of_discreteTopology G _
  let _ := subspaceCW G S
  have hact := isCellularAction_subspaceCW G S
  let e := homeomorph G V
  have he : ∀ (g : G) x, e (g • x) = g • e x := homeomorph_smul
  let D' : Set (sphere G V) := e.symm ⁻¹' D
  have hD' (x : OnePoint V) : e x ∈ D' ↔ x ∈ D := by
    change e.symm (e x) ∈ D ↔ _
    rw [e.symm_apply_apply]
  have hcell : ∀ z, ∀ x ∈ D', x.1 ∈ OrderCone.orderCone (subspaceForms G S) z →
      ∀ y : sphere G V, y.1 ∈ OrderCone.orderCone (subspaceForms G S) z → y ∈ D' := by
    intro z x hx hxz y hyz
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    rw [hD'] at hx ⊢
    cases p with
    | infty => rwa [e.injective (eq_pole_of_mem_orderCone hxz hyz)]
    | coe v =>
      cases q with
      | infty => rwa [← e.injective (eq_pole_of_mem_orderCone hyz hxz)]
      | coe w =>
        refine hD v w (fun i ↦ ?_) hx
        rw [← homeomorph_coe_mem_iff (G := G), ← homeomorph_coe_mem_iff (G := G) (S i) w]
        exact (mem_iff_of_mem_orderCone S i hxz).trans (mem_iff_of_mem_orderCone S i hyz).symm
  have hcl' : IsClosed D' := hcl.preimage e.symm.continuous
  have hinv' : ∀ (g : G), ∀ x ∈ D', g • x ∈ D' := by
    intro g x hx
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [← he, hD']
    exact hinv g p ((hD' p).1 hx)
  let E : RelCWComplex.Subcomplex (univ : Set (sphere G V)) :=
    { carrier := D'
      I := fun n ↦ {i | RelCWComplex.openCell n i ⊆ D'}
      closed' := hcl'
      union' := by
        rw [empty_union]
        refine Subset.antisymm (iUnion_subset fun n ↦ iUnion_subset fun i ↦ i.2) fun x hx ↦ ?_
        have hxu : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set (sphere G V)) n),
            RelCWComplex.openCell n j := by
          rw [CWComplex.iUnion_openCell_eq_complex]
          exact mem_univ x
        simp only [mem_iUnion] at hxu ⊢
        obtain ⟨n, i, hi⟩ := hxu
        obtain ⟨z, -, hz⟩ := exists_openCell_subspaceCW_eq i
        exact ⟨n, ⟨i, fun y hy ↦ hcell z x hx ((hz x).1 hi) y ((hz y).1 hy)⟩, hi⟩ }
  let K := ((hact.toRelGCWComplex E hinv').preimageHomeomorph e he).copy (C' := univ) (D' := D)
    preimage_univ.symm (ext fun x ↦ (hD' x).symm)
  refine ⟨K, fun x _ ↦ ?_, fun q hq hDq ↦ ?_⟩
  · change e x ∈ (hact.toRelGCWComplex E hinv').skeletonLT _
    rw [IsCellularAction.toRelGCWComplex_skeletonLT]
    refine .inr ?_
    have hxu : e x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set (sphere G V)) n),
        RelCWComplex.openCell n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    simp only [mem_iUnion] at hxu
    obtain ⟨n, i, hi⟩ := hxu
    obtain ⟨z, hn, -⟩ := exists_openCell_subspaceCW_eq i
    have h1 := le_finrank_of_forall_mem ⊤ hn fun _ _ ↦ trivial
    rw [finrank_top] at h1
    rw [SetLike.mem_coe, RelCWComplex.mem_skeletonLT_iff]
    exact .inr ⟨n, by exact_mod_cast Nat.lt_succ_of_le h1, i, hi⟩
  · let _ : CWComplex D' := inferInstanceAs (CWComplex (E : Set (sphere G V)))
    have h1 : IsZero (integralCohomology D' q) := by
      refine isZero_singularCohomology_of_isEmpty_cell_gt D' Fundamental.Z Fundamental.Z
        (d := q - 1) (fun m hm ↦ ⟨fun j ↦ ?_⟩) (by omega)
      obtain ⟨i, hi⟩ : {i : RelCWComplex.cell (univ : Set (sphere G V)) m //
        RelCWComplex.openCell m i ⊆ D'} := j
      obtain ⟨z, hn, hz⟩ := exists_openCell_subspaceCW_eq i
      obtain ⟨p, hp⟩ := e.surjective (RelCWComplex.map m i 0)
      have hpi : e p ∈ RelCWComplex.openCell m i := hp ▸ RelCWComplex.map_zero_mem_openCell m i
      have hpD : p ∈ D := (hD' p).1 (hi hpi)
      have hpz := (hz _).1 hpi
      cases p with
      | infty =>
        have h2 := le_finrank_of_forall_mem ⊥ hn fun y hy ↦ ?_
        · rw [finrank_bot] at h2
          omega
        · rw [← OrderCone.orderCone_eq_of_mem hpz] at hy
          exact (Submodule.mem_bot ℝ).2 (fst_eq_zero_of_mem_orderCone_pole hy)
      | coe v =>
        obtain ⟨k, hk, hkq⟩ := hDq v hpD
        have h2 := le_finrank_of_forall_mem (S k) hn fun y hy ↦ by
          rw [← OrderCone.orderCone_eq_of_mem hpz] at hy
          exact (mem_iff_of_mem_orderCone S k hy).2 ((homeomorph_coe_mem_iff (S k) v).2 hk)
        omega
    let i : TopCat.of D ≅ TopCat.of D' := TopCat.isoOfHomeo (e.subtype fun x ↦ (hD' x).symm)
    exact h1.of_iso ((singularCohomologyFunctor Fundamental.Z ℤ Fundamental.Z q).mapIso i.symm.op)

end RepSphere

end TopComb
