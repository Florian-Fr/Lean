module

public import TopComb.TransformationGroups.DiscreteSubgroup

/-!
# Lifting an orbit map to a selected subgroup orbit

For `t ∈ G/L` let `K = H ∩ G_t`. The map `G/K → G/L` with value `t` at the base coset
restricts to a homeomorphism of the distinguished `H`-orbit onto `H t`. This gives canonical
lifts both of individual maps and of paths of maps. The latter is important for injectivity
after passage to the discrete fundamental category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction
open scoped unitInterval

universe u

namespace TopComb.DiscreteSubgroup

open DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {y : DiscreteFundamental G X} (t : y.Orb)

/-- The stabilizer in the subgroup, viewed in the ambient group. -/
def isotropy : Subgroup G := H ⊓ stabilizer G t

/-- The canonical projection based at `t`. -/
def project : EquivariantMap G (G ⧸ isotropy H t) y.Orb :=
  (fixedPointEquiv (isotropy H t)).symm ⟨t, fun _ hk => hk.2⟩

omit [CompactSpace G] hH in
@[simp]
theorem project_one : project H t ((1 : G) : G ⧸ isotropy H t) = t :=
  congrArg Subtype.val ((fixedPointEquiv (isotropy H t)).apply_symm_apply
    (⟨t, fun _ hk => hk.2⟩ : {a : y.Orb // ∀ g ∈ isotropy H t, g • a = a}))

/-- The induced homogeneous point of the subgroup for this orbit. -/
def chart : DiscreteSubgroup X H where
  obj :=
    { sub := isotropy H t
      closed := hH.inter (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
      map := y.map.comp (project H t) }
  le := inf_le_left

/-- The morphism from the image of the chart to the original object. -/
def chartArrow : Arrow (chart H t).obj y :=
  ⟨project H t, Path.Homotopic.Quotient.refl _⟩

omit [CompactSpace G] in
@[simp]
theorem project_smul (h : H) :
    project H t (h • (chart H t).obj.basePt) = h • t := by
  change project H t ((h : G) • ((1 : G) : G ⧸ isotropy H t)) = _
  rw [(project H t).map_smul, project_one]
  rfl

/-- Restrict the projection to the distinguished orbit. -/
def orbitProject : orbit H (chart H t).obj.basePt → orbit H t := fun q =>
  ⟨project H t q.val, by
    obtain ⟨h, he⟩ := q.property
    exact ⟨h, by rw [← he, project_smul]⟩⟩

omit [CompactSpace G] in
theorem orbitProject_bijective : Function.Bijective (orbitProject H t) := by
  constructor
  · rintro ⟨q, h, rfl⟩ ⟨q', k, rfl⟩ e
    have he := congrArg Subtype.val e
    change project H t (h • (chart H t).obj.basePt) =
      project H t (k • (chart H t).obj.basePt) at he
    rw [project_smul, project_smul] at he
    apply Subtype.ext
    change (h : G) • ((1 : G) : G ⧸ isotropy H t) = (k : G) • ((1 : G) : G ⧸ isotropy H t)
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, QuotientGroup.eq]
    refine ⟨H.mul_mem (H.inv_mem h.property) k.property, ?_⟩
    change ((h : G)⁻¹ * (k : G)) • t = t
    rw [mul_smul, show (k : G) • t = (h : G) • t from he.symm, inv_smul_smul]
  · rintro ⟨q, h, rfl⟩
    exact ⟨⟨_, mem_orbit (chart H t).obj.basePt h⟩, Subtype.ext (project_smul H t h)⟩

/-- The inverse on the orbit is continuous by compactness. -/
def orbitHomeo : orbit H (chart H t).obj.basePt ≃ₜ orbit H t := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : CompactSpace (orbit H (chart H t).obj.basePt) :=
    (quotientStabilizerHomeomorphOrbit (G := H) (chart H t).obj.basePt).compactSpace
  have hc : Continuous (orbitProject H t) :=
    ((project H t).continuous.comp continuous_subtype_val).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (orbitProject_bijective H t)) hc

omit [CompactSpace G] in
theorem project_injective {a b : (chart H t).obj.Orb}
    (ha : a ∈ orbit H (chart H t).obj.basePt) (hb : b ∈ orbit H (chart H t).obj.basePt)
    (he : project H t a = project H t b) : a = b :=
  congrArg Subtype.val ((orbitProject_bijective H t).1
    (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext he))

/-- Lift a point inside the chosen orbit. -/
def liftPoint (q : orbit H t) : (chart H t).obj.Orb :=
  ((orbitHomeo H t).symm q).val

theorem liftPoint_mem (q : orbit H t) : liftPoint H t q ∈ orbit H (chart H t).obj.basePt :=
  ((orbitHomeo H t).symm q).property

@[simp]
theorem project_liftPoint (q : orbit H t) : project H t (liftPoint H t q) = q.val :=
  congrArg Subtype.val ((orbitHomeo H t).apply_symm_apply q)

variable {H} (x : DiscreteSubgroup X H)

/-- An arrow whose basepoint lands in the selected orbit. -/
abbrev Slice (t : y.Orb) := {a : EquivariantMap G x.obj.Orb y.Orb // a x.obj.basePt ∈ orbit H t}

theorem liftPoint_fixed (f : Slice x t) (g : G) (hg : g ∈ x.obj.sub) :
    g • liftPoint H t ⟨f.val x.obj.basePt, f.property⟩ =
      liftPoint H t ⟨f.val x.obj.basePt, f.property⟩ := by
  let q : orbit H t := ⟨f.val x.obj.basePt, f.property⟩
  apply project_injective H t _ (liftPoint_mem H t q)
  · erw [(project H t).map_smul, project_liftPoint]
    exact (fixedPointEquiv x.obj.sub f.val).property g hg
  · obtain ⟨h, he⟩ := liftPoint_mem H t q
    exact ⟨(⟨g, x.le hg⟩ : H) * h, by exact (mul_smul _ _ _).trans (congrArg ((⟨g, x.le hg⟩ : H) • ·) he)⟩

/-- Lifting is continuous for the compact-open topology, by evaluation at the base coset. -/
def liftBase (t : y.Orb) : C(Slice x t, EquivariantMap G x.obj.Orb (chart H t).obj.Orb) where
  toFun f := (fixedPointHomeomorph x.obj.sub).symm
    ⟨liftPoint H t ⟨f.val x.obj.basePt, f.property⟩, liftPoint_fixed t x f⟩
  continuous_toFun := by
    have hc : Continuous fun f : Slice x t => (⟨f.val x.obj.basePt, f.property⟩ : orbit H t) :=
      ((continuous_eval_const (F := C(x.obj.Orb, y.Orb)) x.obj.basePt).comp
        (EquivariantMap.isInducing_toContinuousMap.continuous.comp continuous_subtype_val)).subtype_mk _
    exact (fixedPointHomeomorph _).symm.continuous.comp
      ((continuous_subtype_val.comp ((orbitHomeo H t).symm.continuous.comp hc)).subtype_mk _)

theorem liftBase_one (f : Slice x t) :
    liftBase x t f x.obj.basePt = liftPoint H t ⟨f.val x.obj.basePt, f.property⟩ :=
  congrArg Subtype.val ((fixedPointHomeomorph x.obj.sub).apply_symm_apply
    (⟨_, liftPoint_fixed t x f⟩ : {q : (chart H t).obj.Orb // ∀ g ∈ x.obj.sub, g • q = q}))

theorem liftBase_mem (f : Slice x t) : liftBase x t f x.obj.basePt ∈ orbit H (chart H t).obj.basePt :=
  (liftBase_one t x f).symm ▸ liftPoint_mem H t _

theorem project_liftBase (f : Slice x t) :
    (project H t).comp (liftBase x t f) = f.val := by
  apply (fixedPointEquiv x.obj.sub).injective
  apply Subtype.ext
  change project H t (liftBase x t f x.obj.basePt) = f.val x.obj.basePt
  rw [liftBase_one, project_liftPoint]

omit [CompactSpace G] in
theorem project_mem {q : (chart H t).obj.Orb} (hq : q ∈ orbit H (chart H t).obj.basePt) :
    project H t q ∈ orbit H t :=
  (orbitProject H t ⟨q, hq⟩).property

theorem liftBase_unique (f : Slice x t) (g : EquivariantMap G x.obj.Orb (chart H t).obj.Orb)
    (hg : g x.obj.basePt ∈ orbit H (chart H t).obj.basePt)
    (h : f.val = (project H t).comp g) : liftBase x t f = g := by
  apply (fixedPointEquiv x.obj.sub).injective
  apply Subtype.ext
  apply project_injective H t (liftBase_mem t x f) hg
  exact DFunLike.congr_fun ((project_liftBase t x f).trans h) x.obj.basePt

variable [Finite (G ⧸ H)]

/-- A path of orbit maps lifts whenever its two endpoint lifts respect the subgroup. -/
theorem liftPath {a b : EquivariantMap G x.obj.Orb (chart H t).obj.Orb}
    (ha : a x.obj.basePt ∈ orbit H (chart H t).obj.basePt)
    (hb : b x.obj.basePt ∈ orbit H (chart H t).obj.basePt)
    (p : Path ((project H t).comp a) ((project H t).comp b)) :
    ∃ q : Path a b, q.map (eqPost (project H t)).continuous = p := by
  have hp (s : I) : p s x.obj.basePt ∈ orbit H t := by
    apply (piece_eq H).mp
    exact (piece_path H p s).trans ((piece_eq H).mpr (project_mem t ha))
  let u : I → Slice x t := fun s => ⟨p s, hp s⟩
  let q : Path a b :=
    { toFun := fun s => liftBase x t (u s)
      continuous_toFun := (liftBase x t).continuous.comp (p.continuous.subtype_mk hp)
      source' := liftBase_unique t x (u 0) a ha p.source
      target' := liftBase_unique t x (u 1) b hb p.target }
  exact ⟨q, Path.ext (funext fun s => project_liftBase t x (u s))⟩

end TopComb.DiscreteSubgroup
