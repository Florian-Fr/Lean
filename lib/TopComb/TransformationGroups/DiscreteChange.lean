module

public import TopComb.TransformationGroups.DiscreteIndex

/-!
# Intrinsic and induced homogeneous coordinates

An equivariant point with source `H/K` determines one with source `G/K`.
The same change of coordinates identifies orbit maps with the subspace of orbit
maps which preserve the distinguished restricted orbit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction
open scoped unitInterval

universe u

namespace TopComb.DiscreteSubgroup

open DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} (K : Subgroup H)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem fixed_eq :
    {a : X | ∀ h ∈ K, h • a = a} = {a : X | ∀ g ∈ K.map H.subtype, g • a = a} := by
  ext a
  constructor
  · rintro p g ⟨h, hh, rfl⟩
    exact p h hh
  · intro p h hh
    exact p h.val ⟨h, hh, rfl⟩

/-- Extension from `H/K` to `G/K` is a homeomorphism of equivariant mapping spaces. -/
def expand : EquivariantMap H (H ⧸ K) X ≃ₜ EquivariantMap G (G ⧸ K.map H.subtype) X :=
  (fixedPointHomeomorph K).trans ((Homeomorph.setCongr (fixed_eq K)).trans
    (fixedPointHomeomorph _).symm)

theorem expand_one (b : EquivariantMap H (H ⧸ K) X) :
    expand K b (QuotientGroup.mk (1 : G)) = b (QuotientGroup.mk (1 : H)) :=
  congrArg Subtype.val ((fixedPointHomeomorph (K.map H.subtype)).apply_symm_apply
    ((Homeomorph.setCongr (fixed_eq K)) (fixedPointHomeomorph K b)))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fixed_one (h : H) (hh : h ∈ K) :
    h • (QuotientGroup.mk (1 : G) : G ⧸ K.map H.subtype) = QuotientGroup.mk (1 : G) := by
  change (h : G) • ((1 : G) : G ⧸ K.map H.subtype) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  symm
  apply QuotientGroup.eq.mpr
  simp only [inv_one, one_mul]
  exact ⟨h, hh, rfl⟩

/-- Inclusion of the distinguished orbit. -/
def embedOrbit : EquivariantMap H (H ⧸ K) (G ⧸ K.map H.subtype) :=
  (fixedPointEquiv K).symm ⟨QuotientGroup.mk (1 : G), fixed_one K⟩

theorem embedOrbit_mk (h : H) : embedOrbit K (QuotientGroup.mk h) =
    QuotientGroup.mk (h : G) := by
  have e : embedOrbit K (QuotientGroup.mk (1 : H)) = QuotientGroup.mk (1 : G) :=
    congrArg Subtype.val ((fixedPointEquiv K).apply_symm_apply
      ⟨QuotientGroup.mk (1 : G), fixed_one K⟩)
  rw [apply_mk_eq_smul, e]
  change (h : G) • ((1 : G) : G ⧸ K.map H.subtype) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem embedOrbit_injective : Function.Injective (embedOrbit K) := by
  intro a b
  induction a using QuotientGroup.induction_on with
  | H s =>
    induction b using QuotientGroup.induction_on with
    | H t =>
      rw [embedOrbit_mk, embedOrbit_mk, QuotientGroup.eq]
      rintro ⟨h, hh, he⟩
      apply QuotientGroup.eq.mpr
      have : h = s⁻¹ * t := Subtype.ext he
      exact this ▸ hh

theorem expand_embed (b : EquivariantMap H (H ⧸ K) X) (q : H ⧸ K) :
    expand K b (embedOrbit K q) = b q := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [embedOrbit_mk, apply_mk_eq_smul, expand_one, apply_mk_eq_smul K b h]
    rfl

variable [hH : IsClosed (H : Set G)] (x y z : DiscreteFundamental H X)

/-- Write the subgroup point as a `G`-point in induced coordinates. -/
def indObj : DiscreteSubgroup X H :=
  ⟨⟨x.sub.map H.subtype, hH.isClosedEmbedding_subtypeVal.isClosedMap _ x.closed,
    expand x.sub x.map⟩, by rintro _ ⟨h, _, rfl⟩; exact h.property⟩

variable [CompactSpace H]

/-- The extension of orbit maps, continuous in the compact-open topology. -/
def baseExpand : C(EquivariantMap H x.Orb y.Orb,
    EquivariantMap G (indObj x).obj.Orb (indObj y).obj.Orb) :=
  ContinuousMap.comp ⟨expand x.sub, (expand x.sub).continuous⟩ (eqPost (embedOrbit y.sub))

theorem baseExpand_embed (a : EquivariantMap H x.Orb y.Orb) (q : x.Orb) :
    baseExpand x y a (embedOrbit x.sub q) = embedOrbit y.sub (a q) :=
  expand_embed x.sub ((embedOrbit y.sub).comp a) q

theorem baseExpand_one (a : EquivariantMap H x.Orb y.Orb) :
    baseExpand x y a (indObj x).obj.basePt = embedOrbit y.sub (a x.basePt) :=
  expand_one x.sub ((embedOrbit y.sub).comp a)

theorem expand_comp (a : EquivariantMap H x.Orb y.Orb) (b : EquivariantMap H y.Orb X) :
    (expand y.sub b).comp (baseExpand x y a) = expand x.sub (b.comp a) := by
  apply (fixedPointEquiv (x.sub.map H.subtype)).injective
  apply Subtype.ext
  change expand y.sub b (baseExpand x y a (indObj x).obj.basePt) = _
  rw [baseExpand_one, expand_embed]
  exact (expand_one x.sub (b.comp a)).symm


theorem baseExpand_id :
    baseExpand x x (EquivariantMap.id _ _) = EquivariantMap.id _ _ := by
  apply (fixedPointEquiv (indObj x).obj.sub).injective
  apply Subtype.ext
  exact (baseExpand_one x x _).trans (embedOrbit_mk x.sub (1 : H))

theorem baseExpand_comp (a : EquivariantMap H x.Orb y.Orb)
    (b : EquivariantMap H y.Orb z.Orb) :
    baseExpand x z (b.comp a) = (baseExpand y z b).comp (baseExpand x y a) := by
  apply (fixedPointEquiv (indObj x).obj.sub).injective
  apply Subtype.ext
  change baseExpand x z _ (indObj x).obj.basePt =
    baseExpand y z b (baseExpand x y a (indObj x).obj.basePt)
  rw [baseExpand_one, baseExpand_one, baseExpand_embed]
  rfl

theorem baseExpand_injective : Function.Injective (baseExpand x y) := by
  intro a b e
  apply (fixedPointEquiv x.sub).injective
  apply Subtype.ext
  apply embedOrbit_injective y.sub
  change embedOrbit y.sub (a x.basePt) = embedOrbit y.sub (b x.basePt)
  rw [← baseExpand_one, ← baseExpand_one, e]

theorem baseExpand_mem (a : EquivariantMap H x.Orb y.Orb) :
    baseExpand x y a (indObj x).obj.basePt ∈ orbit H (indObj y).obj.basePt := by
  rw [baseExpand_one]
  obtain ⟨h, he⟩ := Quotient.mk_surjective (a x.basePt)
  refine ⟨h, ?_⟩
  rw [← he]
  change (h : G) • ((1 : G) : G ⧸ y.sub.map H.subtype) = embedOrbit y.sub (QuotientGroup.mk h)
  rw [embedOrbit_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem baseExpand_surjective (f : EquivariantMap G (indObj x).obj.Orb (indObj y).obj.Orb)
    (hf : f (indObj x).obj.basePt ∈ orbit H (indObj y).obj.basePt) :
    ∃ a, baseExpand x y a = f := by
  obtain ⟨h, he⟩ := hf
  let q : y.Orb := QuotientGroup.mk h
  have heq : embedOrbit y.sub q = f (indObj x).obj.basePt := by
    change embedOrbit y.sub (QuotientGroup.mk h) = _
    rw [embedOrbit_mk, ← he]
    change _ = (h : G) • ((1 : G) : G ⧸ y.sub.map H.subtype)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have hq : ∀ k ∈ x.sub, k • q = q := by
    intro k hk
    apply embedOrbit_injective y.sub
    rw [(embedOrbit y.sub).map_smul, heq]
    exact (fixedPointEquiv (indObj x).obj.sub f).property k.val ⟨k, hk, rfl⟩
  let a := (fixedPointEquiv x.sub).symm ⟨q, hq⟩
  have ha : a x.basePt = q := congrArg Subtype.val ((fixedPointEquiv x.sub).apply_symm_apply
    (⟨q, hq⟩ : {z : y.Orb // ∀ k ∈ x.sub, k • z = z}))
  refine ⟨a, (fixedPointEquiv (indObj x).obj.sub).injective (Subtype.ext ?_)⟩
  exact (baseExpand_one x y a).trans ((congrArg (embedOrbit y.sub) ha).trans heq)


variable [CompactSpace G]

/-- A path whose endpoints are induced lifts uniquely to subgroup coordinates. -/
theorem baseExpand_path [Finite (G ⧸ H)] (a b : EquivariantMap H x.Orb y.Orb)
    (p : Path (baseExpand x y a) (baseExpand x y b)) :
    ∃ q : Path a b, q.map (baseExpand x y).continuous = p := by
  have hm (s : I) : p s (indObj x).obj.basePt ∈ orbit H (indObj y).obj.basePt :=
    (piece_eq H).mp ((piece_path H p s).trans ((piece_eq H).mpr (baseExpand_mem x y a)))
  choose q hq using fun s => baseExpand_surjective x y (p s) (hm s)
  have hc : Continuous q := by
    apply (fixedPointHomeomorph x.sub).isEmbedding.continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    have : IsClosed ((y.sub.map H.subtype) : Set G) := (indObj y).obj.closed
    apply ((embedOrbit y.sub).continuous.isClosedEmbedding
      (embedOrbit_injective y.sub)).isEmbedding.continuous_iff.mpr
    change Continuous (fun s => embedOrbit y.sub (q s x.basePt))
    simp_rw [← baseExpand_one, hq]
    exact (continuous_eval_const (F := C((indObj x).obj.Orb, (indObj y).obj.Orb))
      (indObj x).obj.basePt).comp
        (EquivariantMap.isInducing_toContinuousMap.continuous.comp p.continuous)
  exact ⟨⟨⟨q, hc⟩, baseExpand_injective x y ((hq 0).trans p.source),
      baseExpand_injective x y ((hq 1).trans p.target)⟩, Path.ext (funext hq)⟩

omit [CompactSpace G] [CompactSpace H] in
/-- Every point expressed in induced coordinates comes from a subgroup point. -/
theorem indObj_surjective : Function.Surjective (indObj (H := H) (X := X)) := by
  rintro ⟨⟨K, hK, b⟩, hle⟩
  change K ≤ H at hle
  let J := K.subgroupOf H
  have hJ : IsClosed (J : Set H) := hK.preimage continuous_subtype_val
  have he : J.map H.subtype = K := Subgroup.map_subgroupOf_eq_of_le hle
  suffices ∀ (L : Subgroup G) (hL : IsClosed (L : Set G)) (s : EquivariantMap G (G ⧸ L) X)
      (hle : L ≤ H), J.map H.subtype = L → ∃ a, indObj a = ⟨⟨L, hL, s⟩, hle⟩ from
    this K hK b hle he
  rintro L hL s hle' rfl
  obtain ⟨a, rfl⟩ := (expand J).surjective s
  exact ⟨⟨J, hJ, a⟩, rfl⟩

end TopComb.DiscreteSubgroup
