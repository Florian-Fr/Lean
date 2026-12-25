module

public import Mathlib.RepresentationTheory.Basic
public import TopComb.ConfigurationBundle.AssociatedBundle

@[expose] public section

/-!
# The total space of a bundle that is associated to a representation

Let a group `G` act on a space `P`, let `q : P → X` be the open quotient map to the orbit space, and
let `ρ` be a representation of `G` on a vector space `U`. The space `P ×_G U`
(`AssociatedSpace P ρ`) is the quotient of `P × U` by the action `g (p, u) = (g p, ρ_g u)`.

* `FiberFrame ρ q E`: for a bundle `E` over `X`, a continuous family of linear isomorphisms
  `T_p : U → E_{q(p)}` with `T_{gp} ρ_g = T_p`;
* `FiberFrame.homeomorph`: then `P ×_G U` is homeomorphic to the total space of `E`, by
  `[p, u] ↦ (q(p), T_p u)`. This map preserves the projections to `X` and is linear on the fibres.

For a finite group `G` let `ρ` be the regular representation, on `ℝ[G]` (`regularRep G`). Then a
map `β : P → V` such that the vectors `β(h p)`, `h ∈ G`, form an orthonormal basis of the fibre of
`E` over `q(p)`, for all `p`, defines such a family (`OrthonormalFrame`), by `T_p e_h = β(h⁻¹ p)`.
-/

noncomputable section

open Module Topology
open scoped RealInnerProductSpace

namespace TopComb.ProjectionBundle

variable {G P X U V : Type} [Group G] [TopologicalSpace P] [MulAction G P] [TopologicalSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The space `P ×_G U` -/

/-- Two elements of `P × U` are equivalent if they differ by the action of an element of `G`. -/
def associatedSetoid (P : Type) [MulAction G P] (ρ : Representation ℝ G U) : Setoid (P × U) where
  r a b := ∃ g : G, g • a.1 = b.1 ∧ ρ g a.2 = b.2
  iseqv :=
    { refl := fun a ↦ ⟨1, one_smul G a.1, by rw [map_one]; rfl⟩
      symm := fun {a b} ⟨g, h, h'⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul], by
        rw [← h', ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
      trans := fun {a b c} ⟨g, h, h'⟩ ⟨k, l, l'⟩ ↦ ⟨k * g, by rw [mul_smul, h, l], by
        rw [map_mul, mul_apply_eq_comp, h', l']⟩ }

/-- **The space `P ×_G U`**: the quotient of `P × U` by the action of `G`. -/
def AssociatedSpace (P : Type) [MulAction G P] (ρ : Representation ℝ G U) : Type :=
  Quotient (associatedSetoid P ρ)

instance (ρ : Representation ℝ G U) : TopologicalSpace (AssociatedSpace P ρ) :=
  inferInstanceAs (TopologicalSpace (Quotient (associatedSetoid P ρ)))

/-- The class `[p, u]` in `P ×_G U`. -/
def associatedMk (ρ : Representation ℝ G U) (z : P × U) : AssociatedSpace P ρ :=
  Quotient.mk (associatedSetoid P ρ) z

/-- A continuous family of linear isomorphisms `T_p : U → E_{q(p)}` with `T_{gp} ρ_g = T_p`. -/
structure FiberFrame (ρ : Representation ℝ G U) (q : C(P, X)) (E : ProjectionBundle X V) where
  /-- The linear maps `T_p`. -/
  op : C(P, U →L[ℝ] V)
  /-- Left inverses of the linear maps `T_p`. -/
  coeff : C(P, V →L[ℝ] U)
  coeff_op : ∀ p u, coeff p (op p u) = u
  mem_fiber_iff : ∀ p v, v ∈ E.fiber (q p) ↔ ∃ u, op p u = v
  op_smul : ∀ (g : G) p u, op (g • p) (ρ g u) = op p u

namespace FiberFrame

variable {ρ : Representation ℝ G U} {q : C(P, X)} {E : ProjectionBundle X V}
  (T : FiberFrame ρ q E)

/-- The map `(p, u) ↦ (q(p), T_p u)` to the total space. -/
def toTotalSpace (z : P × U) : E.TotalSpace :=
  ⟨(q z.1, T.op z.1 z.2), (T.mem_fiber_iff _ _).2 ⟨z.2, rfl⟩⟩

theorem continuous_toTotalSpace : Continuous T.toTotalSpace :=
  ((q.continuous.comp continuous_fst).prodMk
    ((T.op.continuous.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _

/-- The pullback of the total space to `P` is the product `P × U`. -/
def homeomorphPullback :
    P × U ≃ₜ (Prod.map q id) ⁻¹' {z : X × V | z.2 ∈ E.fiber z.1} where
  toFun z := ⟨(z.1, T.op z.1 z.2), (T.toTotalSpace z).2⟩
  invFun z := (z.1.1, T.coeff z.1.1 z.1.2)
  left_inv z := Prod.ext rfl (T.coeff_op z.1 z.2)
  right_inv := fun ⟨⟨p, v⟩, hv⟩ ↦ Subtype.ext (Prod.ext rfl (by
    obtain ⟨u, rfl⟩ := (T.mem_fiber_iff p v).1 hv
    exact congrArg (T.op p) (T.coeff_op p u)))
  continuous_toFun := (continuous_fst.prodMk
    ((T.op.continuous.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((T.coeff.continuous.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
      (continuous_snd.comp continuous_subtype_val))

theorem isOpenQuotientMap_toTotalSpace (hq : IsOpenQuotientMap q) :
    IsOpenQuotientMap T.toTotalSpace where
  surjective := fun ⟨⟨x, v⟩, hv⟩ ↦ by
    obtain ⟨p, rfl⟩ := hq.surjective x
    obtain ⟨u, rfl⟩ := (T.mem_fiber_iff p v).1 hv
    exact ⟨(p, u), rfl⟩
  continuous := T.continuous_toTotalSpace
  isOpenMap := ((hq.isOpenMap.prodMap IsOpenMap.id).restrictPreimage
    {z : X × V | z.2 ∈ E.fiber z.1}).comp T.homeomorphPullback.isOpenMap

theorem toTotalSpace_eq_iff (hG : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (z z' : P × U) :
    T.toTotalSpace z = T.toTotalSpace z' ↔ (associatedSetoid P ρ).r z z' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (hG _ _).1 (congrArg (fun a ↦ a.1.1) h)
    have h2 : T.op z.1 z.2 = T.op z'.1 z'.2 := congrArg (fun a ↦ a.1.2) h
    refine ⟨g, hg, ?_⟩
    rw [← T.op_smul g, hg] at h2
    rw [← T.coeff_op z'.1 (ρ g z.2), h2, T.coeff_op]
  · rintro ⟨g, h, h'⟩
    refine Subtype.ext (Prod.ext ((hG _ _).2 ⟨g, h⟩) ?_)
    change T.op z.1 z.2 = T.op z'.1 z'.2
    rw [← h, ← h', T.op_smul]

/-- **The total space of an associated bundle**: `P ×_G U` is homeomorphic to the total space of
`E`, by `[p, u] ↦ (q(p), T_p u)`. -/
def homeomorph (hq : IsOpenQuotientMap q) (hG : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) :
    AssociatedSpace P ρ ≃ₜ E.TotalSpace :=
  (Quotient.congr (.refl _) fun z z' ↦ (T.toTotalSpace_eq_iff hG z z').symm).toHomeomorph
    (fun _ ↦ Iff.rfl) |>.trans
      (IsQuotientMap.homeomorph (f := ⟨T.toTotalSpace, T.continuous_toTotalSpace⟩)
        (T.isOpenQuotientMap_toTotalSpace hq).isQuotientMap)

@[simp] theorem homeomorph_mk (hq : IsOpenQuotientMap q)
    (hG : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (p : P) (u : U) :
    (homeomorph T hq hG (associatedMk ρ (p, u))).1 = (q p, T.op p u) := rfl

end FiberFrame

/-! ### The regular representation of a finite group -/

variable (G) in
/-- **The regular representation** of `G` on `ℝ[G]`, with the orthonormal basis `G`:
`(g f)(h) = f(g⁻¹ h)`. -/
def regularRep : Representation ℝ G (EuclideanSpace ℝ G) where
  toFun g :=
    { toFun f := WithLp.toLp 2 fun h ↦ f (g⁻¹ * h)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f ↦ PiLp.ext fun h ↦ by
    change f (1⁻¹ * h) = f h
    rw [inv_one, one_mul]
  map_mul' g g' := LinearMap.ext fun f ↦ PiLp.ext fun h ↦ by
    change f ((g * g')⁻¹ * h) = f (g'⁻¹ * (g⁻¹ * h))
    rw [mul_inv_rev, mul_assoc]

@[simp] theorem regularRep_apply (g : G) (f : EuclideanSpace ℝ G) (h : G) :
    regularRep G g f h = f (g⁻¹ * h) := rfl

/-- `g e_h = e_{gh}` in the regular representation. -/
theorem regularRep_single [DecidableEq G] (g h : G) :
    regularRep G g (EuclideanSpace.single h 1) = EuclideanSpace.single (g * h) (1 : ℝ) := by
  refine PiLp.ext fun k ↦ ?_
  rw [regularRep_apply, PiLp.single_apply, PiLp.single_apply]
  exact ite_congr (propext inv_mul_eq_iff_eq_mul) (fun _ ↦ rfl) fun _ ↦ rfl

variable (G) in
/-- The linear isomorphism from `ℝ[G]` with the orthonormal basis `G` to the group ring. -/
def regularRepEquiv [Finite G] : EuclideanSpace ℝ G ≃ₗ[ℝ] MonoidAlgebra ℝ G :=
  (WithLp.linearEquiv 2 ℝ (G → ℝ)).trans ((Finsupp.linearEquivFunOnFinite ℝ ℝ G).symm.trans
    (MonoidAlgebra.coeffLinearEquiv ℝ).symm)

/-- `regularRep G` is isomorphic to the left regular representation on the group ring. -/
theorem regularRepEquiv_regularRep [Finite G] (g : G) (f : EuclideanSpace ℝ G) :
    regularRepEquiv G (regularRep G g f) =
      Representation.leftRegular ℝ G g (regularRepEquiv G f) := by
  ext h
  exact (Representation.coeff_ofMulAction g (regularRepEquiv G f) h).symm

variable [Fintype G] [ContinuousConstSMul G P] (β : C(P, V))

/-- The linear maps `T_p : ℝ[G] → V` with `T_p e_h = β(h⁻¹ p)`. -/
def orbitOp (G : Type) [Group G] [MulAction G P] [Fintype G] [ContinuousConstSMul G P]
    (β : C(P, V)) : C(P, EuclideanSpace ℝ G →L[ℝ] V) where
  toFun p := ∑ h : G, (EuclideanSpace.proj h).smulRight (β (h⁻¹ • p))
  continuous_toFun := continuous_finsetSum _ fun h _ ↦
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ G) V
      (EuclideanSpace.proj h)).continuous.comp (β.continuous.comp (continuous_const_smul h⁻¹)))

theorem orbitOp_apply (p : P) (f : EuclideanSpace ℝ G) :
    orbitOp G β p f = ∑ h : G, f h • β (h⁻¹ • p) := by
  change (∑ h : G, (EuclideanSpace.proj h).smulRight (β (h⁻¹ • p))) f = _
  rw [_root_.sum_apply]
  rfl

open Classical in
/-- The linear maps `V → ℝ[G]`, `v ↦ ∑_h ⟨β(h⁻¹ p), v⟩ e_h`. -/
def orbitCoeff (G : Type) [Group G] [MulAction G P] [Fintype G] [ContinuousConstSMul G P]
    (β : C(P, V)) : C(P, V →L[ℝ] EuclideanSpace ℝ G) where
  toFun p := ∑ h : G, (innerSL ℝ (β (h⁻¹ • p))).smulRight (EuclideanSpace.single h 1)
  continuous_toFun := continuous_finsetSum _ fun h _ ↦
    ((ContinuousLinearMap.smulRightL ℝ V (EuclideanSpace ℝ G)).flip
      (EuclideanSpace.single h 1)).continuous.comp ((innerSL ℝ).continuous.comp
        (β.continuous.comp (continuous_const_smul h⁻¹)))

theorem orbitCoeff_apply (p : P) (v : V) (h : G) : orbitCoeff G β p v h = ⟪β (h⁻¹ • p), v⟫ := by
  classical
  change (∑ h : G, (innerSL ℝ (β (h⁻¹ • p))).smulRight (EuclideanSpace.single h 1)) v h = _
  rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single h]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · exact fun h' ↦ absurd (Finset.mem_univ h) h'

theorem orbitOp_smul (g : G) (p : P) (f : EuclideanSpace ℝ G) :
    orbitOp G β (g • p) (regularRep G g f) = orbitOp G β p f := by
  rw [orbitOp_apply, orbitOp_apply, ← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [regularRep_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_smul,
    inv_smul_smul]

variable {β}

theorem orbitCoeff_orbitOp {p : P} (hβ : Orthonormal ℝ fun h : G ↦ β (h • p))
    (f : EuclideanSpace ℝ G) : orbitCoeff G β p (orbitOp G β p f) = f := PiLp.ext fun h ↦ by
  rw [orbitCoeff_apply, orbitOp_apply]
  exact (hβ.comp _ inv_injective).inner_right_fintype _ h

/-- A map `β : P → V` such that the vectors `β(h p)`, `h ∈ G`, form an orthonormal basis of the
fibre of `E` over `q(p)`. -/
structure OrthonormalFrame (G : Type) [Group G] [MulAction G P] (q : C(P, X))
    (E : ProjectionBundle X V) where
  /-- The map. -/
  vec : C(P, V)
  orthonormal : ∀ p, Orthonormal ℝ fun h : G ↦ vec (h • p)
  mem_fiber_iff : ∀ p v, v ∈ E.fiber (q p) ↔
    v ∈ Submodule.span ℝ (Set.range fun h : G ↦ vec (h • p))

theorem mem_span_iff_orbitOp (p : P) (v : V) :
    v ∈ Submodule.span ℝ (Set.range fun h : G ↦ β (h • p)) ↔ ∃ f, orbitOp G β p f = v := by
  rw [← (Equiv.inv G).surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨WithLp.toLp 2 c, orbitOp_apply _ _ _⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, (orbitOp_apply _ _ _).symm⟩

/-- Orthonormal vectors `β(h p)`, `h ∈ G`, in the fibres of a bundle of rank `|G|` are bases of the
fibres. -/
def OrthonormalFrame.ofRank {q : C(P, X)} {E : ProjectionBundle X V} (β : C(P, V))
    (h : ∀ p, Orthonormal ℝ fun h : G ↦ β (h • p)) (hE : E.HasRank (Fintype.card G))
    (hmem : ∀ p, β p ∈ E.fiber (q p)) (hq : ∀ (g : G) p, q (g • p) = q p) :
    OrthonormalFrame G q E where
  vec := β
  orthonormal := h
  mem_fiber_iff p v := by
    have hfin : Module.Finite ℝ (E.fiber (q p)) :=
      finite_of_finrank_pos (by rw [hE]; exact Fintype.card_pos)
    rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun g ↦
      (hq g p ▸ hmem (g • p) : β (g • p) ∈ E.fiber (q p)))) (by
        rw [finrank_span_eq_card (h p).linearIndependent, hE])]

namespace OrthonormalFrame

variable {q : C(P, X)} {E : ProjectionBundle X V} (B : OrthonormalFrame G q E)

/-- The linear isomorphisms `T_p : ℝ[G] → E_{q(p)}` with `T_p e_h = β(h⁻¹ p)`. -/
def fiberFrame : FiberFrame (regularRep G) q E where
  op := orbitOp G B.vec
  coeff := orbitCoeff G B.vec
  coeff_op p := orbitCoeff_orbitOp (B.orthonormal p)
  mem_fiber_iff p v := (B.mem_fiber_iff p v).trans (mem_span_iff_orbitOp p v)
  op_smul := orbitOp_smul B.vec

end OrthonormalFrame

end TopComb.ProjectionBundle
