module

public import TopComb.ConfigurationBundle.Basic
public import Mathlib.Topology.LocalAtTarget

/-!
# The total space of the bundle over the unordered configurations

The symmetric group `𝔖_n` acts on `F(ℝ^d, n) × ℝ^n` by permutation of the points and of the
coordinates. The quotient `F(ℝ^d, n) ×_{𝔖_n} ℝ^n` (`Configuration.AssociatedSpace d n`) is
homeomorphic to the total space `{(x, w) : w ∈ ξ_x}` of the bundle `ξ = configurationBundle d n`, by
`[p, v] ↦ ({p₁, …, p_n}, ∑ vᵢ g(pᵢ))` (`homeomorphTotalSpace`). This map preserves the projections
to `F(ℝ^d, n)/𝔖_n` and is linear on the fibres. So `configurationBundle d n` is the bundle
`ξ_{ℝ^d,n}` of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section 5.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.RegularMaps
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

namespace TopComb

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The total space `{(x, v) : v ∈ E_x}` of a bundle, with the topology of a subspace of `X × V`. -/
def TotalSpace (E : ProjectionBundle X V) : Type := {z : X × V // z.2 ∈ E.fiber z.1}

instance (E : ProjectionBundle X V) : TopologicalSpace E.TotalSpace :=
  inferInstanceAs (TopologicalSpace {z : X × V // z.2 ∈ E.fiber z.1})

end ProjectionBundle

namespace Configuration

variable {d n : ℕ}

variable (d n) in
/-- Two elements of `F(ℝ^d, n) × ℝ^n` are equivalent if they differ by a permutation of the points
and of the coordinates. -/
def associatedSetoid : Setoid (Conf d n × EuclideanSpace ℝ (Fin n)) where
  r a b := ∃ σ : Equiv.Perm (Fin n), ∀ i, a.1.1 i = b.1.1 (σ i) ∧ a.2 i = b.2 (σ i)
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ ↦ ⟨rfl, rfl⟩⟩
      symm := fun ⟨σ, h⟩ ↦ ⟨σ.symm, fun i ↦
        ⟨by rw [(h (σ.symm i)).1, σ.apply_symm_apply],
          by rw [(h (σ.symm i)).2, σ.apply_symm_apply]⟩⟩
      trans := fun ⟨σ, h⟩ ⟨τ, h'⟩ ↦ ⟨σ.trans τ, fun i ↦
        ⟨(h i).1.trans (h' (σ i)).1, (h i).2.trans (h' (σ i)).2⟩⟩ }

variable (d n) in
/-- **The space `F(ℝ^d, n) ×_{𝔖_n} ℝ^n`**: the quotient of `F(ℝ^d, n) × ℝ^n` by the symmetric
group. -/
def AssociatedSpace : Type := Quotient (associatedSetoid d n)

instance : TopologicalSpace (AssociatedSpace d n) :=
  inferInstanceAs (TopologicalSpace (Quotient (associatedSetoid d n)))

/-- The class `[p, v]` in `F(ℝ^d, n) ×_{𝔖_n} ℝ^n`. -/
def associatedMk (z : Conf d n × EuclideanSpace ℝ (Fin n)) : AssociatedSpace d n :=
  Quotient.mk (associatedSetoid d n) z

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {g : Vec d → W} (hg : IsRegular n g)

/-- The map `(p, v) ↦ ({p₁, …, p_n}, ∑ vᵢ g(pᵢ))` to the total space. -/
def toTotalSpace (z : Conf d n × EuclideanSpace ℝ (Fin n)) : (regularBundle hg).TotalSpace :=
  ⟨(proj d n z.1, regularOp hg z.1 z.2), by rw [fiber_regularBundle]; exact ⟨z.2, rfl⟩⟩

theorem continuous_toTotalSpace : Continuous (toTotalSpace hg) :=
  (((proj d n).continuous.comp continuous_fst).prodMk
    (((regularOp hg).continuous.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _

theorem surjective_toTotalSpace : Function.Surjective (toTotalSpace hg) := fun ⟨⟨x, w⟩, hw⟩ ↦ by
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
  have h := hw
  rw [fiber_regularBundle] at h
  obtain ⟨v, rfl⟩ := h
  exact ⟨(p, v), rfl⟩

/-- The pairs `(p, w)` with `w` in the fibre over `{p₁, …, p_n}`: the pullback of the total space to
`F(ℝ^d, n)` is the product with `ℝ^n`. -/
def homeomorphPullback : Conf d n × EuclideanSpace ℝ (Fin n) ≃ₜ
    (Prod.map (proj d n) id) ⁻¹' {z : UnorderedEuclidean d n × W |
      z.2 ∈ (regularBundle hg).fiber z.1} where
  toFun z := ⟨(z.1, regularOp hg z.1 z.2), (toTotalSpace hg z).2⟩
  invFun z := (z.1.1, coefficients hg z.1.1 z.1.2)
  left_inv z := Prod.ext rfl (coefficients_regularOp hg z.1 z.2)
  right_inv := fun ⟨⟨p, w⟩, hw⟩ ↦ Subtype.ext (Prod.ext rfl (by
    change w ∈ (regularBundle hg).fiber (proj d n p) at hw
    rw [fiber_regularBundle] at hw
    obtain ⟨v, rfl⟩ := hw
    exact congrArg (regularOp hg p) (coefficients_regularOp hg p v)))
  continuous_toFun := (continuous_fst.prodMk
    (((regularOp hg).continuous.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (((coefficients hg).continuous.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
      (continuous_snd.comp continuous_subtype_val))

theorem isOpenMap_toTotalSpace : IsOpenMap (toTotalSpace hg) :=
  (((isOpenQuotientMap_proj d n).isOpenMap.prodMap IsOpenMap.id).restrictPreimage
    {z : UnorderedEuclidean d n × W | z.2 ∈ (regularBundle hg).fiber z.1}).comp
      (homeomorphPullback hg).isOpenMap

theorem toTotalSpace_eq_iff (z z' : Conf d n × EuclideanSpace ℝ (Fin n)) :
    toTotalSpace hg z = toTotalSpace hg z' ↔ (associatedSetoid d n).r z z' := by
  constructor
  · intro h
    have h1 : proj d n z.1 = proj d n z'.1 := congrArg (fun a ↦ a.1.1) h
    have h2 : regularOp hg z.1 z.2 = regularOp hg z'.1 z'.2 := congrArg (fun a ↦ a.1.2) h
    obtain ⟨σ, hσ⟩ := proj_eq_iff.1 h1
    rw [← regularOp_perm hg hσ] at h2
    exact ⟨σ, fun i ↦ ⟨hσ i, congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (regularOp_injective hg z.1 h2)⟩⟩
  · rintro ⟨σ, h⟩
    refine Subtype.ext (Prod.ext (proj_eq_iff.2 ⟨σ, fun i ↦ (h i).1⟩) ?_)
    change regularOp hg z.1 z.2 = regularOp hg z'.1 z'.2
    rw [← regularOp_perm hg fun i ↦ (h i).1]
    exact congrArg _ (PiLp.ext fun i ↦ (h i).2)

/-- The total space of the bundle of an `n`-regular map `g` is the quotient of `F(ℝ^d, n) × ℝ^n` by
the symmetric group, by `[p, v] ↦ ({p₁, …, p_n}, ∑ vᵢ g(pᵢ))`. -/
def homeomorphRegularTotalSpace : AssociatedSpace d n ≃ₜ (regularBundle hg).TotalSpace :=
  (Equiv.ofBijective
    (Quotient.lift (toTotalSpace hg) fun z z' h ↦ (toTotalSpace_eq_iff hg z z').2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun z z' h ↦
        Quotient.sound ((toTotalSpace_eq_iff hg z z').1 h),
      fun y ↦ ((surjective_toTotalSpace hg) y).elim fun z hz ↦
        ⟨associatedMk z, hz⟩⟩).toHomeomorphOfContinuousOpen
    ((continuous_toTotalSpace hg).quotient_lift _) fun U hU ↦ by
      have h : Quotient.lift (toTotalSpace hg)
          (fun z z' h ↦ (toTotalSpace_eq_iff hg z z').2 h) '' U =
            toTotalSpace hg '' (associatedMk ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨z, rfl⟩ := Quotient.exists_rep a
          exact ⟨z, ha, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, hz, rfl⟩
      exact h ▸ isOpenMap_toTotalSpace hg _ (hU.preimage continuous_quotient_mk')

end Configuration

open Configuration

/-- **The total space of `ξ_{ℝ^d,n}`** is homeomorphic to `F(ℝ^d, n) ×_{𝔖_n} ℝ^n`. -/
def homeomorphTotalSpace (d n : ℕ) : AssociatedSpace d n ≃ₜ (configurationBundle d n).TotalSpace :=
  homeomorphRegularTotalSpace (isRegular_monomialMap d n)

/-- The homeomorphism is given by `[p, v] ↦ ({p₁, …, p_n}, ∑ vᵢ g(pᵢ))`, where `g` is the map given
by monomials. So it preserves the projections and is linear in `v`. -/
theorem homeomorphTotalSpace_mk (d n : ℕ) (p : Conf d n) (v : EuclideanSpace ℝ (Fin n)) :
    (homeomorphTotalSpace d n (associatedMk (p, v))).1 =
      (proj d n p, ∑ i, v i • monomialMap d n (p.1 i)) :=
  Prod.ext rfl (regularOp_apply (isRegular_monomialMap d n) p v)

end TopComb
