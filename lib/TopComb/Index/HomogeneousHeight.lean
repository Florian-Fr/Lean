module

public import TopComb.Index.HomologyTests

/-!
# The height of homogeneous spaces with a free involution

Let `H` be a closed subgroup of a topological group `G`, and let `u ∈ G ∖ H` normalize `H`, with
`u² ∈ H`. Then `gH ↦ guH` is a free involution of `G ⧸ H` (`Z2.HomogeneousInvolution`).

* `Z2.HomogeneousInvolution.heightGE_one`: the height of `G ⧸ H` is at least `1` if `G` is
  path-connected.
* `Z2.HomogeneousInvolution.heightGE_succ`: let `F : G → Y` be a map to a free `ℤ/2`-space with
  `F (g u) = -F g`, and let `γ` be a path in `G` with `γ 0 = 1` such that
  `F (g h γ(t)) = F (g γ(t))` for `h ∈ H` and `F (g u γ(1)) = F (g γ(1))`. Then the height of
  `Y` is larger than the height of `G ⧸ H`.
* `Z2.HomogeneousInvolution.heightGE_succ_space`: the case `Y = G ⧸ H'`.

If `Y` has an action of `G` and `F g = g y₀`, then `γ` gives the path `y(t) = γ(t) y₀` of points
that are fixed by `H`, whose end is fixed by `u`; the equivariant map `gH ↦ g y₀` is homotopic to
the invariant map `gH ↦ g y(1)`.
-/

@[expose] public section

noncomputable section

open Topology
open scoped unitInterval

namespace TopComb.Z2

variable (G : Type) [Group G] [TopologicalSpace G]

/-- A closed subgroup `H` of `G` and an element `u ∉ H` with `u² ∈ H` that normalizes `H`. These are
the data of a free involution `gH ↦ guH` of `G ⧸ H` by a right multiplication. -/
structure HomogeneousInvolution where
  /-- The subgroup. -/
  H : Subgroup G
  /-- The element whose right multiplication is the involution. -/
  u : G
  isClosed : IsClosed (H : Set G)
  sq_mem : u * u ∈ H
  conj_mem : ∀ h ∈ H, u⁻¹ * h * u ∈ H
  notMem : u ∉ H

namespace HomogeneousInvolution

variable {G} (d : HomogeneousInvolution G)

/-- The space `G ⧸ H` with the involution `gH ↦ guH`. -/
def Space : Type := G ⧸ d.H

instance : TopologicalSpace d.Space := inferInstanceAs (TopologicalSpace (G ⧸ d.H))

/-- The class of an element of `G`. -/
def toSpace (g : G) : d.Space := (g : G ⧸ d.H)

theorem toSpace_eq_iff {g h : G} : d.toSpace g = d.toSpace h ↔ g⁻¹ * h ∈ d.H := QuotientGroup.eq

theorem toSpace_surjective : Function.Surjective d.toSpace := QuotientGroup.mk_surjective

/-- The right multiplication by `u`. -/
def rightMul : d.Space → d.Space :=
  Quotient.lift (s := QuotientGroup.leftRel d.H) (fun g => d.toSpace (g * d.u)) fun g h hgh => by
    rw [toSpace_eq_iff]
    have := d.conj_mem _ (QuotientGroup.leftRel_apply.1 hgh)
    convert this using 1
    group

theorem rightMul_toSpace (g : G) : d.rightMul (d.toSpace g) = d.toSpace (g * d.u) := rfl

theorem rightMul_involutive : Function.Involutive d.rightMul := fun x => by
  obtain ⟨g, rfl⟩ := d.toSpace_surjective x
  rw [rightMul_toSpace, rightMul_toSpace, toSpace_eq_iff]
  convert d.H.inv_mem d.sq_mem using 1
  group

instance : MulAction ℤˣ d.Space := ofInvolution d.rightMul d.rightMul_involutive

theorem neg_one_smul_toSpace (g : G) : (-1 : ℤˣ) • d.toSpace g = d.toSpace (g * d.u) :=
  ofInvolution_neg_one_smul d.rightMul_involutive _

instance : IsCancelSMul ℤˣ d.Space :=
  isCancelSMul_ofInvolution d.rightMul_involutive fun x hx => by
    obtain ⟨g, rfl⟩ := d.toSpace_surjective x
    rw [rightMul_toSpace, eq_comm, toSpace_eq_iff, inv_mul_cancel_left] at hx
    exact d.notMem hx

variable [IsTopologicalGroup G]

theorem isOpenQuotientMap_toSpace : IsOpenQuotientMap d.toSpace :=
  QuotientGroup.isOpenQuotientMap_mk

instance : T2Space d.Space := by
  have := d.isClosed
  exact inferInstanceAs (T2Space (G ⧸ d.H))

instance : ContinuousConstSMul ℤˣ d.Space :=
  continuousConstSMul_ofInvolution d.rightMul_involutive <|
    d.isOpenQuotientMap_toSpace.isQuotientMap.continuous_iff.2
      (d.isOpenQuotientMap_toSpace.continuous.comp (continuous_mul_const d.u))

/-- If `G` is path-connected, the height of `G ⧸ H` is at least `1`. -/
theorem heightGE_one [PathConnectedSpace G] : HeightGE d.Space 1 := by
  have : PathConnectedSpace d.Space :=
    d.toSpace_surjective.pathConnectedSpace d.isOpenQuotientMap_toSpace.continuous
  exact (ConnGE.coindexGE (d := 1) (connGE_zero_iff.2 this)).heightGE

/-- **Heights of homogeneous spaces.** Let `F : G → Y` be a map to a free `ℤ/2`-space such that
`F (g u) = -F g`. Let `γ` be a path in `G` with `γ 0 = 1` such that `F (g h γ(t)) = F (g γ(t))` for
`h ∈ H` and `F (g u γ(1)) = F (g γ(1))`. Then `ht (G ⧸ H) ≥ n` implies `ht Y ≥ n + 1`. -/
theorem heightGE_succ {Y : Type} [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y]
    [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] {n : ℕ} (hd : HeightGE d.Space n) (F : C(G, Y))
    (hF : ∀ g, F (g * d.u) = (-1 : ℤˣ) • F g) (γ : C(I, G)) (h₀ : γ 0 = 1)
    (hH : ∀ g, ∀ h ∈ d.H, ∀ t, F (g * h * γ t) = F (g * γ t))
    (hu : ∀ g, F (g * d.u * γ 1) = F (g * γ 1)) : HeightGE Y (n + 1) := by
  let K : I × d.Space → Y := fun p => Quotient.lift (s := QuotientGroup.leftRel d.H)
    (fun g => F (g * γ p.1)) (fun g h hgh => by
      have := hH g _ (QuotientGroup.leftRel_apply.1 hgh) p.1
      rw [mul_inv_cancel_left] at this
      exact this.symm) p.2
  have hK (t : I) (g : G) : K (t, d.toSpace g) = F (g * γ t) := rfl
  have hc : Continuous K :=
    (IsOpenQuotientMap.id.prodMap d.isOpenQuotientMap_toSpace).isQuotientMap.continuous_iff.2 <|
      show Continuous fun p : I × G => F (p.2 * γ p.1) by fun_prop
  have hneg (x : d.Space) : K (0, (-1 : ℤˣ) • x) = (-1 : ℤˣ) • K (0, x) := by
    obtain ⟨g, rfl⟩ := d.toSpace_surjective x
    rw [neg_one_smul_toSpace, hK, hK, h₀, mul_one, mul_one, hF]
  let f : EquivariantMap ℤˣ d.Space Y :=
    { toContinuousMap := ⟨fun x => K (0, x), by fun_prop⟩
      map_smul' := fun g x => by
        rcases Int.units_eq_one_or g with rfl | rfl
        · rw [one_smul, one_smul]
        · exact hneg x }
  refine hd.succ_of_homotopic_invariant f ⟨fun x => K (1, x), by fun_prop⟩ (fun x => ?_)
    ⟨⟨⟨K, hc⟩, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨g, rfl⟩ := d.toSpace_surjective x
  change K (1, (-1 : ℤˣ) • d.toSpace g) = K (1, d.toSpace g)
  rw [neg_one_smul_toSpace, hK, hK, hu]

/-- The case of two subgroups `H`, `H'` and the same element `u`: if a path `γ` from `1` conjugates
`H` into `H'` and its end conjugates `u` into `H'`, the height of `G ⧸ H'` is larger than the height
of `G ⧸ H`. -/
theorem heightGE_succ_space {d' : HomogeneousInvolution G} (hdu : d'.u = d.u) {n : ℕ}
    (hd : HeightGE d.Space n) (γ : C(I, G)) (h₀ : γ 0 = 1)
    (hH : ∀ h ∈ d.H, ∀ t, (γ t)⁻¹ * h * γ t ∈ d'.H) (hu : (γ 1)⁻¹ * d.u * γ 1 ∈ d'.H) :
    HeightGE d'.Space (n + 1) := by
  refine d.heightGE_succ hd ⟨d'.toSpace, d'.isOpenQuotientMap_toSpace.continuous⟩
    (fun g => by rw [← hdu]; exact (d'.neg_one_smul_toSpace g).symm) γ h₀
    (fun g h hh t => ?_) fun g => ?_
  · refine (d'.toSpace_eq_iff.2 ?_).symm
    convert hH h hh t using 1
    group
  · refine (d'.toSpace_eq_iff.2 ?_).symm
    convert hu using 1
    group

end HomogeneousInvolution

end TopComb.Z2
