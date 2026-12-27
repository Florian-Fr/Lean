module

public import TopComb.BorelGeneralGroups.TrivialActions
public import TopComb.Cohomology.DoubleCover.TransferSequence
public import TopComb.Covering.PrincipalCharts
public import TopComb.MomentAngleRing.OpenCover
public import TopComb.TransformationGroups.LashofSeparation

/-!
# The top class of the fibre for a group of order two

Let the group `C = {1, -1}` act on a space `Y` such that `Hⁱ(Y; 𝔽₂) = 0` for `i > N` and
`H^N(Y; 𝔽₂)` has dimension at most one, and suppose that `H^m(BC; 𝔽₂) → H^m(Y_C; 𝔽₂)` is zero for
some `m`. Then the restriction `H^N(Y_C; 𝔽₂) → H^N(Y; 𝔽₂)` to the fibre of `Y_C → BC` is zero
(`TopComb.JoinBorel.cohomologyMap_fiberIncl_eq_zero_of_finrank_le_one`).

The proof uses the transfer sequence of the double cover `EC × Y → Y_C`. Its characteristic class is
nilpotent, so that `H^{N + 1}(Y_C) = 0` and the transfer `H^N(EC × Y) → H^N(Y_C)` is surjective. If
`v ∈ H^N(Y_C)` has a nonzero restriction `y`, then `v` is the transfer of a nonzero class, that is,
of `y`; but the transfer of a restriction is zero.

References: A. Hatcher, *Algebraic Topology*, Section 3.G; T. tom Dieck, *Transformation Groups*,
Section III.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction TopComb.Height TopComb.Height.DoubleCover
  TopComb.MomentAngleRing

namespace TopComb

/-! ### The top class of a double cover -/

/-- **The top class of a double cover.** Let `p : E → B` be a double cover such that `Hⁱ(E; 𝔽₂) = 0`
for `i > N`, the dimension of `H^N(E; 𝔽₂)` is at most one, and a power of the characteristic class
is zero. Then `p^* : H^N(B; 𝔽₂) → H^N(E; 𝔽₂)` is zero. -/
theorem Height.DoubleCover.pull_eq_zero_of_finrank_le_one {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [MulAction ℤˣ E] {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ) {N m : ℕ}
    (hE : ∀ i, N < i → Subsingleton (H E i)) [Module.Finite F (H E N)]
    (h₁ : Module.finrank F (H E N) ≤ 1) (hw : mono (w₁ hp) m = 0) (v : H B N) :
    Postnikov.pull p R N v = 0 := by
  have := subsingleton_base hp hE hw (Nat.lt_succ_self N)
  by_contra hv
  obtain ⟨z, rfl⟩ := transfer_surjective hp (n := N) v
  have hz : z ≠ 0 := by
    rintro rfl
    exact hv ((congrArg _ (map_zero _)).trans (map_zero _))
  -- a one-dimensional space over the field with two elements has one nonzero vector
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 h₁
  have key (y : H E N) (hy : y ≠ 0) : y = u := by
    obtain ⟨c, hc⟩ := hu y
    have hc' : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hy hc.symm
    rw [Fin.eq_one_of_ne_zero c hc'] at hc
    exact hc.symm.trans (one_smul _ u)
  have h₅ : transfer hp N z = 0 :=
    (congrArg (transfer hp N) ((key z hz).trans (key _ hv).symm)).trans (transfer_pull hp N _)
  exact hv ((congrArg _ h₅).trans (map_zero _))

namespace JoinBorel

/-! ### The covering of the Borel construction -/

section Covering

variable (G Y : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]

/-- For a finite discrete group `G` the projection `EG × Y → Y_G` is a covering with group `G`. -/
theorem isQuotientCoveringMap_borelProduct :
    IsQuotientCoveringMap (⟨fun z ↦ Quotient.mk _ z, continuous_quotient_mk'⟩ :
      C(MilnorJoin G × Y, Space G Y)) G := by
  have := Lashof.t2_join G
  refine IsFreeAction.isQuotientCoveringMap_of_finite (X := MilnorJoin G × Y) fun g z h ↦ ?_
  obtain ⟨i, hi⟩ := z.1.exists_pos
  have h₁ := columnLabel_smul hi g
  rw [show g • z.1 = z.1 from congrArg Prod.fst h] at h₁
  exact mul_eq_right.1 h₁.symm

/-- For a finite discrete group `G` the projection `EG → BG` is a covering with group `G`. -/
theorem isQuotientCoveringMap_joinBase :
    IsQuotientCoveringMap (⟨fun z ↦ Quotient.mk _ z, continuous_quotient_mk'⟩ :
      C(MilnorJoin G, MilnorJoin.Base G)) G := by
  have := Lashof.t2_join G
  refine IsFreeAction.isQuotientCoveringMap_of_finite (X := MilnorJoin G) fun g z h ↦ ?_
  obtain ⟨i, hi⟩ := z.exists_pos
  have h₁ := columnLabel_smul hi g
  rw [h] at h₁
  exact mul_eq_right.1 h₁.symm

end Covering

/-! ### Groups of order two -/

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction ℤˣ Y] [ContinuousSMul ℤˣ Y]

/-- The characteristic class of the double cover `EC × Y → Y_C`, `C = {1, -1}`, is the image of the
class of the double cover `EC → BC`. -/
theorem cohomologyMap_projHom_w₁ :
    cohomologyMap (K := ZMod 2) (projHom ℤˣ Y) 1 (w₁ (isQuotientCoveringMap_joinBase ℤˣ)) =
      w₁ (isQuotientCoveringMap_borelProduct ℤˣ Y) :=
  w₁_natural (isQuotientCoveringMap_borelProduct ℤˣ Y) (isQuotientCoveringMap_joinBase ℤˣ) .fst
    (projHom ℤˣ Y).hom (fun _ ↦ rfl) fun _ ↦ rfl

variable (Y) in
/-- The projection `EG × Y → Y` as a homotopy equivalence. -/
def joinProdEquiv (G : Type) [Group G] [TopologicalSpace G] :
    ContinuousMap.HomotopyEquiv (MilnorJoin G × Y) Y :=
  have := Lashof.contractible G
  ((ContractibleSpace.hequiv_unit (MilnorJoin G)).some.prodCongr (.refl Y)).trans
    (Homeomorph.punitProd Y).toHomotopyEquiv

/-- **The top class of the fibre.** Let the group `C = {1, -1}` act on `Y`, let `Hⁱ(Y; 𝔽₂) = 0` for
`i > N`, let `H^N(Y; 𝔽₂)` have dimension at most one, and let `H^m(BC; 𝔽₂) → H^m(Y_C; 𝔽₂)` be zero
for some `m`. Then the restriction `H^N(Y_C; 𝔽₂) → H^N(Y; 𝔽₂)` to a fibre is zero. -/
theorem cohomologyMap_fiberIncl_eq_zero_of_finrank_le_one {N m : ℕ}
    (hY : ∀ i, N < i → Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of Y) i))
    [Module.Finite (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of Y) N)]
    (h₁ : Module.finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of Y) N) ≤ 1)
    (hm : ∀ a : CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base ℤˣ)) m,
      cohomologyMap (projHom ℤˣ Y) m a = 0)
    (e : MilnorJoin ℤˣ) (v : CohomologyGroup (ZMod 2) (TopCat.of (Space ℤˣ Y)) N) :
    cohomologyMap (fiberIncl ℤˣ Y e) N v = 0 := by
  let q : C(MilnorJoin ℤˣ × Y, Space ℤˣ Y) := ⟨fun z ↦ Quotient.mk _ z, continuous_quotient_mk'⟩
  let D (i : ℕ) := degPullEquiv (ZMod 2) (joinProdEquiv Y ℤˣ) i
  have hE (i : ℕ) (hi : N < i) :
      Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin ℤˣ × Y)) i) := by
    have := hY i hi
    exact (D i).symm.toEquiv.subsingleton
  have hw : mono (w₁ (isQuotientCoveringMap_borelProduct ℤˣ Y)) m = 0 := by
    have h := pull_mono (projHom ℤˣ Y).hom (w₁ (isQuotientCoveringMap_joinBase ℤˣ)) m
    exact (congrArg (fun z ↦ mono z m) cohomologyMap_projHom_w₁).symm.trans
      (h.symm.trans (hm _))
  have h₂ : fiberIncl ℤˣ Y e = TopCat.ofHom (⟨fun y ↦ (e, y), by fun_prop⟩ :
      C(Y, MilnorJoin ℤˣ × Y)) ≫ TopCat.ofHom q := rfl
  have : Module.Finite (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin ℤˣ × Y)) N) :=
    Module.Finite.equiv (D N)
  have h₃ : cohomologyMap (TopCat.ofHom q) N v = 0 :=
    Height.DoubleCover.pull_eq_zero_of_finrank_le_one (isQuotientCoveringMap_borelProduct ℤˣ Y) hE
      ((D N).finrank_eq.symm.trans_le h₁) hw v
  rw [h₂, cohomologyMap_comp, h₃, map_zero]

end JoinBorel

end TopComb
