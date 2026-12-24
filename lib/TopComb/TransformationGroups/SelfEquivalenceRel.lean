module

public import TopComb.TransformationGroups.ReductionHomotopyEquivalence
public import TopComb.TransformationGroups.SpaceOverParts

/-!
# Equivariant deformation into a subgroup, relative to the ends of a path

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
Theorem V.7.1 (p. 262): a homotopy of `S`-equivalences through `T`-equivalences is deformed, keeping
its ends `S`-equivalences, to a homotopy through `S`-equivalences. This is Theorem V.3.3(b) for the
pair `(B × I, B × ∂I)`.

Let `S` be a subgroup of a topological group `T` with a deformation retraction `Φ` of `T` onto `S`
fixing `S`. The inclusion of the paths `C(I, S)` into the paths of `T` with ends in `S` is then a
homotopy equivalence, equivariant for the two-sided action `(s, s') γ = s' γ s⁻¹` of `S × S`, and
Dold's construction (`TopComb.Dold.family`) deforms an equivariant family of such paths over a
principal `S × S`-space equivariantly into `C(I, S)`, through paths with ends in `S`.

* `TopComb.exists_equivariantHomotopy_mem_subgroup_rel`: a map `τ : Δ × I → T` with
  `τ((s, s') δ, t) = s' τ(δ, t) s⁻¹` and `τ(δ, 0), τ(δ, 1) ∈ S` is homotopic, through maps with the
  same equivariance and values in `S` at `t = 0, 1`, to a map with values in `S`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval

namespace TopComb

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {X X' B : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace B]
  [MulAction S X] [MulAction S X'] {pX : X → B} {pX' : X' → B}
  (hX : HasEquivariantCharts S pX) (hX' : HasEquivariantCharts S pX')

/-- **Equivariant deformation into `S`, relative to the ends** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.3.3(b) (p. 237) for `(B × I, B × ∂I)`, as used in the proof of
Theorem V.7.1, p. 262). Let `Φ` be a deformation retraction of `T` onto the subgroup `S`, fixing
`S`, and let the base be paracompact Hausdorff. A map `τ : Δ × I → T` with
`τ((s, s') δ, t) = s' τ(δ, t) s⁻¹` and with values in `S` at `t = 0` and `t = 1` is homotopic,
through maps with the same properties, to a map with values in `S`. -/
theorem exists_equivariantHomotopy_mem_subgroup_rel [T2Space B] [ParacompactSpace B]
    (Φ : C(I × T, T)) (hΦ0 : ∀ φ, Φ (0, φ) = φ) (hΦ1 : ∀ φ, Φ (1, φ) ∈ S)
    (hΦS : ∀ u, ∀ φ ∈ S, Φ (u, φ) = φ) (τ : C(FiberProd hX hX' × I, T))
    (hτ : ∀ (st : S × S) δ t, τ (st • δ, t) = (st.2 : T) * τ (δ, t) * (st.1 : T)⁻¹)
    (hτ0 : ∀ δ, τ (δ, 0) ∈ S) (hτ1 : ∀ δ, τ (δ, 1) ∈ S) :
    ∃ τ' : C(FiberProd hX hX' × (I × I), T),
      (∀ (st : S × S) δ p, τ' (st • δ, p) = (st.2 : T) * τ' (δ, p) * (st.1 : T)⁻¹) ∧
      (∀ δ t, τ' (δ, (t, 0)) = τ (δ, t)) ∧ (∀ δ t, τ' (δ, (t, 1)) ∈ S) ∧
      (∀ δ r, τ' (δ, (0, r)) ∈ S) ∧ ∀ δ r, τ' (δ, (1, r)) ∈ S := by
  let := twoSidedAction S
  let := twoSidedActionSubgroup S
  have := continuousSMul_twoSidedAction S
  have := continuousSMul_twoSidedActionSubgroup S
  -- the paths of `T` with ends in `S`
  let Z : SubMulAction (S × S) C(I, T) :=
    { carrier := {γ | γ 0 ∈ S ∧ γ 1 ∈ S}
      smul_mem' := fun st γ hγ =>
        ⟨show (st.2 : T) * γ 0 * (st.1 : T)⁻¹ ∈ S from
          S.mul_mem (S.mul_mem st.2.2 hγ.1) (S.inv_mem st.1.2),
        show (st.2 : T) * γ 1 * (st.1 : T)⁻¹ ∈ S from
          S.mul_mem (S.mul_mem st.2.2 hγ.2) (S.inv_mem st.1.2)⟩ }
  let incl : C(S, T) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι : C(C(I, S), Z) := ⟨fun γ => ⟨incl.comp γ, (γ 0).2, (γ 1).2⟩,
    (ContinuousMap.continuous_postcomp incl).subtype_mk _⟩
  let ρ₁ : C(T, S) := ⟨fun φ => ⟨Φ (1, φ), hΦ1 φ⟩,
    (Φ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let r : C(Z, C(I, S)) := ⟨fun γ => ρ₁.comp γ.1,
    (ContinuousMap.continuous_postcomp ρ₁).comp continuous_subtype_val⟩
  have hri : r.comp ι = ContinuousMap.id _ :=
    ContinuousMap.ext fun γ => ContinuousMap.ext fun u => Subtype.ext (hΦS 1 _ (γ u).2)
  -- the deformation of the paths with ends in `S` into `C(I, S)`
  let D : C((I × Z) × I, T) := ⟨fun p => Φ (p.1.1, p.1.2.1 p.2),
    Φ.continuous.comp (continuous_fst.fst.prodMk (ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)))⟩
  have hD : ∀ p : I × Z, ContinuousMap.curry D p ∈ Z := fun p =>
    ⟨show Φ (p.1, p.2.1 0) ∈ S by rw [hΦS _ _ p.2.2.1]; exact p.2.2.1,
      show Φ (p.1, p.2.1 1) ∈ S by rw [hΦS _ _ p.2.2.2]; exact p.2.2.2⟩
  let Hd : ContinuousMap.Homotopy (ContinuousMap.id Z) (ι.comp r) :=
    { toContinuousMap := ⟨fun p => ⟨ContinuousMap.curry D p, hD p⟩,
        (ContinuousMap.curry D).continuous.subtype_mk _⟩
      map_zero_left := fun γ => Subtype.ext (ContinuousMap.ext fun u => hΦ0 (γ.1 u))
      map_one_left := fun γ => rfl }
  let eqv : ContinuousMap.HomotopyEquiv C(I, S) Z :=
    ⟨ι, r, by rw [hri], ⟨Hd.symm⟩⟩
  have hef : ∀ (st : S × S) (γ : C(I, S)), eqv (st • γ) = st • eqv γ := fun st γ =>
    Subtype.ext (ContinuousMap.ext fun u => by
      show ((st.2 * γ u * st.1⁻¹ : S) : T) = (st.2 : T) * (γ u : T) * (st.1 : T)⁻¹
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv])
  have hΔ := FiberProd.hasEquivariantCharts hX hX'
  obtain ⟨π, hi, hs⟩ := Dold.exists_partition_of_paracompact hΔ
  obtain ⟨L, -, K, -, -, hK, -, -, k0, k1⟩ := Dold.family π hi hs eqv hef
  -- the path `t ↦ τ(δ, t)`
  let γδ : C(FiberProd hX hX', Z) := ⟨fun δ => ⟨ContinuousMap.curry τ δ, hτ0 δ, hτ1 δ⟩,
    (ContinuousMap.curry τ).continuous.subtype_mk _⟩
  have hγ : ∀ (st : S × S) δ, γδ (st • δ) = st • γδ δ := fun st δ =>
    Subtype.ext (ContinuousMap.ext fun t => hτ st δ t)
  refine ⟨⟨fun p => (K (p.2.2, p.1, γδ p.1)).1 p.2.1, ContinuousEval.continuous_eval.comp
    ((continuous_subtype_val.comp (K.continuous.comp (continuous_snd.snd.prodMk
      (continuous_fst.prodMk (γδ.continuous.comp continuous_fst))))).prodMk
      continuous_snd.fst)⟩, fun st δ p => ?_, fun δ t => ?_, fun δ t => ?_, fun δ r => ?_,
    fun δ r => ?_⟩
  · show (K (p.2, st • δ, γδ (st • δ))).1 p.1 =
      (st.2 : T) * (K (p.2, δ, γδ δ)).1 p.1 * (st.1 : T)⁻¹
    rw [hγ, hK]
    rfl
  · show (K (0, δ, γδ δ)).1 t = τ (δ, t)
    rw [k0]
    rfl
  · show (K (1, δ, γδ δ)).1 t ∈ S
    rw [k1]
    exact (L (δ, γδ δ) t).2
  · exact (K (r, δ, γδ δ)).2.1
  · exact (K (r, δ, γδ δ)).2.2

end TopComb
