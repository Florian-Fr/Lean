module

public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.StructureReduction

/-!
# Homotopies of reductions of the structure group

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter V, Section 3 (pp. 235–237): the converse half of the remark after Theorem V.3.1, and
Theorem V.3.3(a), read with a contractible coset space `T ⧸ S` and a paracompact Hausdorff base
(no CW hypotheses), through Dold's theorem on numerable bundles in place of obstruction theory.

Conventions as in `TopComb.TransformationGroups.StructureReduction`: `S\T` is read as `T ⧸ S`, the
associated bundle `(S\T) ×_T Y` is `TauCeti.BalancedProduct T (T ⧸ S) Y`, and "`T → S\T` is a
bundle" is the existence of local cross sections of `T → T ⧸ S`.

* `TopComb.exists_equivariantHomotopy_of_sectionHomotopy`: the converse half of the remark after
  Theorem V.3.1. For a paracompact Hausdorff base, every homotopy of cross sections starting at
  the cross section `σ_f` of a reduction `f` comes from an `S`-equivariant homotopy of `f` over
  `B`. The principal `S`-bundle over `B × I` defined by the homotopy is numerable, and the
  equivariant covering homotopy of `TopComb.MilnorJoin.lift_homotopy` moves the bundle over
  `B × 0` up along `I`.
* `TopComb.exists_reduction_of_contractible`, `TopComb.exists_homotopy_areEquivalentReductions`:
  Theorem V.3.3(a). If `T ⧸ S` is contractible, every principal `T`-bundle over a paracompact
  Hausdorff base has an `S`-reduction, and any two `S`-reductions are `S`-equivariantly homotopic
  to equivalent ones.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval

namespace TopComb

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {X X' Y B : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace B] [MulAction S X] [MulAction S X'] [MulAction T Y]
  {pX : X → B} {pX' : X' → B} {pY : Y → B} {f : X → Y} {f' : X' → Y}

/-- The homotopy `(u, (b, s)) ↦ (b, max s u)` of `B × I`, starting at the identity and moving
`B × 0` up along `I`. -/
def raiseHomotopy (B : Type*) [TopologicalSpace B] : C(I × (B × I), B × I) :=
  ⟨fun z => (z.2.1, max z.2.2 z.1),
    continuous_snd.fst.prodMk (continuous_snd.snd.max continuous_fst)⟩

theorem raiseHomotopy_apply (u : I) (b : B) (s : I) : raiseHomotopy B (u, (b, s)) = (b, max s u) :=
  rfl

/-- **Homotopies of cross sections come from equivariant homotopies** (Bredon, *Introduction to
Compact Transformation Groups*, the remark after Theorem V.3.1 (p. 235), second part). Let
`T → T ⧸ S` have local cross sections, let `p_Y : Y → B` be a principal `T`-bundle over a
paracompact Hausdorff space and `f : X → Y` an `S`-reduction. Every homotopy `H` of cross sections
of `(T ⧸ S) ×_T Y → B` with `H_0 = σ_f` is induced by an `S`-equivariant homotopy
`F : X × I → Y` over `B` of `f`: `H (p_X x, t) = [eS, F (x, t)]`. -/
theorem exists_equivariantHomotopy_of_sectionHomotopy [T2Space B] [ParacompactSpace B]
    (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (hf : IsReduction S pX pY f) (H : C(B × I, BalancedProduct T (T ⧸ S) Y))
    (hH0 : ∀ b, H (b, 0) = hf.reductionSection b)
    (hHp : ∀ b t, balancedProj T (T ⧸ S) pY (H (b, t)) = b) :
    ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧
      (∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) ∧ (∀ x t, pY (F (x, t)) = pX x) ∧
      ∀ x t, H (pX x, t) = BalancedProduct.mk T ((1 : T) : T ⧸ S) (F (x, t)) := by
  let := InducedBundle.mulAction (G := T) (f := (Prod.fst : B × I → B)) hY.proj_smul
  let Z := InducedBundle pY (Prod.fst : B × I → B)
  have hI : HasEquivariantCharts T (InducedBundle.proj : Z → B × I) :=
    hY.inducedBundle continuous_fst
  have hm : ∀ z : Z, pY (InducedBundle.toTotal z) =
      balancedProj T (T ⧸ S) pY (H (InducedBundle.proj z)) := fun z =>
    (InducedBundle.proj_eq z).symm.trans (hHp _ _).symm
  -- the coordinate `g z ∈ T ⧸ S` of `H` at `z = ((b, t), y)`: `H (b, t) = [g z, y]`
  let g : C(Z, T ⧸ S) := ⟨fun z => (hY.pullbackHomeomorph.symm
      ⟨(InducedBundle.toTotal z, H (InducedBundle.proj z)), hm z⟩).1,
    continuous_fst.comp (hY.pullbackHomeomorph.symm.continuous.comp
      ((InducedBundle.continuous_toTotal.prodMk
        (H.continuous.comp InducedBundle.continuous_proj)).subtype_mk _))⟩
  have hg : ∀ z : Z, BalancedProduct.mk T (g z) (InducedBundle.toTotal z) =
      H (InducedBundle.proj z) := fun z => hY.mk_pullbackHomeomorph_symm _
  have hgs : ∀ (t : T) (z : Z), g (t • z) = t • g z := fun t z => by
    apply hY.eq_of_mk_eq (x := t • InducedBundle.toTotal z)
    rw [show t • InducedBundle.toTotal z = InducedBundle.toTotal (t • z) from rfl, hg,
      BalancedProduct.mk_smul_left]
    show H (InducedBundle.proj z) = BalancedProduct.mk T (g z) (t⁻¹ • t • InducedBundle.toTotal z)
    rw [inv_smul_smul, hg]
  let sec := hI.sectionMap (T ⧸ S) ⟨g, hgs⟩
  have hsec' : ∀ c, balancedProj T (T ⧸ S) InducedBundle.proj (sec c) = c :=
    hI.balancedProj_sectionMap (T ⧸ S) ⟨g, hgs⟩
  let P := sectionSubMulAction S hI sec
  have hP : HasEquivariantCharts S fun z : P => InducedBundle.proj (z : Z) :=
    hasEquivariantCharts_sectionSubMulAction hI hsec sec hsec'
  have hmem : ∀ z : Z, H (InducedBundle.proj z) =
      BalancedProduct.mk T ((1 : T) : T ⧸ S) (InducedBundle.toTotal z) → z ∈ P := fun z hz => by
    rw [mem_sectionSubMulAction]
    show hI.sectionMap (T ⧸ S) ⟨g, hgs⟩ (InducedBundle.proj z) = _
    rw [hI.sectionMap_apply]
    have : g z = ((1 : T) : T ⧸ S) := hY.eq_of_mk_eq ((hg z).trans hz)
    rw [show (⟨g, hgs⟩ : {f : C(Z, T ⧸ S) // _}).1 z = g z from rfl, this]
  have hmem' : ∀ z : P, H (InducedBundle.proj (z : Z)) =
      BalancedProduct.mk T ((1 : T) : T ⧸ S) (InducedBundle.toTotal (z : Z)) := fun z => by
    have h1 := z.2
    rw [mem_sectionSubMulAction] at h1
    have h2 : hI.sectionMap (T ⧸ S) ⟨g, hgs⟩ (InducedBundle.proj (z : Z)) =
        BalancedProduct.mk T (g z) (z : Z) := hI.sectionMap_apply (T ⧸ S) _ _
    have h3 : g z = ((1 : T) : T ⧸ S) := hI.eq_of_mk_eq (h2.symm.trans h1)
    rw [← hg, h3]
  -- the equivariant covering homotopy of the raising homotopy of `B × I`
  obtain ⟨G, hG0, hGs, hGp⟩ := Dold.exists_equivariantLift_of_paracompact hP (raiseHomotopy B)
    (fun c => Prod.ext rfl (max_eq_left bot_le))
  -- the inclusion of `X` over `B × 0`
  have hι : ∀ x, (⟨((pX x, 0), f x), (hf.proj_apply x).symm⟩ : Z) ∈ P :=
    fun x => hmem _ (by
      show H (pX x, 0) = _
      rw [hH0, hf.reductionSection_apply]
      rfl)
  let ι : C(X, P) := ⟨fun x => ⟨⟨((pX x, 0), f x), (hf.proj_apply x).symm⟩, hι x⟩,
    ((((hf.hasEquivariantCharts.continuous_proj.prodMk continuous_const).prodMk
      hf.continuous).subtype_mk _).subtype_mk _)⟩
  have hιs : ∀ (s : S) x, ι (s • x) = s • ι x := fun s x => Subtype.ext (Subtype.ext
    (Prod.ext (Prod.ext (hf.hasEquivariantCharts.proj_smul s x) rfl) (hf.map_smul s x)))
  refine ⟨⟨fun w => InducedBundle.toTotal (G (w.2, ι w.1) : Z),
    InducedBundle.continuous_toTotal.comp (continuous_subtype_val.comp
      (G.continuous.comp (continuous_snd.prodMk (ι.continuous.comp continuous_fst))))⟩,
    fun x => ?_, fun s x t => ?_, fun x t => ?_, fun x t => ?_⟩
  · show InducedBundle.toTotal (G (0, ι x) : Z) = f x
    rw [hG0]
    rfl
  · show InducedBundle.toTotal (G (t, ι (s • x)) : Z) = (s : T) • InducedBundle.toTotal
      (G (t, ι x) : Z)
    rw [hιs, hGs]
    rfl
  · show pY (InducedBundle.toTotal (G (t, ι x) : Z)) = pX x
    rw [← InducedBundle.proj_eq (G (t, ι x) : Z), hGp]
    rfl
  · have h1 := hmem' (G (t, ι x))
    rw [hGp] at h1
    have h2 : raiseHomotopy B (t, InducedBundle.proj ((ι x : P) : Z)) = (pX x, t) :=
      Prod.ext rfl (max_eq_right bot_le)
    rw [h2] at h1
    exact h1

/-! ### Theorem V.3.3(a) -/

variable [T2Space B] [ParacompactSpace B] [ContractibleSpace (T ⧸ S)]

/-- **Existence of reductions** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.3.3(a) (p. 237), first half). Let `T → T ⧸ S` have local cross sections and `T ⧸ S` be
contractible. Every principal `T`-bundle `Y → B` over a paracompact Hausdorff space has an
`S`-reduction: the associated bundle `(T ⧸ S) ×_T Y → B` has a cross section `σ`, and the
inclusion `σ^* Y → Y` is an `S`-reduction (Theorem V.3.1). -/
theorem exists_reduction_of_contractible (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u) :
    ∃ s : C(B, BalancedProduct T (T ⧸ S) Y), (∀ b, balancedProj T (T ⧸ S) pY (s b) = b) ∧
      IsReduction S (fun y : sectionSubMulAction S hY s => pY y) pY
        (fun y : sectionSubMulAction S hY s => (y : Y)) := by
  obtain ⟨s, hs⟩ := Dold.exists_section_of_contractible (F := T ⧸ S) hY
  exact ⟨s, hs, isReduction_sectionSubMulAction hY hsec s hs⟩

/-- **Uniqueness of reductions up to homotopy** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.3.3(a) (p. 237), second half). Let `T → T ⧸ S` have local cross sections and
`T ⧸ S` be contractible, and let `Y → B` be a principal `T`-bundle over a paracompact Hausdorff
space. For any two `S`-reductions `f : X → Y` and `f' : X' → Y` there is an `S`-equivariant
homotopy `F : X × I → Y` over `B` from `f` to a reduction `F_1` equivalent to `f'`. -/
theorem exists_homotopy_areEquivalentReductions (hY : HasEquivariantCharts T pY)
    (hsec : ∀ q : T ⧸ S, ∃ U : Set (T ⧸ S), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → T, Continuous τ ∧ ∀ u, (τ u : T ⧸ S) = u)
    (hf : IsReduction S pX pY f) (hf' : IsReduction S pX' pY f') :
    ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧
      (∀ (s : S) x t, F (s • x, t) = (s : T) • F (x, t)) ∧ (∀ x t, pY (F (x, t)) = pX x) ∧
      AreEquivalentReductions S (fun x => F (x, 1)) f' := by
  obtain ⟨H, hH0, hH1, hHp⟩ := Dold.exists_sectionHomotopy_of_contractible hY
    hf.reductionSection hf'.reductionSection (hf.balancedProj_reductionSection hY)
    (hf'.balancedProj_reductionSection hY)
  obtain ⟨F, hF0, hFs, hFp, hFH⟩ :=
    exists_equivariantHomotopy_of_sectionHomotopy hY hsec hf H hH0 (fun b t => hHp b t)
  refine ⟨F, hF0, hFs, hFp, ?_⟩
  have hF1 : IsReduction S pX pY fun x => F (x, 1) :=
    ⟨hf.hasEquivariantCharts, F.continuous.comp (continuous_id.prodMk continuous_const),
      fun x => hFp x 1, fun s x => hFs s x 1⟩
  refine (reductionSection_eq_iff hY hsec hF1 hf').mp (ContinuousMap.ext fun b => ?_)
  obtain ⟨x, rfl⟩ := hf.hasEquivariantCharts.surjective b
  rw [hF1.reductionSection_apply, ← hFH, hH1]

end TopComb
