module

public import TopComb.Cohomology.DoubleCover.Associated
public import TopComb.Cohomology.DoubleCover.TransferRing

/-!
# Characters that are transfers

Let a finite group `G` act freely on a compact Hausdorff space `P` with orbit space `Y`, let `μ` and
`ε` be homomorphisms `G → {±1}`, and let `D = P ×_G {±1}` be the double cover of `Y` that belongs to
`μ`. Suppose that `s : G × {±1} → 𝔽₂` satisfies `s(gh, e) = s(g, μ(h) e) + s(h, e)`; such a function
is the same as a homomorphism from the kernel of `μ` to `𝔽₂` with a choice of monomial matrices for
the induced representation. If `ε(g)` is the sum of `s(g, 1)`, `s(g, -1)` and `δ(g x) - δ(x)` for a
locally constant function `δ` on `P`, then the class of the double cover of `ε` is a transfer from
`D`.

* `transfer_homologyπ_of_values`: the transfer of the class of a cocycle, in terms of values;
* `AssociatedCover.exists_transfer_eq_w₁`: the class `w₁` of the double cover of `ε` is a transfer;
* `AssociatedCover.power_w₁_eq_zero_of_monomial`: if in addition the pullback of `w₁(ε)^{n+1}` to
  `D` is zero, then `w₁(ε)^{n+2} = 0`, by the projection formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Topology MulAction TauCeti
open scoped Simplicial

namespace TopComb.Height.DoubleCover

/-- The transfer of the class of a cocycle `z` of the total space is the class of a cocycle `z'` of
the base if `z'(p t) = z(t) + z(τ t)` for all simplices `t`. -/
theorem transfer_homologyπ_of_values {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction ℤˣ E] {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ) (n : ℕ)
    (z : (Cx (Sing E)).cycles n) (z' : (Cx (Sing B)).cycles n)
    (h : ∀ t, cycleValue z' ((singMap p).app _ t) =
      cycleValue z t + cycleValue z ((singMap (deck hp (-1))).app _ t)) :
    transfer hp n ((Cx (Sing E)).homologyπ n z) = (Cx (Sing B)).homologyπ n z' := by
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (transferCochain hp) n) z).trans ?_
  refine congrArg ((Cx (Sing B)).homologyπ n)
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n (transferCochain hp) z).trans ?_
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp n s
  exact (valC_transferCochain hp n _ t).trans (h t).symm

/-- A map to a discrete space is constant on the vertices of a singular simplex. -/
theorem apply_vertexAt_eq {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] (f : C(X, A)) {n : ℕ} (s : (Sing X) _⦋n⦌) (i j : Fin (n + 1)) :
    f (vertexAt s i) = f (vertexAt s j) := by
  let g : C(_, A) := f.comp ((TopCat.of X).toSSetObjEquiv _ s)
  exact g.continuous.isConst_of_preconnectedSpace _ _

/-- The number `0` or `1` of a sign. -/
def unitBit (e : ℤˣ) : F := if e = 1 then 0 else 1

@[simp] theorem unitBit_one : unitBit 1 = 0 := rfl

theorem unitBit_mul (e f : ℤˣ) : unitBit (e * f) = unitBit e + unitBit f := by
  revert e f; decide

theorem unitBit_neg_one_mul (e : ℤˣ) : unitBit (-1 * e) = unitBit e + 1 := by
  revert e; decide

namespace AssociatedCover

variable {G P Y : Type} [Group G] [Finite G] [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MulAction G P] [ContinuousConstSMul G P] [IsCancelSMul G P] [TopologicalSpace Y]
  {q : C(P, Y)} (hq : IsQuotientCoveringMap q G) (μ ε : G →* ℤˣ)

omit [Finite G] [TopologicalSpace P] [CompactSpace P] [T2Space P] [ContinuousConstSMul G P] in
/-- On a free `G`-set there are functions with every prescribed cocycle. -/
theorem exists_twisted_function {s : G → ℤˣ → F}
    (hs : ∀ g h e, s (g * h) e = s g (μ h * e) + s h e) :
    ∃ k : SignedProduct P μ → F, ∀ (g : G) z, k (g • z) = k z + s g z.2 := by
  have hr (x : P) : ∃ g : G, g • (Quotient.mk (orbitRel G P) x).out = x :=
    Quotient.exact ((Quotient.mk (orbitRel G P) x).out_eq).symm
  choose a ha using hr
  have ha' (g : G) (x : P) : a (g • x) = g * a x := by
    have h1 : Quotient.mk (orbitRel G P) (g • x) = Quotient.mk (orbitRel G P) x :=
      Quotient.sound ⟨g, rfl⟩
    have h2 := ha (g • x)
    rw [h1] at h2
    refine IsCancelSMul.right_cancel _ _ (Quotient.mk (orbitRel G P) x).out (h2.trans ?_)
    rw [mul_smul, ha]
  refine ⟨fun z => s (a z.1) ((μ (a z.1))⁻¹ * z.2), fun g z => ?_⟩
  change s (a (g • z.1)) ((μ (a (g • z.1)))⁻¹ * (μ g * z.2)) = _
  rw [ha', hs, map_mul, mul_inv, mul_comm (μ g)⁻¹, mul_assoc, inv_mul_cancel_left,
    mul_inv_cancel_left, add_comm]

variable {μ ε}

/-- **The class of the double cover of `ε` is a transfer** from the double cover of `μ`, if `ε` is
the sum of the transfer `s(·, 1) + s(·, -1)` and of the coboundary of a locally constant function
`δ` on `P`. -/
theorem exists_transfer_eq_w₁ {s : G → ℤˣ → F} (hs : ∀ g h e, s (g * h) e = s g (μ h * e) + s h e)
    (δ : C(P, ℤˣ)) (hδ : ∀ (g : G) x, unitBit (δ (g • x)) =
      unitBit (δ x) + s g 1 + s g (-1) + unitBit (ε g)) :
    ∃ y : H (AssociatedCover P μ) 1, transfer (isQuotientCoveringMap_toBase μ hq) 1 y =
      w₁ (isQuotientCoveringMap_toBase ε hq) := by
  obtain ⟨k, hk⟩ := exists_twisted_function (P := P) μ hs
  have hD := isQuotientCoveringMap_toBase μ hq
  have hX := isQuotientCoveringMap_toBase ε hq
  have hm := isQuotientCoveringMap_mk (P := P) μ
  have surj (n : ℕ) : Function.Surjective ((singMap (mk (P := P) μ)).app (Opposite.op ⦋n⦌)) :=
    IsQuotientCoveringMap.toSSet_map_app_surjective (p := TopCat.ofHom (mk (P := P) μ)) hm _
  -- the labelling of the cover of `ε`
  let l₀ : SignedProduct P ε → F := fun z =>
    k ((z.1, 1) : P × ℤˣ) + k ((z.1, -1) : P × ℤˣ) + unitBit (δ z.1) + unitBit z.2
  have hsum (g : G) (x : P) : k ((g • x, 1) : P × ℤˣ) + k ((g • x, -1) : P × ℤˣ) =
      k ((x, 1) : P × ℤˣ) + k ((x, -1) : P × ℤˣ) + (s g 1 + s g (-1)) := by
    have h1 : k ((g • x, μ g * 1) : P × ℤˣ) = k ((x, 1) : P × ℤˣ) + s g 1 := hk g ((x, 1) : P × ℤˣ)
    have h2 : k ((g • x, μ g * -1) : P × ℤˣ) = k ((x, -1) : P × ℤˣ) + s g (-1) :=
      hk g ((x, -1) : P × ℤˣ)
    have h3 : k ((g • x, 1) : P × ℤˣ) + k ((g • x, -1) : P × ℤˣ) =
        k ((g • x, μ g * 1) : P × ℤˣ) + k ((g • x, μ g * -1) : P × ℤˣ) := by
      rcases Int.units_eq_one_or (μ g) with h | h
      · rw [h, one_mul, one_mul]
      · rw [h, mul_one, show (-1 : ℤˣ) * -1 = 1 from rfl, add_comm]
    rw [h3, h1, h2]
    ring
  let l : Label (AssociatedCover P ε) :=
    { value := Quotient.lift l₀ fun a b ⟨g, hg⟩ => by
        rw [← hg]
        change k ((g • b.1, 1) : P × ℤˣ) + k ((g • b.1, -1) : P × ℤˣ) + unitBit (δ (g • b.1)) +
          unitBit (ε g * b.2) = _
        rw [hsum, hδ, unitBit_mul]
        change _ = k ((b.1, 1) : P × ℤˣ) + k ((b.1, -1) : P × ℤˣ) + unitBit (δ b.1) + unitBit b.2
        generalize s g 1 = a₁
        generalize s g (-1) = a₂
        generalize unitBit (ε g) = a₃
        generalize k ((b.1, 1) : P × ℤˣ) + k ((b.1, -1) : P × ℤˣ) = a₄
        generalize unitBit (δ b.1) = a₅
        generalize unitBit b.2 = a₆
        revert a₁ a₂ a₃ a₄ a₅ a₆
        decide
      flip := fun x => by
        obtain ⟨z, rfl⟩ := mk_surjective ε x
        change k ((z.1, 1) : P × ℤˣ) + k ((z.1, -1) : P × ℤˣ) + unitBit (δ z.1) +
          unitBit (-1 * z.2) = k ((z.1, 1) : P × ℤˣ) + k ((z.1, -1) : P × ℤˣ) + unitBit (δ z.1) +
          unitBit z.2 + 1
        rw [unitBit_neg_one_mul, add_assoc _ (unitBit z.2)] }
  -- the cocycle on the cover of `μ`
  let c : E₁ (AssociatedCover P μ) → F := fun t =>
    k (lst (surj 1 t).choose) - k (fst (surj 1 t).choose)
  have hsnd (t : E₁ (SignedProduct P μ)) : (lst t).2 = (fst t).2 :=
    apply_vertexAt_eq (X := SignedProduct P μ) ⟨Prod.snd, continuous_snd⟩ t 1 0
  have hc (t : E₁ (SignedProduct P μ)) : c ((singMap (mk μ)).app _ t) = k (lst t) - k (fst t) := by
    obtain ⟨g, hg⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff
      (p := TopCat.ofHom (mk (P := P) μ)) hm _ t).mp (surj 1 ((singMap (mk μ)).app _ t)).choose_spec
    change k (lst (surj 1 _).choose) - k (fst (surj 1 _).choose) = _
    rw [← hg]
    change k (g • lst t) - k (g • fst t) = _
    rw [hk, hk, hsnd, add_sub_add_right_eq_sub]
  let u : (Cx (Sing (AssociatedCover P μ))).X 1 := (valC _ 1).symm c
  have hu (t : E₁ (SignedProduct P μ)) :
      valC _ 1 u ((singMap (mk μ)).app _ t) = k (lst t) - k (fst t) :=
    (congrFun ((valC _ 1).apply_symm_apply c) _).trans (hc t)
  have hpull : (mapC (singMap (mk (P := P) μ))).f 1 u =
      (Cx (Sing (SignedProduct P μ))).d 0 1 (pointCochain k) := by
    apply cochain_ext
    intro t
    rw [valC_mapC, hu, point_differential]
  have hcl : (Cx (Sing (AssociatedCover P μ))).d 1 2 u = 0 := by
    have hz : (mapC (singMap (mk (P := P) μ))).f 2
        ((Cx (Sing (AssociatedCover P μ))).d 1 2 u) = 0 := by
      rw [← ModuleCat.comp_apply, ← (mapC (singMap (mk (P := P) μ))).comm, ModuleCat.comp_apply,
        hpull, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
      rfl
    apply cochain_ext
    intro t
    obtain ⟨t, rfl⟩ := surj 2 t
    rw [← valC_mapC, hz, valC_zero, valC_zero]
  let z := (Cx (Sing (AssociatedCover P μ))).moduleCatCyclesMk u 2 (by simp) hcl
  have hz (t) : cycleValue z t = valC _ 1 u t := by
    rw [cycleValue, HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine ⟨(Cx (Sing (AssociatedCover P μ))).homologyπ 1 z, ?_⟩
  rw [← class_eq_w₁ hX l]
  refine transfer_homologyπ_of_values hD 1 z (cocycle hX l) fun t => ?_
  obtain ⟨t, rfl⟩ := surj 1 t
  -- the lift of the edge to the cover of `ε`
  let r : C(SignedProduct P μ, SignedProduct P ε) :=
    ⟨fun z => ((z.1, 1) : P × ℤˣ), continuous_fst.prodMk continuous_const⟩
  let r' := (mk ε).comp r
  have h1 : (toBase μ hq).comp (mk μ) = (toBase ε hq).comp r' := rfl
  have h2 : (deck hD (-1)).comp (mk μ) = (mk μ).comp (SignedProduct.swap μ) := rfl
  have e1 : (singMap (toBase μ hq)).app _ ((singMap (mk μ)).app _ t) =
      (singMap (toBase ε hq)).app _ ((singMap r').app _ t) := by
    rw [singMap_comp_app, singMap_comp_app, h1]
  have e2 : (singMap (deck hD (-1))).app _ ((singMap (mk μ)).app _ t) =
      (singMap (mk μ)).app _ ((singMap (SignedProduct.swap μ)).app _ t) := by
    rw [singMap_comp_app, singMap_comp_app, h2]
  have e3 : cycleValue (cocycle hX l) ((singMap (toBase ε hq)).app _ ((singMap r').app _ t)) =
      l.value (r' (lst t)) - l.value (r' (fst t)) :=
    (edge_cocycle hX l _).trans (parity_lift hX l _)
  rw [e1, e2, e3, hz, hz, hu, hu]
  change k (((lst t).1, 1) : P × ℤˣ) + k (((lst t).1, -1) : P × ℤˣ) + unitBit (δ (lst t).1) +
      unitBit 1 - (k (((fst t).1, 1) : P × ℤˣ) + k (((fst t).1, -1) : P × ℤˣ) +
      unitBit (δ (fst t).1) + unitBit 1) =
    k (lst t) - k (fst t) + (k (((lst t).1, -1 * (lst t).2) : P × ℤˣ) -
      k (((fst t).1, -1 * (fst t).2) : P × ℤˣ))
  have hδ' : δ (lst t).1 = δ (fst t).1 :=
    apply_vertexAt_eq (X := SignedProduct P μ) (δ.comp (SignedProduct.fst μ)) t 1 0
  have hall (z : SignedProduct P μ) : k ((z.1, 1) : P × ℤˣ) + k ((z.1, -1) : P × ℤˣ) =
      k z + k ((z.1, -1 * z.2) : P × ℤˣ) := by
    obtain ⟨x, e⟩ := z
    rcases Int.units_eq_one_or e with rfl | rfl
    · rfl
    · exact add_comm _ _
  rw [hδ', hall, hall]
  ring

/-- **Vanishing of a power.** In the situation of `exists_transfer_eq_w₁` suppose that the double
cover of `ε`, pulled back to the double cover of `μ`, has height at most `n`. Then the double cover
of `ε` has height at most `n + 1`. -/
theorem power_w₁_eq_zero_of_monomial {s : G → ℤˣ → F}
    (hs : ∀ g h e, s (g * h) e = s g (μ h * e) + s h e)
    (δ : C(P, ℤˣ)) (hδ : ∀ (g : G) x, unitBit (δ (g • x)) =
      unitBit (δ x) + s g 1 + s g (-1) + unitBit (ε g)) {n : ℕ}
    (h : power (w₁ (isQuotientCoveringMap_toBase ε (isQuotientCoveringMap_mk (P := P) μ))) n = 0) :
    power (w₁ (isQuotientCoveringMap_toBase ε hq)) (n + 1) = 0 := by
  obtain ⟨y, hy⟩ := exists_transfer_eq_w₁ hq hs δ hδ
  have hD := isQuotientCoveringMap_toBase μ hq
  have pull := w₁_natural (isQuotientCoveringMap_toBase ε (isQuotientCoveringMap_mk (P := P) μ))
    (isQuotientCoveringMap_toBase ε hq) (pullback ε μ) (toBase μ hq)
    (fun x => by obtain ⟨z, rfl⟩ := mk_surjective ε x; rfl)
    (fun x => by obtain ⟨z, rfl⟩ := mk_surjective ε x; rfl)
  change Postnikov.pull (toBase μ hq) Height.R 1
    (w₁ (isQuotientCoveringMap_toBase ε hq)) = _ at pull
  rw [← pull, ← Geometry.height_map] at h
  have h1 := transfer_cup_pull hD (i := 1) (j := n + 1) (n := n + 1 + 1) (by omega) y
    (power (w₁ (isQuotientCoveringMap_toBase ε hq)) n)
  rw [h, hy] at h1
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · rw [map_zero, map_zero]

end AssociatedCover

end TopComb.Height.DoubleCover
