module

public import TopComb.BaseBordism.TransverseZeroSets

@[expose] public section

/-!
# The collapse of a transverse section

A smooth section `S` over an open subset `O` of a normed space `X` with a compact set `A` of zeros
has a collapse `c : X → Th(P)`: it is `x ↦ (g(x), β(x)⁻¹ S(x))` on a small neighbourhood `V` of `A`
and `∞` outside `V`, for a smooth function `β` with the support `V` and with `β⁻¹(1) = A`. If `S` is
transverse to zero, then so is `c`, and its zero set is `A`
(`TopComb.BaseBordism.IsTransverseZeroSet.exists_collapse`).

The section with a zero set `A` of dimension `d = 2m`, `m > 0` even, gives the form
`x ↦ ξ((x ⌣ x)_!)` on `Hᵐ(A; ℝ)`. It has index `0` if the classes of `π_L(Th(P))`, `L = dim X`, have
finite order (`TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion`).
-/

noncomputable section

open Set Function Topology TauCeti Module Filter
open TopComb.FramedManifolds
open scoped ContDiff unitInterval

namespace TopComb.BaseBordism

section Collapse

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} {O : Set X}
  {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X} {r : ℕ}

/-- If the finite part of a map `c` to the Thom space is a positive multiple of a map `f` to the
total space, the class `c^*Θ` is the class given by `f^*Θ`. -/
theorem pairPull_thomPull_of_smul {X : Type} [TopologicalSpace X] {A O : Set X}
    {c : C(X, ThomSpace P)} (hA : zeroSet c = A) (hO : finiteSet c ⊆ O) (f : C(O, Tot P))
    (hf : MapsTo f {p : O | p.1 ∉ A} {z : Tot P | z.vec ≠ 0}) (t : C(finiteSet c, ℝ))
    (ht : ∀ x, 0 < t x) (hpt : ∀ x, (finiteMap c x).pt = (f (inclusionMap hO x)).pt)
    (hvec : ∀ x, (finiteMap c x).vec = t x • (f (inclusionMap hO x)).vec)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} {U : PairH ℝ X Aᶜ r}
    (hU : res O r U = pairPull f hf r Θ) (hs : MapsTo (ContinuousMap.id X) Aᶜ (zeroSet c)ᶜ) :
    pairPull (ContinuousMap.id X) hs r (thomPull c Θ) = U := by
  subst hA
  rw [pairPull_id]
  refine (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c) (zeroSet_subset c)
    r).1 ?_
  rw [res_thomPull, ← pairPull_inclusionMap_res hO, hU, pairPull_pairPull]
  let a (z : I × finiteSet c) : ℝ := (1 - (z.1 : ℝ)) * t z.2 + z.1
  have ha (z) : 0 < a z := by
    have h₀ := z.1.2.1
    have h₁ := z.1.2.2
    rcases h₀.eq_or_lt with h | h
    · change 0 < (1 - (z.1 : ℝ)) * t z.2 + z.1
      rw [← h, sub_zero, one_mul, add_zero]
      exact ht _
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (ht _).le) h
  let v (z : I × finiteSet c) : Tot P := f (inclusionMap hO z.2)
  let T : (finiteMap c).Homotopy (f.comp (inclusionMap hO)) :=
    { toFun := fun z => .of (v z).pt (a z • (v z).vec) (by rw [map_smul, Tot.apply_vec])
      continuous_toFun := by
        have hv : Continuous v := by fun_prop
        refine Tot.continuous_iff.2 ⟨show Continuous fun z => (v z).pt from
          Tot.continuous_pt.comp hv, ?_⟩
        exact Continuous.smul (by fun_prop) (Tot.continuous_vec.comp hv)
      map_zero_left := fun x => Tot.ext (hpt x).symm (by
        rw [hvec]
        change ((1 - (0 : ℝ)) * t x + 0) • _ = _
        rw [sub_zero, one_mul, add_zero])
      map_one_left := fun x => Tot.ext rfl (by
        change ((1 - (1 : ℝ)) * t x + 1) • _ = _
        rw [sub_self, zero_mul, zero_add, one_smul]
        rfl) }
  refine DFunLike.congr_fun (pairPull_eq_of_homotopy _ _ T (fun s x hx => ?_) r) Θ
  exact smul_ne_zero (ha (s, x)).ne' (hf (show (inclusionMap hO x).1 ∉ zeroSet c from hx))

/-- The class `U` that a collapse `c` pulls back from the Thom space, composed with a map `T`: the
pull back of `U` along `T` is the class of the collapse `c ∘ T`. -/
theorem pairPull_eq_thomPull_comp {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {A : Set X} (c : C(X, ThomSpace P)) (T : C(X', X)) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r}
    {U : PairH ℝ X Aᶜ r} (hA : zeroSet c = A)
    (hU : ∀ hs : MapsTo (ContinuousMap.id X) Aᶜ (zeroSet c)ᶜ,
      pairPull (ContinuousMap.id X) hs r (thomPull c Θ) = U)
    (hT : MapsTo T (zeroSet (c.comp T))ᶜ Aᶜ) :
    pairPull T hT r U = thomPull (c.comp T) Θ := by
  subst hA
  have hs : MapsTo (ContinuousMap.id X) (zeroSet c)ᶜ (zeroSet c)ᶜ := fun _ h => h
  rw [← hU hs, pairPull_id hs r]
  exact pairPull_thomPull c T Θ

/-- **The collapse** of a transverse section with a compact set of zeros. -/
theorem IsTransverseZeroSet.exists_collapse [FiniteDimensional ℝ X]
    (H : IsTransverseZeroSet P O g Q S A) :
    ∃ (c : C(X, ThomSpace P)) (_ : zeroSet c = A) (D : Set X), Bornology.IsBounded D ∧
      IsTransverse c ∧ (∀ x ∉ D, c x = ThomSpace.infty) ∧
      ∀ (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) (U : PairH ℝ X Aᶜ r),
        res O r U = pairPull H.toTot H.mapsTo_toTot r Θ →
          ∀ hs : MapsTo (ContinuousMap.id X) Aᶜ (zeroSet c)ᶜ,
            pairPull (ContinuousMap.id X) hs r (thomPull c Θ) = U := by
  classical
  obtain ⟨V, hV, hAV, hVO, hVc⟩ :=
    exists_open_between_and_isCompact_closure H.isCompact H.isOpen H.subset
  obtain ⟨β, hβ, hβr, hβV, hβA⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV H.isClosed hAV
  have hV' : V ⊆ O := subset_closure.trans hVO
  have hβ₀ (x) : 0 ≤ β x := (hβr ⟨x, rfl⟩).1
  have hβ₁ (x) : x ∈ V ↔ β x ≠ 0 := by rw [← hβV, mem_support]
  let u (x : V) : Tot P := .of (g ⟨x, hV' x.2⟩) ((β x)⁻¹ • S x) (by
    rw [map_smul, H.apply_section ⟨x, hV' x.2⟩])
  have hu : Continuous u := Tot.continuous_iff.2 ⟨by
    change Continuous fun x : V => g ⟨x, hV' x.2⟩
    fun_prop, ((hβ.continuous.comp continuous_subtype_val).inv₀ fun x : V => (hβ₁ x).1 x.2).smul
      (H.continuous_section.comp (continuous_inclusion hV'))⟩
  let c₀ : X → ThomSpace P := fun x => if h : x ∈ V then .coe (u ⟨x, h⟩) else .infty
  have hc₀ (x : V) : c₀ x = .coe (u x) := dite_eq_left x.2
  have hc₁ (x) (h : x ∉ V) : c₀ x = .infty := dite_eq_right h
  have hc₂ (x) (h : c₀ x ≠ .infty) : x ∈ V := by
    by_contra h'
    exact h (hc₁ x h')
  have hc : Continuous c₀ := by
    refine ThomSpace.continuous_iff.2 ⟨fun a ha => ?_, fun R => ?_⟩
    · refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨a, hc₂ a ha⟩)).1 ?_
      exact ((ThomSpace.continuous_coe.comp hu).congr fun x => (hc₀ x).symm).continuousAt
    · have h₁ : IsClosed (closure V ∩ {x | ‖S x‖ ≤ R * β x}) := by
        have h₂ : ContinuousOn (fun x => R * β x - ‖S x‖) (closure V) :=
          (continuous_const.mul hβ.continuous).continuousOn.sub
            (H.contDiffOn.continuousOn.mono hVO).norm
        convert h₂.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici (t := Ici (0 : ℝ))
          using 2
        ext x
        exact sub_nonneg.symm
      convert h₁ using 1
      ext x
      have key (hx : x ∈ V) : ‖(β x)⁻¹ • S x‖ ≤ R ↔ ‖S x‖ ≤ R * β x := by
        have h₃ : 0 < β x := (hβ₀ x).lt_of_ne ((hβ₁ x).1 hx).symm
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hβ₀ x), inv_mul_le_iff₀ h₃, mul_comm]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hx : x ∈ V := hc₂ x (hzx ▸ ThomSpace.coe_ne_infty z)
        obtain rfl := ThomSpace.coe_injective (hzx.trans (hc₀ ⟨x, hx⟩))
        exact ⟨subset_closure hx, (key hx).1 hz⟩
      · rintro ⟨hx, hx'⟩
        have hxV : x ∈ V := by
          by_contra h
          have h₃ : β x = 0 := by
            by_contra h'
            exact h ((hβ₁ x).2 h')
          have h₄ : S x = 0 := by
            rwa [mem_ofPred_eq, h₃, mul_zero, norm_le_zero_iff] at hx'
          exact h (hAV ((H.mem_iff x).2 ⟨hVO hx, h₄⟩))
        exact ⟨u ⟨x, hxV⟩, (key hxV).2 hx', (hc₀ ⟨x, hxV⟩).symm⟩
  let c : C(X, ThomSpace P) := ⟨c₀, hc⟩
  have hfin (x) : x ∈ finiteSet c ↔ x ∈ V :=
    ⟨hc₂ x, fun h h' => ThomSpace.coe_ne_infty _ ((hc₀ ⟨x, h⟩).symm.trans h')⟩
  have hvec (x) (hx : x ∈ V) : (c x).vec = (β x)⁻¹ • S x := congrArg ThomSpace.vec (hc₀ ⟨x, hx⟩)
  have hproj (x) (hx : x ∈ V) : (c x).proj = Q x :=
    (congrArg ThomSpace.proj (hc₀ ⟨x, hx⟩)).trans (H.proj_eq ⟨x, hV' hx⟩).symm
  have hzero : zeroSet c = A := by
    ext x
    refine ⟨fun h => ?_, fun h => ⟨(hfin x).2 (hAV h), ?_⟩⟩
    · have hx := (hfin x).1 h.1
      refine (H.mem_iff x).2 ⟨hV' hx, ?_⟩
      exact (smul_eq_zero.1 ((hvec x hx).symm.trans h.2)).resolve_left
        (inv_ne_zero ((hβ₁ x).1 hx))
    · rw [hvec x (hAV h), ((H.mem_iff x).1 h).2, smul_zero]
  have hvec' (x) (hx : x ∈ V) : (fun x => (c x).vec) =ᶠ[𝓝 x] fun x => (β x)⁻¹ • S x := by
    filter_upwards [hV.mem_nhds hx] using hvec
  have hS (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ S x :=
    H.contDiffOn.contDiffAt (H.isOpen.mem_nhds (hV' hx))
  refine ⟨c, hzero, V, hVc.isBounded.subset subset_closure, ⟨fun x hx => ?_, fun x hx => ?_,
    fun x hx z => ?_⟩, hc₁, fun Θ U hU hs => ?_⟩
  · have hx' := (hfin x).1 hx
    refine (H.contDiffOn_proj.contDiffAt (H.isOpen.mem_nhds (hV' hx'))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hx'] using hproj
  · have hx' := (hfin x).1 hx
    exact ((hβ.contDiffAt.inv ((hβ₁ x).1 hx')).smul (hS x hx')).congr_of_eventuallyEq (hvec' x hx')
  · have hx' := (hfin x).1 hx.1
    have hxA : x ∈ A := hzero ▸ hx
    obtain ⟨-, h₀⟩ := (H.mem_iff x).1 hxA
    obtain ⟨ξ, hξ⟩ := H.transverse x (hV' hx') h₀ z
    refine ⟨ξ, ?_⟩
    have h₁ := ((hS x hx').differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun x => (β x)⁻¹) (fderiv ℝ (fun x => (β x)⁻¹) x) x :=
      ((hβ.contDiffAt.inv ((hβ₁ x).1 hx')).differentiableAt (by simp)).hasFDerivAt
    have h₃ : fderiv ℝ (fun x => (c x).vec) x ξ = fderiv ℝ S x ξ := by
      rw [(hvec' x hx').fderiv_eq, (h₂.fun_smul h₁).fderiv]
      simp [h₀, (hβA x).1 hxA]
    rw [h₃, hproj x hx']
    exact hξ
  · have hO : finiteSet c ⊆ O := fun x hx => hV' ((hfin x).1 hx)
    have hx (x : finiteSet c) : β x ≠ 0 := (hβ₁ x).1 ((hfin x).1 x.2)
    refine pairPull_thomPull_of_smul hzero hO H.toTot H.mapsTo_toTot
      ⟨fun x => (β x)⁻¹, (hβ.continuous.comp continuous_subtype_val).inv₀ hx⟩
      (fun x => inv_pos.2 ((hβ₀ x).lt_of_ne (hx x).symm)) (fun x => ?_) (fun x => ?_) hU hs
    all_goals
      have h₁ : finiteMap c x = u ⟨x, (hfin x).1 x.2⟩ :=
        ThomSpace.coe_injective ((coe_finiteMap c x).trans (hc₀ ⟨x, (hfin x).1 x.2⟩))
      rw [h₁]
      rfl

end Collapse

section Transport

variable {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] {A B N : Set X} {d r q : ℕ}

/-- A homeomorphism and its inverse cancel in the cohomology of the pairs. -/
theorem pairPull_symm_pairPull {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {A B : Set X} {A' B' : Set X'} (T : X' ≃ₜ X) (hT : MapsTo (T : C(X', X)) A' A)
    (hB : MapsTo (ContinuousMap.id X') B' A') (hT' : MapsTo (T.symm : C(X, X')) B B')
    (hid : MapsTo (ContinuousMap.id X) B A) (q : ℕ) (z : PairH ℝ X A q) :
    pairPull (T.symm : C(X, X')) hT' q (pairPull (ContinuousMap.id X') hB q
      (pairPull (T : C(X', X)) hT q z)) = pairPull (ContinuousMap.id X) hid q z := by
  rw [pairPull_pairPull, pairPull_pairPull]
  exact DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext T.apply_symm_apply) _ _ q) z

omit [NormedSpace ℝ X] in
/-- The functional of the preimage of a zero set under a homeomorphism `T`. -/
theorem gysinFunctional_comp_absPull (T : X' ≃ₜ X) {A' N' B' : Set X'}
    (hA : IsClosed A) (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A))
    (hρ : ∀ z, ρ (inclusionMap hAN z) = z) (hAB : A ⊆ B) (hA' : IsClosed A') (hN' : IsOpen N')
    (hAN' : A' ⊆ N') (ρ' : C(N', A')) (hρ' : ∀ z, ρ' (inclusionMap hAN' z) = z) (hAB' : A' ⊆ B')
    (hq : d + r = q) (U : PairH ℝ X Aᶜ r) (ξ : PairH ℝ X Bᶜ q →ₗ[ℝ] ℝ)
    (hT : MapsTo (T : C(X', X)) A'ᶜ Aᶜ) (hT' : MapsTo (T.symm : C(X, X')) Bᶜ B'ᶜ) (e : C(A', A))
    (he : ∀ z, (e z : X) = T z) :
    gysinFunctional hA' hN' hAN' ρ' hAB' hq (pairPull (T : C(X', X)) hT r U)
      (ξ ∘ₗ pairPull (T.symm : C(X, X')) hT' q) ∘ₗ absPull e d =
        gysinFunctional hA hN hAN ρ hAB hq U ξ := by
  refine LinearMap.ext fun x => ?_
  have h₁ := pairPull_gysin hA hN hAN ρ hρ hA' hN' hAN' ρ' hρ' hq (T : C(X', X)) hT e he U x
  refine Eq.trans ?_ (congrArg ξ (pairPull_symm_pairPull T hT (mapsTo_id_compl hAB') hT'
    (mapsTo_id_compl hAB) q (gysin hA hN hAN ρ hq U x)))
  exact congrArg (fun z => ξ (pairPull (T.symm : C(X, X')) hT' q
    (pairPull (ContinuousMap.id X') (mapsTo_id_compl hAB') q z))) h₁.symm

omit [NormedSpace ℝ X] in
/-- **Invariance under homeomorphisms**: the zero set `A` and its preimage under a homeomorphism `T`
have the same index, for suitable functionals. -/
theorem cupIndex_gysinFunctional_homeomorph (T : X' ≃ₜ X) {A' : Set X'} (hA' : A' = T ⁻¹' A)
    (hA : IsClosed A) (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A))
    (hρ : ∀ z, ρ (inclusionMap hAN z) = z) (hAB : A ⊆ B) (hq : d + r = q) (U : PairH ℝ X Aᶜ r)
    (ξ : PairH ℝ X Bᶜ q →ₗ[ℝ] ℝ) {m : ℕ} (hm : m + m = d) (hT : MapsTo (T : C(X', X)) A'ᶜ Aᶜ)
    (hT' : MapsTo (T.symm : C(X, X')) Bᶜ (T ⁻¹' B)ᶜ) :
    ∃ (hA₁ : IsClosed A') (hN₁ : IsOpen (T ⁻¹' N)) (hAN₁ : A' ⊆ T ⁻¹' N) (ρ₁ : C(T ⁻¹' N, A'))
      (_ : ∀ z, ρ₁ (inclusionMap hAN₁ z) = z) (hAB₁ : A' ⊆ T ⁻¹' B),
      cupIndex hm (gysinFunctional hA hN hAN ρ hAB hq U ξ) =
        cupIndex hm (gysinFunctional hA₁ hN₁ hAN₁ ρ₁ hAB₁ hq
          (pairPull (T : C(X', X)) hT r U) (ξ ∘ₗ pairPull (T.symm : C(X, X')) hT' q)) := by
  let e : A' ≃ₜ A := T.sets hA'
  let ρ₁ : C(T ⁻¹' N, A') := ⟨fun z => e.symm (ρ ⟨T z, z.2⟩), by fun_prop⟩
  have hAN₁ : A' ⊆ T ⁻¹' N := hA' ▸ fun z hz => hAN hz
  have hAB₁ : A' ⊆ T ⁻¹' B := hA' ▸ fun z hz => hAB hz
  have hA₁ : IsClosed A' := hA' ▸ hA.preimage T.continuous
  have hρ₁ (z) : ρ₁ (inclusionMap hAN₁ z) = z := e.symm_apply_eq.2 (hρ (e z))
  refine ⟨hA₁, hN.preimage T.continuous, hAN₁, ρ₁, hρ₁, hAB₁, ?_⟩
  rw [← gysinFunctional_comp_absPull T hA hN hAN ρ hρ hAB hA₁ (hN.preimage T.continuous) hAN₁ ρ₁ hρ₁
    hAB₁ hq U ξ hT hT' (e : C(A', A)) (fun _ => rfl)]
  exact cupIndex_comp_absPull hm (e : C(A', A)) (bijective_absPull_homeomorph e m) _

/-- For a bounded set `D` of a normed space of dimension `L` there is an affine isomorphism `T` of
`ℝᴸ` and the space with `T⁻¹(D) ⊆ (0, 1)ᴸ`. -/
theorem exists_affine_cube [FiniteDimensional ℝ X] {L : ℕ} (hL : finrank ℝ X = L) {D : Set X}
    (hD : Bornology.IsBounded D) : ∃ (T : (Fin L → ℝ) ≃ₜ X) (l : (Fin L → ℝ) ≃L[ℝ] X) (b : X),
      (∀ x, T x = l x + b) ∧ ∀ x, T x ∈ D → x ∈ openCube L := by
  let e : (Fin L → ℝ) ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, hL])
  obtain ⟨M, hM, hDM⟩ := (hD.image (e.symm : X →L[ℝ] (Fin L → ℝ))).subset_ball_lt 0 0
  have hM₂ : 2 * M ≠ 0 := by positivity
  let l : (Fin L → ℝ) ≃L[ℝ] X :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * M) hM₂)).trans e
  let b : X := e fun _ => -M
  have hl (x) : l x = e ((2 * M) • x) := rfl
  refine ⟨l.toHomeomorph.trans (Homeomorph.addRight b), l, b, fun _ => rfl, fun x hx j => ?_⟩
  have h₁ : e.symm (l x + b) = fun j => 2 * M * x j - M := by
    rw [hl, ← map_add, e.symm_apply_apply]
    rfl
  have h₂ := (pi_norm_lt_iff hM).1 (mem_ball_zero_iff.1 (hDM ⟨_, hx, h₁⟩)) j
  rw [Real.norm_eq_abs, abs_lt] at h₂
  exact ⟨by nlinarith [h₂.1], by nlinarith [h₂.2]⟩

end Transport

section Torsion

variable {X K E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : C(K, E →L[ℝ] E)} {O : Set X} {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **The collapse as a map on `ℝᴸ`**: the zero set of a transverse section over an open subset of a
space of dimension `L` has the same index as the zero set of a transverse map `ℝᴸ → Th(P)` with the
value `∞` outside the open cube. -/
theorem IsTransverseZeroSet.exists_cube (H : IsTransverseZeroSet P O g Q S A)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} {U : PairH ℝ X Aᶜ (finrank ℝ F)}
    (hU : res O (finrank ℝ F) U = pairPull H.toTot H.mapsTo_toTot (finrank ℝ F) Θ) {L : ℕ}
    (hX : finrank ℝ X = L) {m d : ℕ} (hmd : m + m = d) (hn : d + finrank ℝ F = L) {N : Set X}
    (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) (hρ : ∀ z, ρ (inclusionMap hAN z) = z)
    {B : Set X} (hAB : A ⊆ B) (hB : Convex ℝ B) (hBb : Bornology.IsBounded B)
    (ξ : PairH ℝ X Bᶜ L →ₗ[ℝ] ℝ) :
    ∃ (c : C(Fin L → ℝ, ThomSpace P)) (_ : IsTransverse c)
      (_ : ∀ x ∉ openCube L, c x = ThomSpace.infty) (N' : Set (Fin L → ℝ)) (hN' : IsOpen N')
      (hYN : zeroSet c ⊆ N') (ρ' : C(N', zeroSet c)) (_ : ∀ z, ρ' (inclusionMap hYN z) = z)
      (B' : Set (Fin L → ℝ)) (hYB : zeroSet c ⊆ B') (_ : Convex ℝ B') (_ : Bornology.IsBounded B')
      (ξ' : PairH ℝ (Fin L → ℝ) B'ᶜ L →ₗ[ℝ] ℝ),
      cupIndex hmd (gysinFunctional H.isClosed hN hAN ρ hAB hn U ξ) =
        cupIndex hmd (gysinEval Θ c hN' hYN ρ' hYB hn ξ') := by
  obtain ⟨c, hcA, D, hD, hc, hcD, hcU⟩ := H.exists_collapse (r := finrank ℝ F)
  obtain ⟨T, l, b, hTl, hTD⟩ := exists_affine_cube hX hD
  let c' : C(Fin L → ℝ, ThomSpace P) := c.comp (T : C(Fin L → ℝ, X))
  have hc'L : ∀ x ∉ openCube L, c' x = ThomSpace.infty := fun x hx => hcD _ fun h => hx (hTD x h)
  have hc' : IsTransverse c' := isTransverse_of_local fun x _ => by
    have h₁ : (T : (Fin L → ℝ) → X) = fun x => l x + b := funext hTl
    have h₂ : ContDiff ℝ ∞ T := by
      rw [h₁]
      exact l.contDiff.add contDiff_const
    refine ⟨c, T, hc, h₂.contDiffAt, ?_, .rfl⟩
    rw [h₁, fderiv_add_const, ContinuousLinearEquiv.fderiv]
    exact l.surjective
  have hA' : zeroSet c' = T ⁻¹' A := by rw [← hcA]; rfl
  have hT : MapsTo (T : C(Fin L → ℝ, X)) (zeroSet c')ᶜ Aᶜ := fun x hx h => hx (by rwa [hA'])
  have hT' : MapsTo (T.symm : C(X, Fin L → ℝ)) Bᶜ (T ⁻¹' B)ᶜ := fun x hx h => hx (by
    have h₁ : T (T.symm x) ∈ B := h
    rwa [T.apply_symm_apply] at h₁)
  obtain ⟨hA₁, hN₁, hAN₁, ρ₁, hρ₁, hAB₁, h₁⟩ := cupIndex_gysinFunctional_homeomorph T hA' H.isClosed
    hN hAN ρ hρ hAB hn U ξ hmd hT hT'
  have h₂ : pairPull (T : C(Fin L → ℝ, X)) hT (finrank ℝ F) U = thomPull c' Θ :=
    pairPull_eq_thomPull_comp c (T : C(Fin L → ℝ, X)) hcA (hcU Θ U hU) hT
  have hB' : Convex ℝ (T ⁻¹' B) := by
    have h₃ : T ⁻¹' B = (l : (Fin L → ℝ) →ₗ[ℝ] X) ⁻¹' ((fun x => x + b) ⁻¹' B) := by
      ext x
      exact iff_of_eq (congrArg (· ∈ B) (hTl x))
    rw [h₃]
    exact (hB.translate_preimage_left b).linear_preimage _
  have hBb' : Bornology.IsBounded (T ⁻¹' B) := by
    obtain ⟨R, hR⟩ := hBb.exists_norm_le
    refine ((Metric.isBounded_closedBall (x := (0 : X)) (r := R + ‖b‖)).image
      (l.symm : X →L[ℝ] (Fin L → ℝ))).subset fun x hx => ⟨l x, ?_, l.symm_apply_apply x⟩
    have h₃ : l x = T x - b := by rw [hTl, add_sub_cancel_right]
    rw [mem_closedBall_zero_iff, h₃]
    exact (norm_sub_le _ _).trans (by gcongr; exact hR _ hx)
  refine ⟨c', hc', hc'L, T ⁻¹' N, hN₁, hAN₁, ρ₁, hρ₁, T ⁻¹' B, hAB₁, hB', hBb',
    ξ ∘ₗ pairPull (T.symm : C(X, Fin L → ℝ)) hT' L, ?_⟩
  rw [h₁, h₂]
  rfl

/-- **Zero sets have index `0` if the homotopy group of the Thom space is a torsion group.** Let `P`
be a bounded family of projections of rank `r ≥ 2` over `K` with a class `Θ` of the total space and
the nonzero vectors that is nonzero on each fibre, let `X` be a normed space of dimension
`L = d + r`, `d = 2m`, `m > 0` even, and let `S` be a section over an open subset `O ⊆ X` of the
bundle of the ranges of `P ∘ g`, `g : O → K`, that is transverse to zero with a compact zero set
`A`. If each element of `π_L(Th(P))` has finite order, the form `x ↦ ξ((x ⌣ x)_!)` on `Hᵐ(A; ℝ)`,
for the Gysin homomorphism of the pull back `U` of `Θ`, has index `0`. -/
theorem cupIndex_eq_zero_of_isTorsion (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {U : PairH ℝ X Aᶜ (finrank ℝ F)}
    (hU : res O (finrank ℝ F) U = pairPull H.toTot H.mapsTo_toTot (finrank ℝ F) Θ) {L : ℕ}
    [Nonempty (Fin L)] (hX : finrank ℝ X = L)
    (hπ : ∀ a : HomotopyGroup (Fin L) (ThomSpace P) ThomSpace.infty, ∃ k : ℕ, a ^ (k + 1) = 1)
    {m d : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hn : d + finrank ℝ F = L) {N : Set X}
    (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) (hρ : ∀ z, ρ (inclusionMap hAN z) = z)
    {B : Set X} (hAB : A ⊆ B) (hB : Convex ℝ B) (hBb : Bornology.IsBounded B)
    (ξ : PairH ℝ X Bᶜ L →ₗ[ℝ] ℝ) :
    cupIndex hmd (gysinFunctional H.isClosed hN hAN ρ hAB hn U ξ) = 0 := by
  obtain ⟨c, hc, hcL, N', hN', hYN, ρ', hρ', B', hYB, hB', hBb', ξ', h⟩ :=
    H.exists_cube hU hX hmd hn hN hAN ρ hρ hAB hB hBb ξ
  obtain ⟨k, hk⟩ := hπ (loopClass (cubeLoop c hcL))
  rw [h]
  exact cupIndex_eq_zero_of_pow_eq_one hP hC hr hF hΘ hc hcL hk hm hm₀ hmd hn hN' hYN ρ' hρ' hYB
    hB' hBb' ξ'

end Torsion

end TopComb.BaseBordism
