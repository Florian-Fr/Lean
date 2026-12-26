module

public import TopComb.ChernCharacter.LocalClasses

/-!
# The value of a cycle on a class with support at a point

Let `c` be the cycle given by a section `S` near a manifold `C` in a vector space `X`, so that `C`
is the zero set of `S` and `g` a retraction of a neighbourhood to `C`. Let `χ` be a chart of `C` at
`p` such that `(S, χ ∘ g)` is transverse to zero at `p`. Then the value of the cycle on the class
`χ^*Λ` of `(C, C ∖ p)` is `± 1` for a unit class `Λ` of the model space
(`IndexClasses.lam_toAbs_of_chart`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Topology Module Set TauCeti Bornology
open TopComb.FramedManifolds TopComb.BaseBordism

open scoped ContDiff

namespace TopComb.IndexClasses

/-- The product along two maps as a product of classes of one space. -/
theorem relCup_eq_relCup_pairPull {X M N : Type} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] {p q n : ℕ} {f₁ : C(X, N)} {f₂ : C(X, M)} {A₁ : Set N} {A₂ : Set M}
    (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) {B₁ B₂ Z : Set X} (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
    (hf₁ : MapsTo f₁ B₁ A₁) (hf₂ : MapsTo f₂ B₂ A₂) (hZ : Z ⊆ B₁ ∪ B₂)
    (hZ' : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) (h : p + q = n) (a : PairH ℝ N A₁ p)
    (b : PairH ℝ M A₂ q) : BaseBordism.relCup f₁ f₂ h₁ h₂ hZ' h a b =
      InvolutionSignature.relCup hB₁ hB₂ hZ h (pairPull f₁ hf₁ p a) (pairPull f₂ hf₂ q b) := by
  have h₃ := pairPull_cross_eq (D := Z) (Z := {z | z.1 ∈ A₁ ∨ z.2 ∈ A₂}) (f₁.prodMk f₂) h₁ h₂
    (fun _ h ↦ h) h hB₁ hB₂ hZ hZ' f₁ f₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hf₁ hf₂ a b
  rw [cross_eq_relCup] at h₃
  exact (BaseBordism.pairPull_relCup (Z := {z : N × M | z.1 ∈ A₁ ∨ z.2 ∈ A₂}) h₁ h₂
    (fun _ h ↦ h) h a (f₁.prodMk f₂) hZ' b).symm.trans h₃

namespace OrBundle

/-- **The trivial bundle** `K × V` with the class of a unit class `Λ` of `V`. -/
def ofUnit (K : Type) [TopologicalSpace K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {Λ : PairH ℝ V {0}ᶜ d} (hΛ : IsUnitClass Λ) : OrBundle K where
  E := V
  P := .const K 1
  idem _ := ContinuousLinearMap.ext fun _ ↦ rfl
  exists_bound := ⟨‖(1 : V →L[ℝ] V)‖, fun _ ↦ le_rfl⟩
  rk := d
  Θ := pairPull ⟨Tot.vec, Tot.continuous_vec⟩ (fun _ h ↦ h) _ Λ
  unit x := (congrArg IsUnitClass (pairPull_pairPull _ _ _ _ _ _)).mpr (hΛ.linPull (rangeOne K _ x))

variable {X K V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K] [T1Space K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ξ : OrBundle K} {O : Set X} {g : C(O, K)} {Q : X → ξ.E →L[ℝ] ξ.E} {S : X → ξ.E} {A : Set X}
  {W : Set K} {χ : C(W, V)} {τ : X → V} {z : X} {d : ℕ}

omit [T1Space K] in
/-- The section `(S, τ)` near a point. -/
theorem isTransverseZeroSet_ofUnit (H : IsTransverseZeroSet ξ.P O g Q S A)
    {Λ : PairH ℝ V {0}ᶜ d} (hΛ : IsUnitClass Λ) {O₂ : Set X} (hO₂ : IsOpen O₂) (h₂ : O₂ ⊆ O)
    (hτ : ContDiffOn ℝ ∞ τ O₂) (hz : ∀ x, x ∈ O₂ ∧ S x = 0 ∧ τ x = 0 ↔ x = z)
    (htr : ∀ v, ∃ w, fderiv ℝ S z w = 0 ∧ fderiv ℝ τ z w = v) :
    IsTransverseZeroSet (ξ.sum (ofUnit K hΛ)).P O₂ (g.comp (inclusionMap h₂))
      (fun x ↦ (Q x).prodMap 1) (fun x ↦ (S x, τ x)) {z} where
  isOpen := hO₂
  contDiffOn_proj := contDiffOn_prodMap (H.contDiffOn_proj.mono h₂) contDiffOn_const
  proj_eq p := ContinuousLinearMap.ext fun v ↦ Prod.ext
    (congrArg (fun T : ξ.E →L[ℝ] ξ.E ↦ T v.1) (H.proj_eq ⟨p, h₂ p.2⟩)) rfl
  contDiffOn := (H.contDiffOn.mono h₂).prodMk hτ
  apply_eq p hp := Prod.ext (H.apply_eq p (h₂ hp)) rfl
  transverse p hp h₀ := by
    rintro ⟨v₁, v₂ : V⟩
    obtain rfl := (hz p).1 ⟨hp, congrArg Prod.fst h₀, congrArg Prod.snd h₀⟩
    have h₃ := (((H.contDiffOn.mono h₂).contDiffAt (hO₂.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have h₄ := ((hτ.contDiffAt (hO₂.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨w₁, hw₁⟩ := H.transverse p (h₂ hp) (congrArg Prod.fst h₀) v₁
    obtain ⟨w₂, hw₂, hw₂'⟩ := htr (v₂ - fderiv ℝ τ p w₁)
    refine ⟨w₁ + w₂, ?_⟩
    refine (congrArg (fun T : X →L[ℝ] ξ.E × V ↦ (Q p).prodMap (1 : V →L[ℝ] V) (T (w₁ + w₂)))
      (h₃.prodMk h₄).fderiv).trans (Prod.ext ?_ ?_)
    · change Q p (fderiv ℝ S p (w₁ + w₂)) = Q p v₁
      rw [map_add, hw₂, add_zero, hw₁]
    · change fderiv ℝ τ p (w₁ + w₂) = v₂
      rw [map_add, hw₂', add_sub_cancel]
  mem_iff x := ⟨fun h ↦ ⟨((hz x).2 h).1, Prod.ext ((hz x).2 h).2.1 ((hz x).2 h).2.2⟩,
    fun h ↦ (hz x).1 ⟨h.1, congrArg Prod.fst h.2, congrArg Prod.snd h.2⟩⟩
  isCompact := isCompact_singleton

/-- **The value on the class of a chart**: let `c` be the cycle of the section `S` with the zero set
`A`, and let `χ` be a chart of `K` at `p` with `χ(p) = 0`, such that `z ∈ A` is the only point over
`p` and `(S, χ ∘ g)` is transverse to zero at `z`. Then the value of `c` on the class with the
restriction `χ^*Λ` is `1` or `-1`, for a unit class `Λ`. -/
theorem lam_toAbs_of_chart (H : IsTransverseZeroSet ξ.P O g Q S A) {c : C(X, ThomSpace ξ.P)}
    (hA : zeroSet c = A) (hO : finiteSet c ⊆ O) (hb : IsBounded (finiteSet c))
    (t : C(finiteSet c, ℝ)) (ht : ∀ x, 0 < t x)
    (h₁ : ∀ x, (finiteMap c x).pt = g (inclusionMap hO x))
    (h₂ : ∀ x, (finiteMap c x).vec = t x • S x) (p : W) (hχ : Function.Injective χ)
    (hχp : χ p = 0) {O₂ : Set X} (hO₂ : IsOpen O₂) (h₃ : O₂ ⊆ O)
    (h₄ : ∀ x : O, x.1 ∈ O₂ → g x ∈ W) (hτ : ContDiffOn ℝ ∞ τ O₂)
    (h₅ : ∀ (x : O) (hx : x.1 ∈ O₂), τ x = χ ⟨g x, h₄ x hx⟩) (hz : z ∈ O₂) (hzA : z ∈ A)
    (hzp : ∀ x : O, x.1 ∈ A → (g x = p ↔ x.1 = z))
    (htr : ∀ v, ∃ w, fderiv ℝ S z w = 0 ∧ fderiv ℝ τ z w = v)
    {Λ : PairH ℝ V {0}ᶜ d} (hΛ : IsUnitClass Λ) {a : PairH ℝ K {p.1}ᶜ d}
    (ha : res W d a = pairPull χ (mapsTo_chart hχ hχp) d Λ) {n : ℕ} (h : d + ξ.rk = n)
    {u : PairH ℝ X {0}ᶜ n} (hu : IsUnitClass u) :
    ξ.lam h u c (toAbs {p.1}ᶜ d a) = 1 ∨ ξ.lam h u c (toAbs {p.1}ᶜ d a) = -1 := by
  subst hA
  have hz' (x) : x ∈ O₂ ∧ S x = 0 ∧ τ x = 0 ↔ x = z := by
    have key (x) (hx : x ∈ O₂) : τ x = 0 ↔ g ⟨x, h₃ hx⟩ = p := by
      rw [h₅ ⟨x, h₃ hx⟩ hx, ← hχp]
      exact ⟨fun h ↦ congrArg Subtype.val (hχ h), fun h ↦ congrArg χ (Subtype.ext h)⟩
    constructor
    · rintro ⟨hx, h₆, h₇⟩
      exact (hzp ⟨x, h₃ hx⟩ ((H.mem_iff x).2 ⟨h₃ hx, h₆⟩)).1 ((key x hx).1 h₇)
    · rintro rfl
      exact ⟨hz, ((H.mem_iff x).1 hzA).2, (key x hz).2 ((hzp ⟨x, h₃ hz⟩ hzA).2 rfl)⟩
  have := hu.finiteDimensional
  have H₂ := isTransverseZeroSet_ofUnit H hΛ hO₂ h₃ hτ hz' htr
  obtain ⟨c₂, hA₂, hO₂', t₂, hc₂, ht₂, h₁₂, h₂₂⟩ := exists_cycle_of_section H₂
  have hzz : zeroSet c₂ ⊆ zeroSet c := by rwa [hA₂, singleton_subset_iff]
  let η : OrBundle K := ofUnit K hΛ
  obtain rfl : ξ.rk + η.rk = n := (add_comm _ _).trans h
  suffices h₆ : thomPull c (ξ.thomMap h (toAbs {p.1}ᶜ d a)) = ((-1 : ℤ) ^ (ξ.rk * d)) •
      widen hzz (ξ.rk + η.rk) (thomPull c₂ (ξ.sum η).Θ) by
    rw [lam_apply, h₆, map_zsmul, integ_widen hu.gen hzz (hb.subset (zeroSet_subset c))]
    have h₇ := integ_eq_one_or_neg_one (ξ.sum η).idem (ξ.sum η).unit hu hc₂ hA₂
    rcases neg_one_pow_eq_or ℤ (ξ.rk * d) with h₈ | h₈
    · rwa [h₈, one_smul]
    · rw [h₈, neg_one_smul, neg_eq_iff_eq_neg, neg_inj]
      exact h₇.symm
  have hD : IsOpen {x : O | x.1 ∉ zeroSet c} :=
    (isClosed_zeroSet c).isOpen_compl.preimage continuous_subtype_val
  have hZ : ∀ x ∈ {x : O | x.1 ∉ zeroSet c₂}, g x ∈ ({p.1}ᶜ : Set K) ∨
      ContinuousMap.id O x ∈ {x : O | x.1 ∉ zeroSet c} := by
    intro x hx
    by_cases hx' : x.1 ∈ zeroSet c
    · exact .inl fun h ↦ hx (hA₂ ▸ (hzp x hx').1 h)
    · exact .inr hx'
  let θ : PairH ℝ O {x : O | x.1 ∉ zeroSet c} ξ.rk := pairPull H.toTot H.mapsTo_toTot ξ.rk ξ.Θ
  obtain ⟨w, hw⟩ := (bijective_res (k := ℝ) (isClosed_zeroSet c₂) H.isOpen
    (hzz.trans H.subset) (ξ.rk + η.rk)).2
      (BaseBordism.relCup g (.id O) isOpen_compl_singleton hD hZ h a θ)
  have h₆ : thomPull c (ξ.thomMap h (toAbs {p.1}ᶜ d a)) = widen hzz (ξ.rk + η.rk) w := by
    refine (bijective_res (k := ℝ) (isClosed_zeroSet c) H.isOpen H.subset _).1 ?_
    rw [res_thomPull_of_section H rfl hO t ht h₁ h₂]
    have hid : MapsTo (ContinuousMap.id O) {p : O | p.1 ∉ zeroSet c} {p : O | p.1 ∉ zeroSet c₂} :=
      fun p hp h ↦ hp (hzz h)
    refine Eq.trans ?_ (res_pairPull_id (mapsTo_id_compl hzz) hid w).symm
    rw [hw, BaseBordism.pairPull_relCup]
    exact (pairPull_cupPull H.toTot H.mapsTo_toTot ξ.proj h ξ.Θ _).trans
      (BaseBordism.relCup_eq_cupPull isOpen_compl_singleton h a hD θ).symm
  rw [h₆, ← map_zsmul]
  refine congrArg _ ((bijective_res (k := ℝ) (isClosed_zeroSet c₂) hO₂
    (hA₂ ▸ H₂.subset) _).1 ?_)
  let i : C(O₂, O) := inclusionMap h₃
  let v : C(O₂, V) := ⟨fun x ↦ τ x, hτ.continuousOn.domRestrict⟩
  let j : C(O₂, W) := ⟨fun x ↦ ⟨g (i x), h₄ _ x.2⟩, by fun_prop⟩
  have hvj : v = χ.comp j := ContinuousMap.ext fun x ↦ h₅ (i x) x.2
  let A₁ : Set O₂ := {x | x.1 ∉ zeroSet c}
  let B₁ : Set O₂ := v ⁻¹' {0}ᶜ
  have hA₁ : IsOpen A₁ := (isClosed_zeroSet c).isOpen_compl.preimage continuous_subtype_val
  have hB₁ : IsOpen B₁ := isOpen_compl_singleton.preimage v.continuous
  have hm₁ : MapsTo (g.comp i) B₁ {p.1}ᶜ := fun x hx h ↦ hx (by
    change v x = 0
    rw [hvj, ← hχp]
    exact congrArg χ (Subtype.ext h))
  have hm₂ : MapsTo j B₁ {x : W | x.1 ∉ ({p.1} : Set K)} := hm₁
  have hZ₁ : {x : O₂ | x.1 ∉ zeroSet c₂} ⊆ A₁ ∪ B₁ := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or] at h
    refine hx (hA₂ ▸ (hz' x).1 ⟨x.2, ((H.mem_iff _).1 (not_not.1 h.1)).2, not_not.1 h.2⟩)
  have key (v' : C(O₂, V)) (hv : v' = χ.comp j) (hm : MapsTo v' B₁ {0}ᶜ) :
      pairPull (χ.comp j) ((mapsTo_chart hχ hχp).comp hm₂) d Λ = pairPull v' hm d Λ := by
    subst hv
    rfl
  have e₁ : pairPull (g.comp i) hm₁ d a = pairPull v (fun _ h ↦ h) d Λ :=
    (pairPull_pairPull j hm₂ (inclMap W) (mapsTo_res {p.1} W) d a).symm.trans
      ((congrArg (pairPull j hm₂ d) ha).trans
        ((pairPull_pairPull j hm₂ χ (mapsTo_chart hχ hχp) d Λ).trans
          (key v hvj fun _ h ↦ h)))
  have hi : MapsTo i A₁ {x : O | x.1 ∉ zeroSet c} := fun _ h ↦ h
  have e₂ : res O₂ (ξ.rk + η.rk) w = InvolutionSignature.relCup hB₁ hA₁
      (hZ₁.trans (union_comm _ _).subset) h (pairPull (g.comp i) hm₁ d a)
        (pairPull i hi ξ.rk θ) :=
    (pairPull_inclusionMap_res h₃ w).symm.trans ((congrArg _ hw).trans
      ((BaseBordism.pairPull_relCup isOpen_compl_singleton hD hZ h a i (fun _ h ↦ h) θ).trans
        (relCup_eq_relCup_pairPull isOpen_compl_singleton hD hB₁ hA₁ hm₁ hi _ _ h a θ)))
  let f' : C(O₂, η.T) := ⟨fun x ↦ .of (g (i x)) (v x) rfl,
    Tot.continuous_iff.2 ⟨(g.comp i).continuous, v.continuous⟩⟩
  have hf : MapsTo (H.toTot.comp i) A₁ ξ.T₀ := fun x hx ↦ H.mapsTo_toTot (hi hx)
  have hf' : MapsTo f' B₁ η.T₀ := fun _ h ↦ h
  have hm₃ : MapsTo H₂.toTot {x : O₂ | x.1 ∉ zeroSet c₂} (ξ.sum η).T₀ := by
    rw [hA₂]
    exact H₂.mapsTo_toTot
  have e₃ : res O₂ (ξ.rk + η.rk) (thomPull c₂ (ξ.sum η).Θ) =
      InvolutionSignature.relCup hA₁ hB₁ hZ₁ rfl (pairPull i hi ξ.rk θ)
        (pairPull v (fun _ h ↦ h) d Λ) :=
    (res_thomPull_of_section H₂ hA₂ hO₂' t₂ ht₂ h₁₂ h₂₂ (ξ.sum η).Θ).trans
      ((pairPull_sum_Θ ξ η H₂.toTot hm₃ (H.toTot.comp i) f' (fun _ ↦ rfl)
        (fun _ ↦ rfl) hA₁ hB₁ hZ₁ hf hf').trans (congrArg₂
          (fun a b ↦ InvolutionSignature.relCup hA₁ hB₁ hZ₁ rfl a b)
          (pairPull_pairPull i hi H.toTot H.mapsTo_toTot ξ.rk ξ.Θ).symm
          (pairPull_pairPull _ _ _ _ _ _)))
  refine Eq.trans ?_ ((map_zsmul (res O₂ (ξ.rk + η.rk)) _ _).trans (congrArg _ e₃)).symm
  rw [e₂, e₁]
  exact InvolutionSignature.relCup_comm hA₁ hB₁ hZ₁ _ rfl h _ _

end OrBundle

end TopComb.IndexClasses
