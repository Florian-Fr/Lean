module

public import AdmissiblePrescribable.PLTop.PLKit.GenericShear
public import AdmissiblePrescribable.PLTop.PLVocab
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-!
# C1♭, clause 3♭: the `DimLE` bookkeeping

On `P`, the surgered sheet `F'` is either `F` or of chart form `Ξ ∘ Θ`, where `Ξ` is the chart
`(w, n) ↦ G w + ε Disp(π w, n)` and `Θ` lands over the U-turn `Γ` in `G`'s domain. After a generic
shift `v` of the U-turn, `F'` is in general position relative to the background on `P`.

* Part A (convexity). `linear_eq_zero_of_injOn`: an affine map injective on a convex set has linear
  part injective on its `vectorSpan`. Hence `DimLE.of_mapsTo_injOn` (pullback of `DimLE`) and
  `exists_affine_ext_of_injOn` (the extension lemma: an affine piece injective on its convex cell
  agrees there with an affine map with injective linear part, when `dim source ≤ dim target`).
* Part B (`T̃`, and the generic-translation lemmas GT, GT′ of `PLKit/GenericTranslate.lean` and
  `PLKit/GenericShear.lean`). `DimLE.coincidence_of_injOn`, `dimLE_tilde`, `eventually_dimLE_over`,
  `eventually_dimLE_comp`: the one-point sets of `Ξ ∘ Θ` over a generic shift have dimension
  `β - (dim E - K)`. `UTurn.exists_of_taper`: a base `W₀ + β • v` with `W₀`, `β` cellwise affine is
  a U-turn (translated and sheared pieces).
* Part C (bookkeeping). `gpRel_of_split`: `GPRel` on `b` from `GPRel b_F F` off `S`, injectivity
  on `b ∩ S`, and the one-point bounds. `dimLE_xSet`, `pieceAff_yval`: the inputs of Part B for
  each tuple type.
* Part D. `eventually_gpRel`: all (countably many) tuple types at once, for a residual set of
  shifts (`residual_le_genericFilter`, `exists_mem_of_eventually_residual`).

Genericity is needed for infinitely many tuple types when a background cell has dimension
`≥ d`, so the shift is chosen in the `residual` filter (countable intersections of open dense
sets), not in `genericFilter`.
-/

noncomputable section

open Set Filter Module

namespace AdmissiblePrescribable

namespace Clause3

section Convex

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- Every vector of the span of a convex set `C` is `r • (a - b)` with `r ≥ 0`, `a, b ∈ C`. -/
theorem exists_smul_sub_of_mem_vectorSpan {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty)
    {v : E} (hv : v ∈ vectorSpan ℝ C) : ∃ r : ℝ, 0 ≤ r ∧ ∃ a ∈ C, ∃ b ∈ C, v = r • (a - b) := by
  obtain ⟨c, hc⟩ := hne
  rw [vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨1, zero_le_one, a, ha, b, hb, by simp [vsub_eq_sub]⟩
  | zero => exact ⟨0, le_rfl, c, hc, c, hc, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := hx
    obtain ⟨s, hs, a', ha', b', hb', rfl⟩ := hy
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · have hr0 : r = 0 := by linarith
      have hs0 : s = 0 := by linarith
      exact ⟨0, le_rfl, c, hc, c, hc, by simp [hr0, hs0]⟩
    · have e1 : (r + s) * (r / (r + s)) = r := mul_div_cancel₀ _ h.ne'
      have e2 : (r + s) * (s / (r + s)) = s := mul_div_cancel₀ _ h.ne'
      have hsum : r / (r + s) + s / (r + s) = 1 := by
        rw [← add_div, div_self h.ne']
      refine ⟨r + s, h.le, (r / (r + s)) • a + (s / (r + s)) • a',
        hC ha ha' (by positivity) (by positivity) hsum,
        (r / (r + s)) • b + (s / (r + s)) • b', hC hb hb' (by positivity) (by positivity) hsum, ?_⟩
      simp only [smul_sub, smul_add, smul_smul, e1, e2]
      abel
  | smul t x _ hx =>
    obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := hx
    rcases le_or_gt 0 t with ht | ht
    · exact ⟨t * r, mul_nonneg ht hr, a, ha, b, hb, by rw [smul_smul]⟩
    · refine ⟨(-t) * r, mul_nonneg (by linarith) hr, b, hb, a, ha, ?_⟩
      rw [smul_smul, ← neg_sub a b, smul_neg, neg_mul, neg_smul, neg_neg]

/-- An affine map injective on a convex set `C` has linear part injective on `vectorSpan C`. -/
theorem linear_eq_zero_of_injOn {C : Set E} (hC : Convex ℝ C) (f : E →ᵃ[ℝ] E')
    (hf : InjOn f C) {v : E} (hv : v ∈ vectorSpan ℝ C) (h0 : f.linear v = 0) : v = 0 := by
  rcases C.eq_empty_or_nonempty with he | hne
  · rw [he, vectorSpan_empty] at hv
    exact (Submodule.mem_bot ℝ).1 hv
  obtain ⟨r, -, a, ha, b, hb, rfl⟩ := exists_smul_sub_of_mem_vectorSpan hC hne hv
  rw [map_smul] at h0
  rcases smul_eq_zero.1 h0 with hr | hab
  · rw [hr, zero_smul]
  · have : f a = f b := by
      have := f.linear_apply_vsub a b
      rw [vsub_eq_sub, vsub_eq_sub] at this
      rw [← sub_eq_zero, ← this, hab]
    rw [hf ha hb this, sub_self, smul_zero]

/-- The `vectorSpan` of a convex set on which `f` is injective maps injectively: its dimension is
at most that of any affine subspace containing the image. -/
theorem finrank_vectorSpan_le_of_injOn {C : Set E} (hC : Convex ℝ C) (f : E →ᵃ[ℝ] E')
    (hf : InjOn f C) (P : AffineSubspace ℝ E') [FiniteDimensional ℝ P.direction]
    (hCP : f '' C ⊆ P) : finrank ℝ (vectorSpan ℝ C) ≤ finrank ℝ P.direction := by
  let g := f.linear.domRestrict (vectorSpan ℝ C)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (linear_eq_zero_of_injOn hC f hf v.2 hv)
  rw [← LinearMap.finrank_range_of_inj hg]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  have h1 : g v ∈ (vectorSpan ℝ C).map f.linear := ⟨v, v.2, rfl⟩
  rw [AffineMap.map_vectorSpan] at h1
  have h2 := vectorSpan_mono ℝ hCP h1
  rwa [← AffineSubspace.direction_eq_vectorSpan] at h2

variable [FiniteDimensional ℝ E']

/-- **Pullback of `DimLE` along an affine map injective on a convex set.** -/
theorem DimLE.of_mapsTo_injOn {C S : Set E} {T : Set E'} (hC : Convex ℝ C) (f : E →ᵃ[ℝ] E')
    (hf : InjOn f C) (hSC : S ⊆ C) (hST : MapsTo f S T) {k : ℤ} (hT : DimLE T k) :
    DimLE S k := by
  obtain ⟨n, P, hTP, hP⟩ := hT
  let B : Fin n → Set E := fun i => C ∩ f ⁻¹' (P i)
  refine ⟨n, fun i => affineSpan ℝ (B i), ?_, fun i => ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hTP (hST hx))
    exact mem_iUnion.2 ⟨i, subset_affineSpan ℝ _ ⟨hSC hx, hi⟩⟩
  · rw [direction_affineSpan]
    have hBc : Convex ℝ (B i) := hC.inter ((P i).convex.affine_preimage f)
    have := finrank_vectorSpan_le_of_injOn hBc f (hf.mono inter_subset_left) (P i)
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
    exact (Int.ofNat_le.2 this).trans (hP i)

/-- `DimLE` pulls back along a map that is piecewise affine and injective on convex pieces. -/
theorem DimLE.of_mapsTo_pieces {S : Set E} {T : Set E'} {m : ℕ} (B : Fin m → Set E)
    (f : Fin m → E →ᵃ[ℝ] E') (g : E → E') (hB : ∀ l, Convex ℝ (B l))
    (hf : ∀ l, InjOn (f l) (B l)) (hSB : S ⊆ ⋃ l, B l) (hg : ∀ l, EqOn g (f l) (S ∩ B l))
    (hST : MapsTo g S T) {k : ℤ} (hT : DimLE T k) : DimLE S k := by
  refine (DimLE.biUnion (s := univ) finite_univ fun l _ =>
    DimLE.of_mapsTo_injOn (S := S ∩ B l) (hB l) (f l) (hf l) inter_subset_right
      (fun x hx => (hg l hx) ▸ hST hx.1) hT).mono ?_ le_rfl
  intro x hx
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hSB hx)
  exact mem_biUnion (mem_univ l) ⟨hx, hl⟩

omit [FiniteDimensional ℝ E'] in
/-- An injective linear map from a smaller-dimensional space exists. -/
theorem exists_injective_of_finrank_le {V' R' : Type*} [AddCommGroup V'] [Module ℝ V']
    [FiniteDimensional ℝ V'] [AddCommGroup R'] [Module ℝ R'] [FiniteDimensional ℝ R']
    (h : finrank ℝ V' ≤ finrank ℝ R') : ∃ j : V' →ₗ[ℝ] R', Function.Injective j :=
  Module.Free.exists_linearMap_injective_of_linearIndependent_of_lift_rank_le
    (Module.finBasis ℝ R').linearIndependent (by
      rw [← Module.finrank_eq_rank (R := ℝ) (M := V'), Cardinal.mk_fin, Cardinal.lift_natCast,
        Cardinal.lift_natCast]
      exact_mod_cast h)

/-- **The extension lemma.** An affine map injective on a convex
set `C` agrees on `C` with an affine map whose linear part is injective, provided
`dim E ≤ dim E'`. (Used for the pieces of the chart `Ξ`, where source and target both have
dimension `d`.) -/
theorem exists_affine_ext_of_injOn [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (f : E →ᵃ[ℝ] E') (hf : InjOn f C) (hdim : finrank ℝ E ≤ finrank ℝ E') :
    ∃ g : E →ᵃ[ℝ] E', Function.Injective g.linear ∧ EqOn f g C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · obtain ⟨j, hj⟩ := exists_injective_of_finrank_le hdim
    exact ⟨j.toAffineMap, hj, fun _ h => absurd h (notMem_empty _)⟩
  set V := vectorSpan ℝ C
  obtain ⟨V', hV⟩ := Submodule.exists_isCompl V
  set R := V.map f.linear
  obtain ⟨R', hR⟩ := Submodule.exists_isCompl R
  -- `f.linear` is injective on `V`
  have hinjV : Function.Injective (f.linear.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (linear_eq_zero_of_injOn hC f hf v.2 hv)
  have hRV : finrank ℝ R = finrank ℝ V := by
    rw [← LinearMap.finrank_range_of_inj hinjV, LinearMap.range_domRestrict]
  have h1 := Submodule.finrank_add_eq_of_isCompl hV
  have h2 := Submodule.finrank_add_eq_of_isCompl hR
  obtain ⟨j, hj⟩ := exists_injective_of_finrank_le (V' := V') (R' := R') (by omega)
  let L : E →ₗ[ℝ] E' := LinearMap.ofIsCompl hV (f.linear.domRestrict V) (R'.subtype ∘ₗ j)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, b, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hV x
    have hab : f.linear a + (j b : E') = 0 := by
      have := hx
      simp only [L, map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right,
        LinearMap.domRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype] at this
      exact this
    have hfa : f.linear a ∈ R := ⟨a, a.2, rfl⟩
    have hjb : (j b : E') ∈ R' := (j b).2
    have hfa0 : f.linear a = 0 := by
      have hmem : f.linear a ∈ R ⊓ R' := ⟨hfa, by
        rw [eq_neg_of_add_eq_zero_left hab]; exact R'.neg_mem hjb⟩
      rwa [hR.inf_eq_bot, Submodule.mem_bot] at hmem
    have ha0 : (a : E) = 0 := linear_eq_zero_of_injOn hC f hf a.2 hfa0
    have hjb0 : j b = 0 := by
      rw [hfa0, zero_add] at hab
      exact Subtype.ext hab
    have hb0 : b = 0 := hj (hjb0.trans (map_zero j).symm)
    rw [ha0, hb0, Submodule.coe_zero, add_zero]
  let g : E →ᵃ[ℝ] E' :=
    { toFun := fun x => L (x - c₀) + f c₀
      linear := L
      map_vadd' := fun x v => by
        simp only [vadd_eq_add]
        rw [add_sub_assoc, map_add, add_assoc] }
  refine ⟨g, hL, fun x hx => ?_⟩
  change f x = L (x - c₀) + f c₀
  have hxV : x - c₀ ∈ V := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hc₀
  have : L (x - c₀) = f.linear (x - c₀) := by
    simpa using LinearMap.ofIsCompl_apply_left hV (φ := f.linear.domRestrict V)
      (ψ := R'.subtype ∘ₗ j) ⟨x - c₀, hxV⟩
  rw [this, ← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]

end Convex

/-! ### Part B: the set `T̃` over a generic translate of the U-turn -/

section Tilde

variable {E₁ E₂ G : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ G]

/-- **`T̃` for a map injective on a convex piece** (`DimLE.coincidence_of_injective` without the
extension to an injective linear part): the pairs `(y, x)` with `y ∈ B`, `x ∈ S`, `Ξ y = Z x`
have dimension at most that of `S`. -/
theorem DimLE.coincidence_of_injOn (Ξ : E₁ →ᵃ[ℝ] G) {B : Set E₁} (hB : Convex ℝ B)
    (hΞ : InjOn Ξ B) (Z : E₂ →ᵃ[ℝ] G) {S : Set E₂} {β : ℤ} (hS : DimLE S β) :
    DimLE {p : E₁ × E₂ | p.1 ∈ B ∧ p.2 ∈ S ∧ Ξ p.1 = Z p.2} β := by
  let φ : E₁ × E₂ →ᵃ[ℝ] G × E₂ :=
    (Ξ.comp (AffineMap.fst) - Z.comp (AffineMap.snd)).prod AffineMap.snd
  let ι : E₂ →ᵃ[ℝ] G × E₂ := (AffineMap.const ℝ E₂ (0 : G)).prod (AffineMap.id ℝ E₂)
  refine DimLE.of_mapsTo_injOn (C := B ×ˢ univ) (hB.prod convex_univ) φ ?_ ?_ ?_ (hS.image ι)
  · rintro ⟨y, x⟩ ⟨hy, -⟩ ⟨y', x'⟩ ⟨hy', -⟩ h
    have h2 : x = x' := congrArg Prod.snd h
    subst h2
    have h1 : Ξ y - Z x = Ξ y' - Z x := congrArg Prod.fst h
    have := hΞ hy hy' (sub_left_inj.1 h1)
    simp only at this
    rw [this]
  · rintro ⟨y, x⟩ ⟨hy, -, -⟩
    exact ⟨hy, mem_univ _⟩
  · rintro ⟨y, x⟩ ⟨-, hx, hyx⟩
    refine ⟨x, hx, ?_⟩
    change ((0 : G), x) = (Ξ y - Z x, x)
    rw [hyx, sub_self]

end Tilde

section Over

/-- The U-turn `Γ_v` after a shift by `v` (for GT and GT′): translated pieces
`Pi i + a i • v` (`a i ≠ 0`), and sheared pieces `H j + ℝ^× (u₀ j + c j • v)` (the ramps of the
taper, off their fixed crease `H j`), all of dimension `≤ K`. -/
structure UTurn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℤ) where
  nT : ℕ
  Pi : Fin nT → AffineSubspace ℝ E
  dim_Pi : ∀ i, (finrank ℝ (Pi i).direction : ℤ) ≤ K
  a : Fin nT → ℝ
  a_ne : ∀ i, a i ≠ 0
  nS : ℕ
  H : Fin nS → AffineSubspace ℝ E
  dim_H : ∀ j, (finrank ℝ (H j).direction : ℤ) + 1 ≤ K
  u₀ : Fin nS → E
  c : Fin nS → ℝ
  c_ne : ∀ j, c j ≠ 0

/-- `w` lies on the U-turn shifted by `v`. -/
def UTurn.Over {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℤ} (Γ : UTurn E K)
    (v w : E) : Prop :=
  (∃ i, w - Γ.a i • v ∈ Γ.Pi i) ∨ ∃ j, ∃ h ∈ Γ.H j, ∃ t : ℝ, t ≠ 0 ∧ w = h + t • (Γ.u₀ j + Γ.c j • v)

theorem affine_apply_eq {P E' : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup E']
    [Module ℝ E'] (f : P →ᵃ[ℝ] E') (x : P) : f x = f.linear x + f 0 := by
  simpa using congrFun (AffineMap.decomp f) x

/-- **The U-turn of a tapered shift.** If the base is `W₀ + β • v` with `W₀` and the taper `β`
affine on finitely many cells of a parameter space `P` (`dim P ≤ K`), then the points of the base
with `β ≠ 0` lie on a U-turn `Γ_v` whose pieces do not depend on `v`: cells where `β` is constant
give translated pieces, cells where `β` is not constant give sheared pieces (GT′). -/
theorem UTurn.exists_of_taper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P] {D : Set P} (W₀ : P → E)
    (β : P → ℝ) {m : ℕ} (σ : Fin m → Set P) (A : Fin m → P →ᵃ[ℝ] E) (ℓ : Fin m → P →ᵃ[ℝ] ℝ)
    (hcov : D ⊆ ⋃ l, σ l) (hA : ∀ l, EqOn W₀ (A l) (D ∩ σ l))
    (hℓ : ∀ l, EqOn β (ℓ l) (D ∩ σ l)) {K : ℤ} (hK : (finrank ℝ P : ℤ) ≤ K) (hK1 : 1 ≤ K) :
    ∃ Γ : UTurn E K, ∀ v, ∀ x ∈ D, β x ≠ 0 → Γ.Over v (W₀ x + β x • v) := by
  classical
  have he : ∀ l, ∃ e : P, (ℓ l).linear ≠ 0 → (ℓ l).linear e = 1 := fun l => by
    by_cases h : (ℓ l).linear = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ : ∃ e, (ℓ l).linear e ≠ 0 := by
        by_contra hne
        push Not at hne
        exact h (LinearMap.ext hne)
      exact ⟨((ℓ l).linear e)⁻¹ • e, fun _ => by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he]⟩
  choose e he using he
  let y₀ : Fin m → P := fun l => -(ℓ l 0) • e l
  refine ⟨{
    nT := m
    Pi := fun l => if (ℓ l).linear = 0 then (⊤ : AffineSubspace ℝ P).map (A l) else ⊥
    dim_Pi := fun l => ?_
    a := fun l => if (ℓ l).linear = 0 ∧ ℓ l 0 ≠ 0 then ℓ l 0 else 1
    a_ne := fun l => by split_ifs with h; exacts [h.2, one_ne_zero]
    nS := m
    H := fun l => if (ℓ l).linear = 0 then ⊥ else
      AffineSubspace.mk' (A l (y₀ l)) ((LinearMap.ker (ℓ l).linear).map (A l).linear)
    dim_H := fun l => ?_
    u₀ := fun l => (A l).linear (e l)
    c := fun _ => 1
    c_ne := fun _ => one_ne_zero }, fun v x hx hβ => ?_⟩
  · by_cases h : (ℓ l).linear = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), AffineSubspace.map_direction]
      exact (Int.ofNat_le.2 (Submodule.finrank_map_le _ _)).trans
        ((Int.ofNat_le.2 (Submodule.finrank_le _)).trans hK)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), AffineSubspace.direction_bot, finrank_bot]
      omega
  · by_cases h : (ℓ l).linear = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), AffineSubspace.direction_bot, finrank_bot]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), AffineSubspace.direction_mk']
      have hlt : finrank ℝ (LinearMap.ker (ℓ l).linear) < finrank ℝ P := by
        refine Submodule.finrank_lt fun htop => h ?_
        exact LinearMap.ext fun x => LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
      have := Submodule.finrank_map_le (A l).linear (LinearMap.ker (ℓ l).linear)
      omega
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov hx)
    rw [hA l ⟨hx, hl⟩, hℓ l ⟨hx, hl⟩]
    rw [hℓ l ⟨hx, hl⟩] at hβ
    by_cases h : (ℓ l).linear = 0
    · -- constant taper: a translated piece
      have hc : ℓ l x = ℓ l 0 := by rw [affine_apply_eq (ℓ l) x, h]; simp
      refine Or.inl ⟨l, ?_⟩
      change A l x + ℓ l x • v - (if (ℓ l).linear = 0 ∧ ℓ l 0 ≠ 0 then ℓ l 0 else 1) • v ∈
        (if (ℓ l).linear = 0 then (⊤ : AffineSubspace ℝ P).map (A l) else ⊥)
      have hc' : ((ℓ l).linear = 0 ∧ ℓ l 0 ≠ 0) = True := eq_true ⟨h, hc ▸ hβ⟩
      rw [ite_eq_left_of_eq_true _ _ hc', ite_eq_left_of_eq_true _ _ (eq_true h), ← hc,
        add_sub_cancel_right]
      exact AffineSubspace.mem_map.2 ⟨x, AffineSubspace.mem_top _ _ _, rfl⟩
    · -- non-constant taper: a sheared piece
      set t := ℓ l x
      refine Or.inr ⟨l, A l (x - t • e l), ?_, t, hβ, ?_⟩
      · change _ ∈ (if (ℓ l).linear = 0 then ⊥ else
          AffineSubspace.mk' (A l (y₀ l)) ((LinearMap.ker (ℓ l).linear).map (A l).linear))
        rw [ite_eq_right_of_eq_false _ _ (eq_false h), AffineSubspace.mem_mk', vsub_eq_sub, ← vsub_eq_sub, ← (A l).linear_apply_vsub,
          vsub_eq_sub]
        refine ⟨_, LinearMap.mem_ker.2 ?_, rfl⟩
        have h1 := affine_apply_eq (ℓ l) x
        simp only [y₀, map_sub, map_smul, he l h, smul_eq_mul]
        rw [show (ℓ l).linear x = t - ℓ l 0 by simp only [t]; linarith [h1]]
        ring
      · rw [affine_apply_eq (A l) x, affine_apply_eq (A l) (x - t • e l), map_sub, map_smul,
          one_smul]
        simp only [smul_add]
        abel

/-- The chart `Ξ : E × N → ℝ^d` (base × fibre) on its domain: affine and injective on each of
finitely many convex pieces. -/
structure Chart (E N : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup N] [Module ℝ N]
    (d : ℕ) where
  Ξ : E × N → Fin d → ℝ
  dom : Set (E × N)
  n : ℕ
  B : Fin n → Set (E × N)
  A : Fin n → (E × N) →ᵃ[ℝ] (Fin d → ℝ)
  convex : ∀ l, Convex ℝ (B l)
  injOn : ∀ l, InjOn (A l) (B l)
  cover : dom ⊆ ⋃ l, B l
  eqOn : ∀ l, EqOn Ξ (A l) (dom ∩ B l)

/-- `y` is affine on each of finitely many pieces covering `X` (no convexity). -/
def PieceAff {V G : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G]
    (y : V → G) (X : Set V) : Prop :=
  ∃ (n : ℕ) (ρ : Fin n → Set V) (Y : Fin n → V →ᵃ[ℝ] G), X ⊆ ⋃ j, ρ j ∧
    ∀ j, EqOn y (Y j) (X ∩ ρ j)

/-- `Θ` is affine and injective on each of finitely many convex pieces covering `S`. -/
def PieceInjOn {U E' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup E'] [Module ℝ E']
    (Θ : U → E') (S : Set U) : Prop :=
  ∃ (m : ℕ) (B : Fin m → Set U) (f : Fin m → U →ᵃ[ℝ] E'), (∀ l, Convex ℝ (B l)) ∧
    (∀ l, InjOn (f l) (B l)) ∧ S ⊆ ⋃ l, B l ∧ ∀ l, EqOn Θ (f l) (S ∩ B l)

variable {E N V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A generic point scaled by `a ≠ 0` is generic. -/
theorem tendsto_smul_genericFilter {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun v : E => a • v) (genericFilter E) (genericFilter E) := by
  intro S hS
  obtain ⟨n, Q, hQ, hQS⟩ := mem_genericFilter.1 hS
  let s : E →ᵃ[ℝ] E := (a • LinearMap.id).toAffineMap
  refine mem_genericFilter.2 ⟨n, fun i => (Q i).comap s, fun i htop => hQ i ?_,
    fun v hv => hQS (a • v) fun i hi => hv i hi⟩
  refine eq_top_iff.2 fun x _ => ?_
  have hx : a⁻¹ • x ∈ ((Q i).comap s).direction := by rw [htop]; trivial
  obtain ⟨y, hy⟩ : ((Q i).comap s : Set E).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hne
    simp only at htop
    rw [hne, AffineSubspace.direction_bot] at htop
    exact hQ i (top_le_iff.1 (htop ▸ bot_le))
  have h1 : a⁻¹ • x +ᵥ y ∈ (Q i).comap s := AffineSubspace.vadd_mem_of_mem_direction hx hy
  have h2 := AffineSubspace.vsub_mem_direction (AffineSubspace.mem_comap.1 h1)
    (AffineSubspace.mem_comap.1 hy)
  simpa [s, vsub_eq_sub, vadd_eq_add, smul_add, smul_smul, mul_inv_cancel₀ ha] using h2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
/-- **`dim T̃ ≤ β`**: the points `(ζ, x)` of the chart domain and of `X` with
`Ξ ζ = y x`. -/
theorem dimLE_tilde (Ξ : Chart E N d) {X : Set V} {β : ℤ} (hX : DimLE X β)
    {y : V → Fin d → ℝ} (hy : PieceAff y X) :
    DimLE {z : (E × N) × V | z.1 ∈ Ξ.dom ∧ z.2 ∈ X ∧ Ξ.Ξ z.1 = y z.2} β := by
  obtain ⟨ny, ρ, Y, hXρ, hYy⟩ := hy
  refine (DimLE.biUnion (s := (univ : Set (Fin Ξ.n × Fin ny))) finite_univ fun lj _ =>
    DimLE.coincidence_of_injOn (Ξ.A lj.1) (Ξ.convex lj.1) (Ξ.injOn lj.1) (Y lj.2) hX).mono ?_
    le_rfl
  rintro ⟨ζ, x⟩ ⟨hζ, hx, hξ⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 (Ξ.cover hζ)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hXρ hx)
  refine mem_biUnion (x := (l, j)) (mem_univ _) ⟨hl, hx, ?_⟩
  simp only
  rw [← Ξ.eqOn l ⟨hζ, hl⟩, ← hYy j ⟨hx, hj⟩, hξ]

/-- **GT and GT′ on `T̃`.** For a generic shift `v`, the points of `T̃` over the shifted U-turn
have dimension `≤ β - (dim E - K)`. -/
theorem eventually_dimLE_over (Ξ : Chart E N d) {K : ℤ} (Γ : UTurn E K) {X : Set V} {β : ℤ}
    (hX : DimLE X β) {y : V → Fin d → ℝ} (hy : PieceAff y X) :
    ∀ᶠ v in genericFilter E, DimLE {z : (E × N) × V | z.1 ∈ Ξ.dom ∧ z.2 ∈ X ∧
      Ξ.Ξ z.1 = y z.2 ∧ Γ.Over v z.1.1} (β - (finrank ℝ E - K)) := by
  set T := {z : (E × N) × V | z.1 ∈ Ξ.dom ∧ z.2 ∈ X ∧ Ξ.Ξ z.1 = y z.2}
  let e : ((E × N) × V) ≃ₗ[ℝ] E × (N × V) := LinearEquiv.prodAssoc ℝ E N V
  have hT' : DimLE (e '' T) β := (dimLE_tilde Ξ hX hy).image e.toLinearMap.toAffineMap
  have h1 : ∀ i, ∀ᶠ v in genericFilter E, DimLE {w : E × (N × V) | w ∈ e '' T ∧
      w.1 - Γ.a i • v ∈ Γ.Pi i} (β - (finrank ℝ E - K)) := fun i =>
    tendsto_smul_genericFilter (Γ.a_ne i)
      (hT'.eventually_dimLE_over_translate (dimLE_of_subset subset_rfl (Γ.dim_Pi i)))
  have h2 : ∀ j, ∀ᶠ v in genericFilter E, DimLE {w : E × (N × V) | w ∈ e '' T ∧
      ∃ h ∈ Γ.H j, ∃ t : ℝ, t ≠ 0 ∧ w.1 = h + t • (Γ.u₀ j + Γ.c j • v)}
      (β - (finrank ℝ E - K)) := fun j =>
    hT'.eventually_dimLE_over_sheared (Γ.H j) (Γ.u₀ j) (Γ.c_ne j) (Γ.dim_H j)
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with v hv1 hv2
  refine DimLE.of_mapsTo_injOn (C := univ) convex_univ e.toLinearMap.toAffineMap
    e.injective.injOn (subset_univ _) ?_
    ((DimLE.biUnion (s := univ) finite_univ fun i _ => hv1 i).union
      (DimLE.biUnion (s := univ) finite_univ fun j _ => hv2 j))
  rintro z ⟨hz1, hz2, hz3, hov⟩
  have hzT : e z ∈ e '' T := ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
  rcases hov with ⟨i, hi⟩ | ⟨j, h, hh, t, ht, hw⟩
  · exact Or.inl (mem_biUnion (mem_univ i) ⟨hzT, hi⟩)
  · exact Or.inr (mem_biUnion (mem_univ j) ⟨hzT, h, hh, t, ht, hw⟩)

/-- **The one-point sets of `Ξ ∘ Θ`.** Coincidence sets depend only on the relation "same image", so
they can be computed in the chart. For a generic shift `v`: whenever `F' = Ξ ∘ Θ` on `S`, with `Θ`
injective on convex pieces and `Θ(S)` over the shifted U-turn, the pairs `(u, x) ∈ S × X` with
`F' u = y x` have dimension `≤ β - (dim E - K)`. -/
theorem eventually_dimLE_comp (Ξ : Chart E N d) {K : ℤ} (Γ : UTurn E K) {X : Set V} {β : ℤ}
    (hX : DimLE X β) {y : V → Fin d → ℝ} (hy : PieceAff y X) (U : Type*) [AddCommGroup U]
    [Module ℝ U] :
    ∀ᶠ v in genericFilter E, ∀ (S : Set U) (F' : U → Fin d → ℝ) (Θ : U → E × N),
      PieceInjOn Θ S → (∀ u ∈ S, Θ u ∈ Ξ.dom ∧ F' u = Ξ.Ξ (Θ u) ∧ Γ.Over v (Θ u).1) →
      DimLE {z : U × V | z.1 ∈ S ∧ z.2 ∈ X ∧ F' z.1 = y z.2} (β - (finrank ℝ E - K)) := by
  filter_upwards [eventually_dimLE_over Ξ Γ hX hy] with v hv
  rintro S F' Θ ⟨m, B, f, hB, hf, hSB, hΘ⟩ hS
  refine DimLE.of_mapsTo_pieces (fun l => B l ×ˢ (univ : Set V))
    (fun l => (f l).prodMap (AffineMap.id ℝ V)) (fun z => (Θ z.1, z.2))
    (fun l => (hB l).prod convex_univ) ?_ ?_ ?_ ?_ hv
  · rintro l ⟨u, x⟩ ⟨hu, -⟩ ⟨u', x'⟩ ⟨hu', -⟩ h
    have h1 : f l u = f l u' := congrArg Prod.fst h
    have h2 : x = x' := congrArg Prod.snd h
    have := hf l hu hu' h1
    simp only at this h2
    rw [this, h2]
  · rintro ⟨u, x⟩ ⟨hu, -⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hSB hu)
    exact mem_iUnion.2 ⟨l, hl, mem_univ _⟩
  · rintro l ⟨u, x⟩ ⟨⟨hu, -⟩, hl, -⟩
    change (Θ u, x) = (f l u, x)
    rw [hΘ l ⟨hu, hl⟩]
  · rintro ⟨u, x⟩ ⟨hu, hx, hux⟩
    obtain ⟨h1, h2, h3⟩ := hS u hu
    exact ⟨h1, hx, h2 ▸ hux, h3⟩

end Over

/-! ### Part C: the bookkeeping, `GPRel` on `P = P_F ∪ P_S` -/

section Book

variable {M d p : ℕ} {ι : Type*}

/-- The extended background tuples: `a'` pairwise distinct points of `b_F` (map `F`) and `c`
pairwise distinct cell points (map `Z`), all with one common image. -/
def xSet (bF : Set (Fin p → ℝ)) (F : (Fin p → ℝ) → Fin d → ℝ) (C : ι → Set (Fin M → ℝ))
    (Z : (Fin M → ℝ) → Fin d → ℝ) (Wb : Set (Fin M → ℝ)) (a' : ℕ) {c : ℕ} (k : Fin c → ι) :
    Set ((Fin a' → Fin p → ℝ) × (Fin c → Fin M → ℝ)) :=
  {w | (∀ i, w.1 i ∈ bF) ∧ Function.Injective w.1 ∧ (∀ j, w.2 j ∈ C (k j) ∧ w.2 j ∈ Wb) ∧
    Function.Injective w.2 ∧ ∃ y, (∀ i, F (w.1 i) = y) ∧ ∀ j, Z (w.2 j) = y}

/-- One point of `S` (map `F'`) over an extended background tuple, with the same image. -/
def oneSet (S : Set (Fin p → ℝ)) (F' : (Fin p → ℝ) → Fin d → ℝ) (bF : Set (Fin p → ℝ))
    (F : (Fin p → ℝ) → Fin d → ℝ) (C : ι → Set (Fin M → ℝ)) (Z : (Fin M → ℝ) → Fin d → ℝ)
    (Wb : Set (Fin M → ℝ)) (a' : ℕ) {c : ℕ} (k : Fin c → ι) :
    Set ((Fin p → ℝ) × ((Fin a' → Fin p → ℝ) × (Fin c → Fin M → ℝ))) :=
  {z | z.1 ∈ S ∧ z.2 ∈ xSet bF F C Z Wb a' k ∧ (∀ i, F' z.1 = F (z.2.1 i)) ∧
    ∀ j, F' z.1 = Z (z.2.2 j)}

/-- Remove coordinate `i` and put it first. -/
def pull {X : Type*} [AddCommGroup X] [Module ℝ X] (a' : ℕ) (i : Fin (a' + 1)) :
    ((Fin (a' + 1) → Fin p → ℝ) × X) →ₗ[ℝ] (Fin p → ℝ) × ((Fin a' → Fin p → ℝ) × X) :=
  LinearMap.prod ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _))
    (LinearMap.prod ((LinearMap.funLeft ℝ (Fin p → ℝ) i.succAbove).comp (LinearMap.fst ℝ _ _))
      (LinearMap.snd ℝ _ _))

theorem pull_injective {X : Type*} [AddCommGroup X] [Module ℝ X] (a' : ℕ) (i : Fin (a' + 1)) :
    Function.Injective (pull (p := p) (X := X) a' i) := by
  rintro ⟨w, x⟩ ⟨w', x'⟩ h
  have h1 : w i = w' i := congrArg Prod.fst h
  have h2 : (fun l => w (i.succAbove l)) = fun l => w' (i.succAbove l) :=
    congrArg (fun z => z.2.1) h
  have h3 : x = x' := congrArg (fun z => z.2.2) h
  refine Prod.ext ?_ h3
  funext j
  rcases eq_or_ne j i with rfl | hj
  · exact h1
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h2 l

/-- **The bookkeeping of clause 3♭.** Let `b = P` be split into
`b ∖ S`, where `F' = F` on points of `b_F`, and `b ∩ S`, where `F'` is injective. If every
one-point set (one point of `b ∩ S` over an extended background tuple) has the `GPRel`
dimension, then `F'` is in general position relative to the background on `b`. -/
theorem gpRel_of_split {b bF S : Set (Fin p → ℝ)} {F F' : (Fin p → ℝ) → Fin d → ℝ}
    {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ} {Z : (Fin M → ℝ) → Fin d → ℝ}
    {Wb : Set (Fin M → ℝ)} (hrel : GPRel bF F C n Z Wb)
    (hb : ∀ u ∈ b, u ∉ S → u ∈ bF ∧ F' u = F u) (hinj : InjOn F' (b ∩ S))
    (hone : ∀ (a' c : ℕ) (k : Fin c → ι), 1 ≤ a' + c →
      DimLE (oneSet (b ∩ S) F' bF F C Z Wb a' k)
        (((a' : ℤ) + 1) * p + ∑ j, (n (k j) : ℤ) - ((a' : ℤ) + c) * d)) :
    GPRel b F' C n Z Wb := by
  intro a c k ha hac
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hbound : ((↑(a' + 1) : ℤ) * p + ∑ j, (n (k j) : ℤ) - (↑(a' + 1) + c - 1) * d) =
      (((a' : ℤ) + 1) * p + ∑ j, (n (k j) : ℤ) - ((a' : ℤ) + c) * d) := by
    push_cast
    ring
  rw [hbound]
  -- the points of `b ∩ S` among the `a' + 1` points
  set R := relMultiSet b F' C Z Wb (a' + 1) k
  have hR : R ⊆ relMultiSet bF F C Z Wb (a' + 1) k ∪
      ⋃ i ∈ (univ : Set (Fin (a' + 1))), {w | w ∈ R ∧ w.1 i ∈ S} := by
    intro w hw
    by_cases hS : ∃ i, w.1 i ∈ S
    · obtain ⟨i, hi⟩ := hS
      exact Or.inr (mem_biUnion (mem_univ i) ⟨hw, hi⟩)
    · push Not at hS
      obtain ⟨hb', hinj', hc, hinj2, hFF, hFZ⟩ := hw
      have hF : ∀ i, w.1 i ∈ bF ∧ F' (w.1 i) = F (w.1 i) := fun i => hb _ (hb' i) (hS i)
      refine Or.inl ⟨fun i => (hF i).1, hinj', hc, hinj2, fun i i' => ?_, fun i j => ?_⟩
      · rw [← (hF i).2, ← (hF i').2]
        exact hFF i i'
      · rw [← (hF i).2]
        exact hFZ i j
  refine ((hrel (a' + 1) c k ha hac).mono le_rfl ?_ |>.union
    (DimLE.biUnion finite_univ fun i _ => ?_)).mono hR le_rfl
  · rw [hbound]
  -- one point of `b ∩ S`: pull it to the front
  refine DimLE.of_mapsTo_injOn (C := univ) convex_univ (pull (p := p)
    (X := Fin c → Fin M → ℝ) a' i).toAffineMap
    (fun x _ y _ h => pull_injective a' i h) (subset_univ _) ?_ (hone a' c k (by omega))
  rintro w ⟨⟨hb', hinj', hc, hinj2, hFF, hFZ⟩, hiS⟩
  have hother : ∀ l, w.1 (i.succAbove l) ∈ bF ∧ F' (w.1 (i.succAbove l)) = F (w.1 (i.succAbove l)) :=
    fun l => hb _ (hb' _) fun hl => Fin.succAbove_ne i l
      (hinj' (hinj ⟨hb' _, hl⟩ ⟨hb' i, hiS⟩ (hFF _ _)))
  refine ⟨⟨hb' i, hiS⟩, ⟨fun l => (hother l).1, hinj'.comp Fin.succAbove_right_injective, hc,
    hinj2, F' (w.1 i), fun l => ?_, fun j => (hFZ i j).symm⟩, fun l => ?_, fun j => hFZ i j⟩
  · change F (w.1 (i.succAbove l)) = F' (w.1 i)
    rw [← (hother l).2]
    exact hFF _ _
  · change F' (w.1 i) = F (w.1 (i.succAbove l))
    rw [← (hother l).2]
    exact hFF _ _

/-- The common image of an extended background tuple. -/
def yval (F : (Fin p → ℝ) → Fin d → ℝ) (Z : (Fin M → ℝ) → Fin d → ℝ) (a' c : ℕ)
    (w : (Fin a' → Fin p → ℝ) × (Fin c → Fin M → ℝ)) : Fin d → ℝ :=
  if h : 0 < a' then F (w.1 ⟨0, h⟩) else if h' : 0 < c then Z (w.2 ⟨0, h'⟩) else 0

theorem dimLE_of_isPolytopeLE {C : Set (Fin M → ℝ)} {m : ℕ} (hC : IsPolytopeLE C m) :
    DimLE C m :=
  dimLE_of_subset (subset_affineSpan ℝ C) (by rw [direction_affineSpan]; exact_mod_cast hC.2.2)

/-- **The extended background tuples have the background dimension** `β`, by `GPRel b_F F`,
`GPOn`, or the dimension of one cell or of `ℝ^p`. -/
theorem dimLE_xSet {bF : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ}
    {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ} {Z : (Fin M → ℝ) → Fin d → ℝ} {Wb : Set (Fin M → ℝ)}
    (hC : ∀ i, IsPolytopeLE (C i) (n i)) (hGP : GPOn C n Z Wb) (hrel : GPRel bF F C n Z Wb)
    (a' c : ℕ) (k : Fin c → ι) (hac : 1 ≤ a' + c) :
    DimLE (xSet bF F C Z Wb a' k)
      ((a' : ℤ) * p + ∑ j, (n (k j) : ℤ) - ((a' : ℤ) + c - 1) * d) := by
  rcases Nat.eq_zero_or_pos a' with rfl | ha
  · -- only cell points
    rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | hc
    · let f : (Fin 0 → Fin p → ℝ) × (Fin 1 → Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
        (LinearMap.proj 0).comp (LinearMap.snd ℝ _ _)
      refine DimLE.of_mapsTo_injOn (C := univ) convex_univ f.toAffineMap ?_ (subset_univ _)
        (T := C (k 0)) (fun w hw => (hw.2.2.1 0).1) ?_
      · rintro ⟨w, x⟩ - ⟨w', x'⟩ - h
        refine Prod.ext (Subsingleton.elim _ _) (funext fun j => ?_)
        rw [Fin.fin_one_eq_zero j]
        exact h
      · simpa using dimLE_of_isPolytopeLE (hC (k 0))
    · let f : (Fin 0 → Fin p → ℝ) × (Fin c → Fin M → ℝ) →ₗ[ℝ] (Fin c → Fin M → ℝ) :=
        LinearMap.snd ℝ _ _
      refine DimLE.of_mapsTo_injOn (C := univ) convex_univ f.toAffineMap ?_ (subset_univ _)
        (T := multiSet C Z Wb k) ?_ ((hGP c k hc).mono subset_rfl (by simp))
      · rintro ⟨w, x⟩ - ⟨w', x'⟩ - h
        exact Prod.ext (Subsingleton.elim _ _) h
      · rintro w ⟨-, -, hcell, hinj, y, -, hy⟩
        exact ⟨hcell, hinj, fun j l => (hy j).trans (hy l).symm⟩
  · rcases (show (a' = 1 ∧ c = 0) ∨ 2 ≤ a' + c by omega) with ⟨rfl, rfl⟩ | h2
    · refine dimLE_of_subset (P := ⊤) (subset_univ _) ?_
      rw [AffineSubspace.direction_top, finrank_top]
      simp [Module.finrank_pi_fintype]
    · refine (hrel a' c k ha h2).mono ?_ le_rfl
      rintro w ⟨hb, hinj, hcell, hinj2, y, hy, hz⟩
      exact ⟨hb, hinj, hcell, hinj2, fun i i' => (hy i).trans (hy i').symm,
        fun i j => (hy i).trans (hz j).symm⟩

/-- The common image is piecewise affine on the extended background tuples. -/
theorem pieceAff_yval {bF : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ}
    {C : ι → Set (Fin M → ℝ)} {Z : (Fin M → ℝ) → Fin d → ℝ} {Wb : Set (Fin M → ℝ)}
    (hF : TauCeti.IsPiecewiseAffineOn F bF) (hZ : ∀ i, TauCeti.IsPiecewiseAffineOn Z (C i))
    (a' c : ℕ) (k : Fin c → ι) : PieceAff (yval F Z a' c) (xSet bF F C Z Wb a' k) := by
  rcases Nat.eq_zero_or_pos a' with rfl | ha
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · refine ⟨1, fun _ => univ, fun _ => AffineMap.const ℝ _ 0, fun _ _ => mem_iUnion.2 ⟨0, trivial⟩,
        fun _ w _ => ?_⟩
      simp [yval]
    obtain ⟨m, Cl, Al, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 (hZ (k ⟨0, hc⟩))
    refine ⟨m, fun l => {w | w.2 ⟨0, hc⟩ ∈ Cl l}, fun l => (Al l).toAffineMap.comp
      ((LinearMap.proj ⟨0, hc⟩).comp (LinearMap.snd ℝ _ _)).toAffineMap, ?_, fun l w hw => ?_⟩
    · intro w hw
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov (hw.2.2.1 ⟨0, hc⟩).1)
      exact mem_iUnion.2 ⟨l, hl⟩
    · have : yval F Z 0 c w = Z (w.2 ⟨0, hc⟩) := by simp [yval, hc]
      rw [this]
      exact heq l ⟨(hw.1.2.2.1 ⟨0, hc⟩).1, hw.2⟩
  · obtain ⟨m, Cl, Al, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hF
    refine ⟨m, fun l => {w | w.1 ⟨0, ha⟩ ∈ Cl l}, fun l => (Al l).toAffineMap.comp
      ((LinearMap.proj ⟨0, ha⟩).comp (LinearMap.fst ℝ _ _)).toAffineMap, ?_, fun l w hw => ?_⟩
    · intro w hw
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hcov (hw.1 ⟨0, ha⟩))
      exact mem_iUnion.2 ⟨l, hl⟩
    · have : yval F Z a' c w = F (w.1 ⟨0, ha⟩) := by simp [yval, ha]
      rw [this]
      exact heq l ⟨hw.1.1 ⟨0, ha⟩, hw.2⟩

theorem oneSet_subset {S : Set (Fin p → ℝ)} {F' : (Fin p → ℝ) → Fin d → ℝ}
    {bF : Set (Fin p → ℝ)} {F : (Fin p → ℝ) → Fin d → ℝ} {C : ι → Set (Fin M → ℝ)}
    {Z : (Fin M → ℝ) → Fin d → ℝ} {Wb : Set (Fin M → ℝ)} (a' c : ℕ) (k : Fin c → ι)
    (hac : 1 ≤ a' + c) : oneSet S F' bF F C Z Wb a' k ⊆ {z | z.1 ∈ S ∧ z.2 ∈ xSet bF F C Z Wb a' k ∧
      F' z.1 = yval F Z a' c z.2} := by
  rintro z ⟨hS, hx, hF, hZ⟩
  refine ⟨hS, hx, ?_⟩
  unfold yval
  split_ifs with h h'
  · exact hF _
  · exact hZ _
  · omega

end Book

/-! ### Part D: all tuple types at once -/

section Main

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- Generic points are residual: the complement of finitely many proper affine subspaces is open
and dense. So countably many generic conditions hold together on a dense set. -/
theorem residual_le_genericFilter : residual E ≤ genericFilter E := by
  intro S hS
  obtain ⟨n, Q, hQ, hQS⟩ := mem_genericFilter.1 hS
  refine mem_of_superset (residual_of_dense_open (s := ⋂ i, ((Q i : Set E))ᶜ) ?_ ?_)
    fun a ha => hQS a fun i => mem_iInter.1 ha i
  · exact isOpen_iInter_of_finite fun i =>
      (AffineSubspace.isClosed_of_finiteDimensional (Q i)).isOpen_compl
  · refine dense_iff_inter_open.2 fun O hO hne => ?_
    obtain ⟨a, haO, ha⟩ := genericFilter.exists_mem hO hne
      (P := fun a => ∀ i, a ∉ Q i) (mem_genericFilter.2 ⟨n, Q, hQ, fun a ha => ha⟩)
    exact ⟨a, haO, mem_iInter.2 ha⟩

variable {M d p : ℕ} {ι : Type*} [Finite ι]

/-- **Clause 3♭, abstract form.** Fix the chart `Ξ` (base `E = ℝ^q` × fibre `N`, affine
and injective on convex pieces), the U-turn `Γ` of dimension `K = q - (d - p)` (translated and
sheared pieces), and the background (`GPOn`, `GPRel b_F F`, `Z` PL on its cells, `F` PL on
`b_F`). For a residual set of shifts `v`, the following holds. Let `b` be split by `S`:
* off `S`, the points of `b` lie in `b_F` and `F' = F`;
* on `b ∩ S`, `F'` is injective, `F' = Ξ ∘ Θ` with `Θ` affine and injective on convex pieces, and
  `Θ` lands in the chart domain over the U-turn shifted by `v`.

Then `F'` is in general position relative to the background on `b`. -/
theorem eventually_gpRel (Ξ : Chart E N d) {K : ℤ} (Γ : UTurn E K)
    (hK : (finrank ℝ E : ℤ) - K = d - p) {bF : Set (Fin p → ℝ)}
    {F : (Fin p → ℝ) → Fin d → ℝ} (hF : TauCeti.IsPiecewiseAffineOn F bF)
    {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ} {Z : (Fin M → ℝ) → Fin d → ℝ}
    {Wb : Set (Fin M → ℝ)} (hC : ∀ i, IsPolytopeLE (C i) (n i))
    (hZ : ∀ i, TauCeti.IsPiecewiseAffineOn Z (C i)) (hGP : GPOn C n Z Wb)
    (hrel : GPRel bF F C n Z Wb) :
    ∀ᶠ v in residual E, ∀ (b S : Set (Fin p → ℝ)) (F' : (Fin p → ℝ) → Fin d → ℝ)
      (Θ : (Fin p → ℝ) → E × N), (∀ u ∈ b, u ∉ S → u ∈ bF ∧ F' u = F u) →
      InjOn F' (b ∩ S) → PieceInjOn Θ (b ∩ S) →
      (∀ u ∈ b ∩ S, Θ u ∈ Ξ.dom ∧ F' u = Ξ.Ξ (Θ u) ∧ Γ.Over v (Θ u).1) →
      GPRel b F' C n Z Wb := by
  -- one tuple type at a time
  have htype : ∀ τ : Σ a' c : ℕ, Fin c → ι, ∀ᶠ v in residual E,
      ∀ (S' : Set (Fin p → ℝ)) (F' : (Fin p → ℝ) → Fin d → ℝ) (Θ : (Fin p → ℝ) → E × N),
      PieceInjOn Θ S' → (∀ u ∈ S', Θ u ∈ Ξ.dom ∧ F' u = Ξ.Ξ (Θ u) ∧ Γ.Over v (Θ u).1) →
      1 ≤ τ.1 + τ.2.1 → DimLE (oneSet S' F' bF F C Z Wb τ.1 τ.2.2)
        (((τ.1 : ℤ) + 1) * p + ∑ j, (n (τ.2.2 j) : ℤ) - ((τ.1 : ℤ) + τ.2.1) * d) := by
    rintro ⟨a', c, k⟩
    by_cases hac : 1 ≤ a' + c
    · refine residual_le_genericFilter (E := E) ?_
      filter_upwards [eventually_dimLE_comp Ξ Γ (dimLE_xSet hC hGP hrel a' c k hac)
        (pieceAff_yval (Wb := Wb) hF hZ a' c k) (Fin p → ℝ)] with v hv S' F' Θ hΘ hS' _
      refine (hv S' F' Θ hΘ hS').mono (oneSet_subset a' c k hac) (le_of_eq ?_)
      rw [hK]
      ring
    · exact Filter.Eventually.of_forall fun _ _ _ _ _ _ h => absurd h hac
  filter_upwards [eventually_countable_forall.2 htype] with v hv b S F' Θ hb hinj hΘ hS
  exact gpRel_of_split hrel hb hinj fun a' c k hac => hv ⟨a', c, k⟩ (b ∩ S) F' Θ hΘ hS hac

/-- The shifts of `eventually_gpRel` are dense: one can be found in any nonempty open set (for
instance a small ball around `0`), together with any further generic conditions. -/
theorem exists_mem_of_eventually_residual {O : Set E} (hO : IsOpen O) (hne : O.Nonempty)
    {P : E → Prop} (hP : ∀ᶠ v in residual E, P v) : ∃ v ∈ O, P v := by
  obtain ⟨v, hv⟩ := (dense_of_mem_residual hP).inter_open_nonempty O hO hne
  exact ⟨v, hv.1, hv.2⟩

end Main

end Clause3

end AdmissiblePrescribable
