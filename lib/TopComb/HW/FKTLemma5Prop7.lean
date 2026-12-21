module

public import TopComb.HW.FKTLemma5BC
public import TopComb.HW.FKTSliceV
public import TopComb.HW.FKTWeberDisj

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 5 in the situation of Prop. 7 (W4)

`eventually_weberLemma5_collar` (`HW/FKTLemma5BC.lean`) gives a)–f) of Weber's Lemma 5
(`WeberLemma5Props`) and `WeberLemma5Extra` for the collar ball `J = E ∪ κ ((Δ * B) × [0, η])`
from its data. This file provides the data in the situation of Weber's Prop. 7
(`WeberProp7Stmt`: `f` affine on a subdivision `L₁` of `K` with Weber's invariant, injective on the
faces `S` of `L`, `σ ∉ S` new and maximal, `τ ∈ S` the first face that does not meet `σ` cleanly):

* `notMem_facet_of_double`: a double point of `(σ, τ)` off `f(σ ∩ τ)` misses the images of the
  facets of `σ` and `τ` (the double points lie in the open faces, `mem_openFace_of_double`);
* `TubeFrame.joinSet_base_ball_of_link`: `Δ * A` is a PL ball for a PL ball `A` of any dimension
  in the link sphere;
* `eventually_weberLemma5_prop7`: **Weber's Lemma 5 in the situation of Prop. 7**: for all small
  `δ`, given general position (i) (`X` of dimension `≤ k`, `Y` of dimension `≤ k - 1`; that `X`
  is a compact polyhedron is proved), there are `J`, `J'`, `B` with `WeberLemma5Props` and
  `WeberLemma5Extra`. The
  hypothesis that `X` misses the images of the facets of `σ` and `τ` and the
  hypothesis on `Y` of `exists_weberTraces` are proved here (`notMem_facet_of_double`). For the
  faces `Tⱼ` disjoint from `σ` (d)), `f(Tⱼ) ∩ f(τ)` is asked to lie in `f(∂τ)` up to a set of
  dimension `≤ dim Tⱼ + dim τ - d` (general position of `f`), which the trace `C₁` misses;
* `exists_tgp_of_mem`: that hypothesis holds for the faces `Tⱼ ∈ S`;
* `weber_lemma6_prop7`: Weber's Lemma 6 (`weber_lemma6_of_subdiv`) with Lemma 5 discharged, in
  Weber's range `3n + 3 ≤ 2d` with `0 ≤ k ≤ p + q - r - d` (the other dimension bounds follow;
  for `k = 0`, `Y = ∅` and the link traces are points).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology Metric Geometry
open scoped Finset

namespace TopComb.HW

variable {N d : ℕ}

/-- Closed faces are monotone in their vertex sets. -/
theorem face_subset_face_of_subset {σ τ : Finset (Fin (N + 1))} (h : σ ⊆ τ) : face σ ⊆ face τ :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

/-- A property of all `δ ∈ (0, δ₀]` holds for all small `δ > 0`. -/
theorem eventually_of_forall_le {P : ℝ → Prop} (h : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → P δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ using h δ hδ.1 hδ.2

/-- **Double points of `(σ, τ)` off `f(σ ∩ τ)` miss the images of the facets** in the situation
of Prop. 7: they come from points of the open faces (`mem_openFace_of_double`), and `f` is
injective on `σ` and on `τ`. -/
theorem notMem_facet_of_double {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ τ : Finset (Fin (N + 1))} (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    (hτS : τ ∈ S) (hfirst : ∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ') {z : Fin d → ℝ}
    (hzσ : z ∈ f '' face σ) (hzτ : z ∈ f '' face τ) (hzρ : z ∉ f '' face (σ ∩ τ)) :
    (∀ i ∈ σ, z ∉ f '' face (σ.erase i)) ∧ (∀ i ∈ τ, z ∉ f '' face (τ.erase i)) := by
  obtain ⟨x, hx, rfl⟩ := hzσ
  obtain ⟨y, hy, hyx⟩ := hzτ
  have hτK : τ ∈ K.faces := hSK hτS
  have hne : x ≠ y := by
    rintro rfl
    exact hzρ ⟨x, (face_inter σ τ).symm ▸ ⟨hx, hy⟩, rfl⟩
  obtain ⟨hxo, hyo, -⟩ :=
    mem_openFace_of_double hSK hσK hσS hlow hdown hmono hf hfS hτS hfirst hx hy hyx.symm hne
  refine ⟨fun i hi ⟨w, hw, hwx⟩ => ?_, fun i hi ⟨w, hw, hwy⟩ => ?_⟩
  · have hw' : w ∈ face σ := ⟨hw.1, hw.2.trans (Finset.erase_subset i σ)⟩
    have hwx' : w = x := hf.2.1 σ hσK hw' hx hwx
    rw [hwx'] at hw
    exact Finset.notMem_erase i σ (hw.2 (by rw [hxo.2]; exact hi))
  · have hw' : w ∈ face τ := ⟨hw.1, hw.2.trans (Finset.erase_subset i τ)⟩
    have hwy' : w = y := hf.2.1 τ hτK hw' hy (hwy.trans hyx.symm)
    rw [hwy'] at hw
    exact Finset.notMem_erase i τ (hw.2 (by rw [hyo.2]; exact hi))

/-- The far condition on a face `T` of `K` gives `1 < G (f x)` on `face T` when `b ∉ face T`. -/
theorem one_lt_of_farCond {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {T : Finset (Fin (N + 1))}
    (hT : T ∈ K.faces) {b : Fin (N + 1) → ℝ} (hb : b ∉ face T) {G : (Fin d → ℝ) → ℝ}
    (hfar : FarCond L₁ f (face T) b G) {x : Fin (N + 1) → ℝ} (hx : x ∈ face T) :
    1 < G (f x) := by
  have hxL : x ∈ L₁.space := hL₁.space_eq ▸ face_subset_space hT hx
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxL
  have hsT := hL₁.isSubOf T hT s hs ⟨x, hxs, hx⟩
  exact hfar s hs (fun hbs => hb (hsT hbs)) x (intrinsicInterior_subset hxs) hx

/-- The barycentre of `γ` (top-dimensional in `ρ`) is not in a face `T` with `ρ ⊄ T`. -/
theorem bary_notMem_face {ρ : Finset (Fin (N + 1))} {γ : Finset (Fin (N + 1) → ℝ)}
    (hγne : γ.Nonempty) (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ)
    (hspan : face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ))) {T : Finset (Fin (N + 1))}
    (hρT : ¬ ρ ⊆ T) : bary γ ∉ face T := by
  intro hb
  obtain ⟨i, hiρ, hiT⟩ := Finset.not_subset.1 hρT
  exact hiT (hb.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (bary_ne_zero_iff hγne hγρ hspan i).2 hiρ⟩))

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}

/-- **`Δ * A` is a PL ball for a PL `q`-ball `A` in the link sphere**, of dimension
`#ι - 1 + q`, with boundary `Δ * ∂A` (`joinSet_base_ball` for balls of any dimension). -/
theorem joinSet_base_ball_of_link {m₀ : ℕ} (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) {q : ℕ} {A : Set (Fin d → ℝ)} (hA : IsPLBallE q A) (hAS : A ⊆ Φ.link δ) :
    IsPLBallE (Fintype.card ι - 1 + q) (joinSet (Φ.base lam) A) ∧
      plBoundary (Fintype.card ι - 1 + q) (joinSet (Φ.base lam) A) =
        joinSet (Φ.base lam) (plBoundary q A) := by
  have hpos := Fintype.card_pos (α := ι)
  rcases (by omega : Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι) with h1 | h2
  · have hΔ := Φ.base_eq_empty h1 lam
    rw [hΔ, joinSet_empty_left, joinSet_empty_left, h1, Nat.sub_self, zero_add]
    exact ⟨hA, rfl⟩
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 2 := ⟨Fintype.card ι - 2, by omega⟩
    have hΔs := Φ.isPLSphere_base hk hlam
    have hinj := Φ.isJoinInj_base (lam := lam) hδ hAS
    rw [show Fintype.card ι - 1 + q = k + q + 1 by omega]
    exact ⟨IsPLSphere.joinInt_ball hΔs hA hinj, plBoundary_joinSet_sphere hΔs hA hinj⟩

end TubeFrame

section Collar

variable {Q L : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
  {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}

/-- **The slab of the collar lies in the shell** when the collar agrees as a map of sets with
the projective collar of the gauge `G` about `c` on `∂N × [-1, 1]`. -/
theorem shell_of_projR {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar Q {z | G z = 1} κ ρ' g) (hG : IsGaugeAt c G) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1)
    (hκ : κ '' ({z | G z = 1} ×ˢ Icc (-1 : ℝ) 1) =
      ProjCollar.projR c θ '' ({z | G z = 1} ×ˢ Icc (-1 : ℝ) 1))
    {x : Fin d → ℝ} (hxQ : x ∈ Q) (h1 : -1 ≤ g x) (h2 : g x ≤ 1) :
    (1 + θ)⁻¹ ≤ G x ∧ G x ≤ (1 - θ)⁻¹ := by
  obtain ⟨hm, he⟩ := hc.κρ x hxQ h1 h2
  have hx : x ∈ κ '' ({z | G z = 1} ×ˢ Icc (-1 : ℝ) 1) := ⟨ρ' x, hm, he⟩
  rw [hκ] at hx
  obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ := hx
  have hpos : 0 < 1 - θ * s := by nlinarith [hs.1, hs.2]
  rw [ProjCollar.gauge_projR (fun y t ht => hG.hom y t ht) hy hpos]
  exact ⟨inv_anti₀ hpos (by nlinarith [hs.1, hs.2]), inv_anti₀ (by linarith)
    (by nlinarith [hs.1, hs.2])⟩

/-- **A set that is a product in the collar contains the base of each of its collar points.** -/
theorem mem_of_product {G : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar Q {z | G z = 1} κ ρ' g) {W : Set (Fin d → ℝ)} {a b : ℝ}
    (hW : κ '' ((W ∩ {z | G z = 1}) ×ˢ Icc (-1 : ℝ) 1) = W ∩ {z | a ≤ G z ∧ G z ≤ b})
    {y : Fin d → ℝ} (hy : G y = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hsh : a ≤ G (κ (y, t)))
    (hsh' : G (κ (y, t)) ≤ b) (hyt : κ (y, t) ∈ W) : y ∈ W := by
  have hm : κ (y, t) ∈ W ∩ {z | a ≤ G z ∧ G z ≤ b} := ⟨hyt, hsh, hsh'⟩
  rw [← hW] at hm
  obtain ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩ := hm
  have h1 := hc.ρκ (y', t') ⟨hy'.2, ht'⟩
  rw [he, hc.ρκ (y, t) ⟨hy, ht⟩] at h1
  rw [Prod.mk.injEq] at h1
  rw [h1.1]
  exact hy'.1

end Collar

section Weber

variable {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
  {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ τ : Finset (Fin (N + 1))}
  {γ : Finset (Fin (N + 1) → ℝ)}

/-- **Weber's Lemma 5 in the situation of Prop. 7** ([We67, §6]; with the collar ball,
the collapsible traces `C_σ`, `C_τ` of the link double set, Weber's slice in b), and the
hypothesis on the facets proved here). Let `f` be affine on
a subdivision `L₁` of `K` with Weber's invariant, in the situation of Prop. 7 (`WeberProp7Stmt`:
`f` injective on the faces `S` of `L`, `σ ∉ S` new, `τ ∈ S` the first face in the order `rank`
that does not meet `σ` cleanly), `σ` maximal in `K`, `γ ∈ L₁` top-dimensional in `ρ = σ ∩ τ`, `Φ`
a frame of `f(γ)`, `0 < λ < 1 - θ`, and `Tⱼ` faces disjoint from `σ` such that `f(Tⱼ) ∩ f(τ)`
lies in the images of the facets of `τ` up to a set `Zⱼ` of dimension `≤ dim Tⱼ + dim τ - d`
(general position of `f`; the trace `C₁` misses `Zⱼ`), in the dimension range below. For all
small `δ`, if the double set `X = f(B₂ᵖ) ∩ f(τ₂)` (a compact polyhedron) has dimension `≤ k` and
the link double set `Y = f(Λ_σ) ∩ f(Λ_τ)` has dimension `≤ k - 1` (general position (i)), there
are `J`, `J'`, `B` with a)–f) of Lemma 5 (`WeberLemma5Props`, d) for the
`Tⱼ`) and `WeberLemma5Extra`. Here `0 ≤ k`; for `k = 0` the link double set `Y` is empty and the
link traces `C_σ`, `C_τ` are points (`exists_weberTraces`). -/
theorem eventually_weberLemma5_prop7 (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    {S : Set (Finset (Fin (N + 1)))} (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    (hfS : InjOn f (spaceOf S)) (hτS : τ ∈ S)
    (hfirst : ∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ') (hmax : ∀ T ∈ K.faces, σ ⊆ T → T = σ)
    (hστ : ¬ σ ⊆ τ) (hτσ : ¬ τ ⊆ σ) (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) (hcard : #γ = #(σ ∩ τ))
    {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) {mσ mτ : ℕ} (hmσ : #(σ \ (σ ∩ τ)) = mσ + 2)
    (hmτ : #(τ \ (σ ∩ τ)) = mτ + 2) {k : ℤ} (hk0 : 0 ≤ k) (hkσ : 2 * k ≤ mσ) (hkτ : 2 * k ≤ mτ)
    (hkm : 2 * k + 3 ≤ m) (hkd : 2 * k + 5 ≤ d) (hkσd : k + #σ + 2 ≤ d) (hkτd : k + #τ + 2 ≤ d)
    {r : ℕ} (T : Fin r → Finset (Fin (N + 1))) (hTK : ∀ j, T j ∈ K.faces)
    (hTσ : ∀ j, Disjoint σ (T j)) (hTd : ∀ j, k + #(T j) + 2 ≤ d)
    (hTd' : ∀ j, k + #(T j) + #(σ ∩ τ) ≤ d)
    (hTgp : ∀ j, ∃ Z : Set (Fin d → ℝ), DimLE Z ((#(T j) : ℤ) + #τ - 2 - d) ∧
      f '' face (T j) ∩ f '' face τ ⊆ (⋃ i ∈ τ, f '' face (τ.erase i)) ∪ Z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      DimLE (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
        f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) k →
      DimLE (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ})
        (k - 1) →
      ∃ J J' B : Set (Fin d → ℝ), WeberLemma5Props Φ lam δ f (bary γ) σ τ T J J' B ∧
        WeberLemma5Extra K f σ τ Φ lam δ (bary γ) J J' B := by
  classical
  choose Zt hZt hZtsub using hTgp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 0 < n := by omega
  set ρ := σ ∩ τ with hρdef
  have hτK : τ ∈ K.faces := hSK hτS
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hρne : ρ.Nonempty := by
    rw [← Finset.card_pos, ← hcard]; exact Finset.card_pos.2 hγne
  have hσne : σ.Nonempty := hρne.mono Finset.inter_subset_left
  have hρσ : ρ ⊆ σ := Finset.inter_subset_left
  have hρτ : ρ ⊆ τ := Finset.inter_subset_right
  have hρK : ρ ∈ K.faces := K.down_closed σ hσK ρ hρσ hρne
  have hcσ : #σ = mσ + 2 + #ρ := by rw [← hmσ, Finset.card_sdiff_add_card_eq_card hρσ]
  have hcτ : #τ = mτ + 2 + #ρ := by rw [← hmτ, Finset.card_sdiff_add_card_eq_card hρτ]
  have hρ1 : 1 ≤ #ρ := Finset.card_pos.2 hρne
  have hspan := face_subset_affineSpan (L₁.indep hγ) hγne hγρ hcard
  have hθ1 : θ < 1 := by linarith
  have hlam1 : lam < 1 := by linarith
  set Bt : ℝ := (1 - θ)⁻¹ with hBt
  have hB1 : 1 < Bt := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < Bt := by linarith
  have hθ' : (1 + θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlamB : lam * Bt < 1 := by
    rw [hBt, ← div_eq_mul_inv, div_lt_one (by linarith)]; exact hlamθ
  have hγσ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face σ :=
    fun x hx => face_subset_face_of_subset hρσ (hγρ hx)
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => face_subset_face_of_subset hρτ (hγρ hx)
  have hfpl : ∀ U ∈ K.faces, TauCeti.IsPiecewiseAffineOn f (face U) := fun U hU =>
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hU)
  have hcont : ContinuousOn f L₁.space := hfL.continuousOn hL₁.finite
  have hfc : ∀ U ∈ K.faces, IsCompact (f '' face U) := fun U hU =>
    (isCompact_face U).image_of_continuousOn
      (hcont.mono (hL₁.space_eq ▸ face_subset_space hU))
  -- the faces of `σ`, `τ` and their facets
  have hfacK : ∀ V ∈ K.faces, 2 ≤ #V → ∀ i ∈ V, V.erase i ∈ K.faces := fun V hV h2 i hi =>
    K.down_closed V hV _ (Finset.erase_subset i V)
      (by rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega)
  have hσK' : ∀ i ∈ σ, σ.erase i ∈ K.faces := hfacK σ hσK (by omega)
  have hτK' : ∀ i ∈ τ, τ.erase i ∈ K.faces := hfacK τ hτK (by omega)
  set F : Finset (Finset (Fin (N + 1))) := insert σ (σ.image σ.erase ∪ τ.image τ.erase)
    with hF
  have hσF : σ ∈ F := Finset.mem_insert_self _ _
  have hσF' : ∀ i ∈ σ, σ.erase i ∈ F := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  have hτF' : ∀ i ∈ τ, τ.erase i ∈ F := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  have hFK : ∀ U ∈ F, U ∈ K.faces ∧ (U ⊆ σ ∨ U ⊆ τ) := by
    intro U hU
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨hσK, Or.inl subset_rfl⟩
    rcases Finset.mem_union.1 hU with hU | hU
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨hσK' i hi, Or.inl (Finset.erase_subset i σ)⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨hτK' i hi, Or.inr (Finset.erase_subset i τ)⟩
  have hFinj : ∀ U ∈ F, ∀ x ∈ face U, ∀ y ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)),
      f x = f y → x = y := by
    intro U hU x hx y hy hxy
    rcases (hFK U hU).2 with h | h
    · exact hf.2.1 σ hσK (face_subset_face_of_subset h hx) (hγσ hy) hxy
    · exact hf.2.1 τ hτK (face_subset_face_of_subset h hx) (hγτ hy) hxy
  have hσρ : ∀ i ∈ σ \ ρ, σ.erase i ∩ τ = ρ := by
    intro i hi
    ext j
    simp only [Finset.mem_inter, Finset.mem_erase, hρdef]
    constructor
    · rintro ⟨⟨-, hj⟩, hjτ⟩; exact ⟨hj, hjτ⟩
    · rintro ⟨hj, hjτ⟩
      refine ⟨⟨fun hji => ?_, hj⟩, hjτ⟩
      subst hji
      exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_inter.2 ⟨hj, hjτ⟩)
  -- the conditions on `δ`
  have e1 := eventually_of_forall_le (exists_weberTraces hL₁ hfL hf hσK hτK hρK hγ hγρ hcard Φ
    hlam0 hθ0 hlamθ hmσ hmτ (r := 0) ![] (fun j => j.elim0) (fun j => j.elim0))
  have e2 := eventually_of_forall_le (exists_sliceV_weber hL₁ hfL hf hτK hρK hρτ hγ hγρ hcard Φ
    hlam0 hθ0 hlamθ hmτ)
  have e3 := eventually_of_forall_le (exists_linkBall_weber hL₁ hfL hf hσK hρK hρσ hγ hγρ hcard
    Φ hlam0 hlam1 hmσ)
  have e4 := eventually_of_forall_le (exists_linkBall_weber hL₁ hfL hf hτK hρK hρτ hγ hγρ hcard
    Φ hlam0 hlam1 hmτ)
  have e5 := eventually_of_forall_le (exists_weberTubeForm hL₁ hfL hf hσK hτK hγ hγρ Φ hlam0
    hlam1)
  have e6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ σ \ ρ,
      WeberTubeForm K f (σ.erase i) τ Φ lam δ (bary γ) := by
    refine (Filter.eventually_all_finset _).2 fun i hi => eventually_of_forall_le ?_
    exact exists_weberTubeForm hL₁ hfL hf (hσK' i (Finset.mem_sdiff.1 hi).1) hτK hγ
      (by rw [hσρ i hi]; exact hγρ) Φ hlam0 hlam1
  have e7 := eventually_weberCollar hL₁.finite hfL (X := fun U : F => face U.1)
    (fun U => hL₁.isSubOf _ (hFK _ U.2).1)
    (fun U => hL₁.space_eq ▸ face_subset_space (hFK _ U.2).1)
    (fun U => (isCompact_face _).isClosed) hγ Φ (fun U => hFinj _ U.2) hlam0 hθ0 hθ1 hlamθ
  have e8 := eventually_of_forall_le (exists_tube_far hL₁.finite hfL
    (hL₁.space_eq ▸ face_subset_space hρK) (isCompact_face ρ).isClosed hγ Φ
    (fun x hx y hy h => hf.2.1 ρ hρK hx (hγρ hy) h) hlam0 hlam1)
  have e9 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ U ∈ F, FarCond L₁ f (face U) (bary γ) (Φ.gauge lam δ) :=
    (Filter.eventually_all_finset F).2 fun U hU => eventually_of_forall_le
      (exists_tube_far hL₁.finite hfL (hL₁.space_eq ▸ face_subset_space (hFK U hU).1)
        (isCompact_face U).isClosed hγ Φ (hFinj U hU) hlam0 hlam1)
  have e10 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j,
      FarCond L₁ f (face (T j)) (bary γ) (Φ.gauge (lam * Bt) (δ * Bt)) := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨δ₀, hδ₀, h⟩ := exists_tube_far hL₁.finite hfL
      (hL₁.space_eq ▸ face_subset_space (hTK j)) (isCompact_face (T j)).isClosed hγ Φ
      (fun x hx y hy hxy => (Set.disjoint_left.1 (hf.2.2 σ hσK _ (hTK j) (hTσ j))
        ⟨y, hγσ hy, rfl⟩ ⟨x, hx, hxy⟩).elim) (mul_pos hlam0 hB0) hlamB
    exact eventually_of_forall_le ⟨δ₀ / Bt, div_pos hδ₀ hB0, fun δ hδ hle =>
      h _ (mul_pos hδ hB0) (by rwa [le_div_iff₀ hB0] at hle)⟩
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, self_mem_nhdsWithin] with δ h1 h2 h3
    h4 h5 h6 h7 h8 h9 h10 hδ0
  intro hXk hYk
  have hδ0 : 0 < δ := hδ0
  set G := Φ.gauge lam δ with hGdef
  set Lv := {z | G z = 1} with hLv
  set Λσ := f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} with hΛσ
  set Λτ := f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} with hΛτ
  set τ₂ := f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
    (fun x => G (f x)) with hτ₂
  set Xd := f '' (face σ ∩ {x | 1 ≤ G (f x)}) ∩ τ₂ with hXd
  have hGat : IsGaugeAt (f (bary γ)) G := by rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ0
  have hpl := Φ.isPiecewiseAffineOn_gauge lam δ univ
  have hLp : IsCompactPolyhedron Lv := hGat.isCompactPolyhedron_level hpl 1
  -- the double set is a compact polyhedron: `f(σ) ∩ {G ≥ 1}` and `f(τ₂) = Vτ ∩ {G ≥ 1}`
  have hXp : IsCompactPolyhedron Xd := by
    obtain ⟨Vτ, -, hVτb, -, -, hVτG, -⟩ := h2
    have hσp : IsCompactPolyhedron (f '' face σ) := isCompactPolyhedron_image_of_isSubOf
      hL₁.finite hfL (hL₁.isSubOf σ hσK) (hL₁.space_eq ▸ face_subset_space hσK)
    have he : f '' (face σ ∩ {x | 1 ≤ G (f x)}) = f '' face σ ∩ {z | 1 ≤ G z} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, hz⟩, rfl⟩
    rw [hXd, he, ← hVτG]
    exact (isCompactPolyhedron_inter_le hσp (hpl.mono (subset_univ _)) 1).inter
      (isCompactPolyhedron_inter_le hVτb.isCompactPolyhedron' (hpl.mono (subset_univ _)) 1)
  have hG0 : ∀ z, 0 ≤ G z := fun z => by
    by_cases h : z = f (bary γ)
    · rw [h, hGat.apply_centre]
    · exact (hGat.pos_of_ne h).le
  have hSL : ∀ z ∈ Φ.link δ, z ∈ Lv := fun z hz => Φ.gauge_of_mem_link hδ0 hz
  have hΛσS : Λσ ⊆ Φ.link δ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hΛτS : Λτ ⊆ Φ.link δ := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hΛσσ : Λσ ⊆ f '' face σ := image_mono fun x hx => hx.1
  have hΛττ : Λτ ⊆ f '' face τ := image_mono fun x hx => hx.1
  have hτ₂τ : τ₂ ⊆ f '' face τ := image_mono fun x hx => hx.1
  have hτ₂G : ∀ z ∈ τ₂, 1 ≤ G z := by rintro _ ⟨x, hx, rfl⟩; exact hx.2.1
  -- the double points miss the facets
  have hρS : f '' face ρ ∩ Φ.link δ = ∅ :=
    image_face_inter_link_eq_empty hL₁ hfL hγ Φ hδ0 hρK h8 hcard.ge
  have hτ₂ρ : Disjoint τ₂ (f '' face ρ) :=
    disjoint_image_outerSlice (hf.2.1 τ hτK) hρτ (hγρ (bary_mem hγne))
      (Λ := {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) (fun x hx => hx.2) hρS
  have hXfac : ∀ z ∈ Xd, (∀ i ∈ σ, z ∉ f '' face (σ.erase i)) ∧
      (∀ i ∈ τ, z ∉ f '' face (τ.erase i)) := by
    rintro z ⟨hz1, hz2⟩
    exact notMem_facet_of_double hSK hσK hσS hlow hdown hmono hf hfS hτS hfirst
      (image_mono inter_subset_left hz1) (hτ₂τ hz2)
      fun hzρ => Set.disjoint_left.1 hτ₂ρ hz2 hzρ
  have hYfac : ∀ z ∈ Λσ ∩ Λτ, (∀ i ∈ σ, z ∉ f '' face (σ.erase i)) ∧
      (∀ i ∈ τ, z ∉ f '' face (τ.erase i)) := by
    rintro z ⟨hz1, hz2⟩
    refine notMem_facet_of_double hSK hσK hσS hlow hdown hmono hf hfS hτS hfirst (hΛσσ hz1)
      (hΛττ hz2) fun hzρ => ?_
    exact (Set.eq_empty_iff_forall_notMem.1 hρS) z ⟨hzρ, hΛσS hz1⟩
  -- the cube `Q = closedBall 0 R`
  have hNc : IsCompact {z | 0 ≤ G z ∧ G z ≤ Bt} := (hGat.isCompactPolyhedron_Icc hpl 0 Bt).isCompact
  obtain ⟨r₁, hr₁⟩ := ((((hfc σ hσK).union (hfc τ hτK)).union hNc).union
    (isCompact_iUnion fun j => hfc _ (hTK j))).isBounded.subset_closedBall 0
  set R : ℝ := 5 * |r₁| + 3 with hR
  have hR0 : 0 < R := by positivity
  have hRr : r₁ ≤ R := by have := le_abs_self r₁; have := abs_nonneg r₁; linarith
  have hWR := hr₁.trans (closedBall_subset_closedBall hRr)
  have hσQ : f '' face σ ⊆ closedBall 0 R := fun z hz => hWR (Or.inl (Or.inl (Or.inl hz)))
  have hτQ : f '' face τ ⊆ closedBall 0 R := fun z hz => hWR (Or.inl (Or.inl (Or.inr hz)))
  have hQp : IsCompactPolyhedron (closedBall (0 : Fin d → ℝ) R) :=
    MW.PushOne.isCompactPolyhedron_closedBall hR0.le
  have hshQ : {z | (1 + θ)⁻¹ ≤ G z ∧ G z ≤ Bt} ⊆ closedBall 0 R := fun z hz =>
    hWR (Or.inl (Or.inr ⟨hG0 z, hz.2⟩))
  -- the collar
  obtain ⟨κ, ρ', g, hc, hκX, hκZ, hg0, hg1⟩ := h7 (closedBall 0 R) hQp hshQ
    (κ' := Fin 2) ![Lv, Λτ]
    (fun j => by fin_cases j; exacts [hLp, h4.1.isCompactPolyhedron'])
    (fun j => by fin_cases j; exacts [fun z hz => hz, fun z hz => hSL z (hΛτS hz)])
  have hκL : κ '' (Lv ×ˢ Icc (-1 : ℝ) 1) =
      ProjCollar.projR (f (bary γ)) θ '' (Lv ×ˢ Icc (-1 : ℝ) 1) := hκZ 0
  have hκτ : κ '' (Λτ ×ˢ Icc (-1 : ℝ) 1) =
      ProjCollar.projR (f (bary γ)) θ '' (Λτ ×ˢ Icc (-1 : ℝ) 1) := hκZ 1
  have hsh : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, -1 ≤ g x → g x ≤ 1 →
      (1 + θ)⁻¹ ≤ G x ∧ G x ≤ Bt := fun x hx h1 h2 =>
    shell_of_projR hc hGat hθ0 hθ1 hκL hx h1 h2
  have hLsh : ∀ z ∈ Lv, (1 + θ)⁻¹ ≤ G z ∧ G z ≤ Bt := fun z hz => by
    rw [show G z = 1 from hz]; exact ⟨hθ', hB1.le⟩
  have hκQ : ∀ y ∈ Lv, ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (y, t) ∈ closedBall (0 : Fin d → ℝ) R ∧ g (κ (y, t)) = t :=
    fun y hy t ht => ⟨hc.mapsTo ⟨hy, ht⟩, hc.gκ _ ⟨hy, ht⟩⟩
  have hprodF : ∀ U ∈ F, ∀ y ∈ Lv, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ f '' face U →
      y ∈ f '' face U := by
    intro U hU y hy t ht hyt
    obtain ⟨hQ', hg'⟩ := hκQ y hy t ht
    have hs := hsh _ hQ' (by rw [hg']; exact ht.1) (by rw [hg']; exact ht.2)
    exact mem_of_product hc (hκX ⟨U, hU⟩) hy ht hs.1 hs.2 hyt
  have hcylG : ∀ y ∈ Lv, ∀ t ∈ Icc (0 : ℝ) 1, G (κ (y, t)) ≤ Bt := by
    intro y hy t ht
    obtain ⟨hQ', hg'⟩ := hκQ y hy t ⟨by linarith [ht.1], ht.2⟩
    exact ((hg1 _ hQ').2.1 (by rw [hg']; exact ht.2))
  -- facets not containing `ρ` miss the shell
  have hfarsh : ∀ U ∈ F, ¬ ρ ⊆ U → ∀ z ∈ f '' face U, ¬ ((1 + θ)⁻¹ ≤ G z ∧ G z ≤ Bt) := by
    intro U hU hρU z hz hzs
    have hz' : z ∈ κ '' ((f '' face U ∩ Lv) ×ˢ Icc (-1 : ℝ) 1) := by
      rw [hκX ⟨U, hU⟩]; exact ⟨hz, hzs⟩
    obtain ⟨⟨y, t⟩, ⟨⟨⟨x, hx, rfl⟩, hyL⟩, -⟩, -⟩ := hz'
    exact (one_lt_of_farCond hL₁ (hFK U hU).1 (bary_notMem_face hγne hγρ hspan hρU)
      (h9 U hU) hx).ne' hyL
  -- the traces
  have hτ₂Q : τ₂ ⊆ closedBall 0 R := hτ₂τ.trans hτQ
  obtain ⟨Cσ, Cτ, C₁, C₂, C₃, ⟨hcolσ, hpσ, hkCσ, hYCσ, hCσΛ, hCσfac⟩,
      ⟨hcolτ, hpτ, hkCτ, hYCτ, hCτΛ, hCτfac⟩,
      ⟨hcol2, hp2, hk2, hXC2, hCσ2, hC2σ, hC2Q, hprod2, hC2L, hC2fac⟩,
      ⟨hcol1, hp1, hk1', hXC1, hCτ1, hC1τ, hC1Q, hprod1, hC1L, hC1fac, hC1Z⟩,
      ⟨hcol3, hp3, hk3, hC3sup, hC3S, hC3σ, hC3τ, -⟩⟩ :=
    h1 hc hg0 hg1 (hκX ⟨σ, hσF⟩) hκτ hσQ hτ₂Q hXp hXk hYk hk0 hkσ hkτ hkm (by omega)
      (by omega) (fun j => j.elim0)
      (fun i hi => Set.disjoint_left.2 fun z hz hzf =>
        (hYfac z hz).1 i (Finset.mem_sdiff.1 hi).1 hzf)
      (fun i hi => Set.disjoint_left.2 fun z hz hzf =>
        (hYfac z hz).2 i (Finset.mem_sdiff.1 hi).1 hzf)
      Zt (fun j => (#(T j) : ℤ) + #τ - 2 - d) hZt
      (fun j => by have := hTd' j; have := hcτ; rw [hmτ]; push_cast; omega)
  -- Weber's slice of `τ`
  obtain ⟨Vτ, hVττ, hVτb, hVτint, hVτL, hVτG, hVτc⟩ := h2
  have hcVτ := hVτc hc hκL hκτ (hVττ.trans hτQ)
  have hC3L : C₃ ⊆ Lv := fun z hz => hSL z (hC3S hz)
  have hC1G : ∀ x ∈ C₁, 1 ≤ G x := fun x hx => hτ₂G x (hC1τ hx)
  have hC2G : ∀ x ∈ C₂, 1 ≤ G x := fun x hx => (hC2σ hx).2
  -- Weber's `C₄` and the ball `E`
  set Zs : Fin (r + 1 + 1) → Set (Fin d → ℝ) :=
    Matrix.vecCons (f '' face σ) (Matrix.vecCons (f '' face τ) fun j => f '' face (T j))
    with hZs
  set mZ : Fin (r + 1 + 1) → ℤ :=
    Matrix.vecCons ((#σ : ℤ) - 1) (Matrix.vecCons ((#τ : ℤ) - 1) fun j => (#(T j) : ℤ) - 1)
    with hmZ
  have hZdim : ∀ j, DimLE (Zs j) (mZ j) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · exact DimLE.image_of_isPiecewiseAffineOn (hfpl σ hσK) (dimLE_closedFace σ) subset_rfl
    · exact DimLE.image_of_isPiecewiseAffineOn (hfpl τ hτK) (dimLE_closedFace τ) subset_rfl
    · exact DimLE.image_of_isPiecewiseAffineOn (hfpl _ (hTK j)) (dimLE_closedFace (T j))
        subset_rfl
  have hZk : ∀ j, (k + 1) + mZ j + 2 ≤ d := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · show (k + 1) + ((#σ : ℤ) - 1) + 2 ≤ d; omega
    · show (k + 1) + ((#τ : ℤ) - 1) + 2 ≤ d; omega
    · show (k + 1) + ((#(T j) : ℤ) - 1) + 2 ≤ d; have := hTd j; omega
  have hXEr : C₁ ∪ C₂ ∪ C₃ ∪ {z | G z ≤ Bt} ∪ ⋃ j, Zs j ⊆ closedBall 0 r₁ := by
    intro z hz
    rcases hz with (((hz | hz) | hz) | hz) | hz
    · exact hr₁ (Or.inl (Or.inl (Or.inr (hτ₂τ (hC1τ hz)))))
    · exact hr₁ (Or.inl (Or.inl (Or.inl (hC2σ hz).1)))
    · exact hr₁ (Or.inl (Or.inr ⟨hG0 z, (show G z = 1 from hC3L hz) ▸ hB1.le⟩))
    · exact hr₁ (Or.inl (Or.inr ⟨hG0 z, hz⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      revert hj
      refine Fin.cases (fun hj => ?_) (Fin.cases (fun hj => ?_) fun j hj => ?_) j
      · exact hr₁ (Or.inl (Or.inl (Or.inl hj)))
      · exact hr₁ (Or.inl (Or.inl (Or.inr hj)))
      · exact hr₁ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  have hXA : ∀ x ∈ C₁ ∪ C₂ ∪ C₃, G x ≤ Bt → x ∈ κ '' (C₃ ×ˢ Icc (0 : ℝ) 1) := by
    rintro x ((hx | hx) | hx) hxB
    · exact image_mono (prod_mono (subset_union_right.trans hC3sup) subset_rfl)
        (RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product hc hC1Q (fun y hy => (hg0 y (hC1Q hy)).2 (hC1G y hy)) hprod1 hx
          ((hg1 x (hC1Q hx)).2.2 hxB))
    · exact image_mono (prod_mono (subset_union_left.trans hC3sup) subset_rfl)
        (RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product hc hC2Q (fun y hy => (hg0 y (hC2Q hy)).2 (hC2G y hy)) hprod2 hx
          ((hg1 x (hC2Q hx)).2.2 hxB))
    · exact ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hc.zero x (hC3L hx)⟩
  have hXEne : (C₁ ∪ C₂ ∪ C₃).Nonempty := by
    obtain ⟨z, hz⟩ := hcol3
    exact ⟨z, Or.inr (hz.subset (mem_singleton z))⟩
  obtain ⟨C₄, ⟨hcol4, hp4, hk4, hXC4, hAC4, hG4, hprod4, hCA4, hZ4⟩, ψ, hψpl, hψ0, hψZ, hψκ,
      hlowψ, hintψ, hE⟩ :=
    exists_weberE Φ hlam0 hδ0 hθ0 hθ1 hc hg0 hg1 (k := k + 1) ((hp1.union hp2).union hp3)
      hXEne ((hk1'.union hk2).union hk3) hp3 (hk3.mono subset_rfl (by omega)) (by omega) hC3L
      hXA Zs mZ hZdim hZk hXEr (by rw [hR]; linarith)
  have hC4Q : C₄ ⊆ closedBall 0 R := fun x hx => interior_subset (hintψ (Or.inl hx))
  have hC14 : C₁ ⊆ C₄ := fun x hx => hXC4 (Or.inl (Or.inl hx))
  have hC24 : C₂ ⊆ C₄ := fun x hx => hXC4 (Or.inl (Or.inr hx))
  -- the traces of `C₃` and `C₄` on `f(face σ)` and on `Vτ`
  have hC3fσ : C₃ ∩ f '' face σ = Cσ := by
    apply Subset.antisymm
    · rintro z ⟨hz3, x, hx, rfl⟩
      rw [← hC3σ]; exact ⟨hz3, x, ⟨hx, hC3S hz3⟩, rfl⟩
    · intro z hz
      exact ⟨hC3sup (Or.inl hz), hΛσσ (hCσΛ hz)⟩
  have hVτL' : Vτ ∩ Lv = Λτ := hVτL
  have hC3Vτ : C₃ ∩ Vτ = Cτ := by
    apply Subset.antisymm
    · rintro z ⟨hz3, hzV⟩
      rw [← hC3τ]; exact ⟨hz3, hVτL' ▸ ⟨hzV, hC3L hz3⟩⟩
    · intro z hz
      exact ⟨hC3sup (Or.inr hz), (hVτL' ▸ hCτΛ hz : z ∈ Vτ ∩ Lv).1⟩
  have hC4σ : C₄ ∩ f '' face σ = C₂ := by
    apply Subset.antisymm
    · rintro x ⟨hx4, hxσ⟩
      rcases hZ4 0 ⟨hx4, hxσ⟩ with ((hx | hx) | hx) | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · obtain ⟨w, hw, hwx⟩ := hxσ
        exact hXC2 ⟨⟨w, ⟨hw, by show 1 ≤ G (f w); rw [hwx]; exact hC1G _ hx⟩, hwx⟩, hC1τ hx⟩
      · exact hx
      · exact hCσ2 (hC3fσ ▸ ⟨hx, hxσ⟩)
      · have hyσ := hprodF σ hσF y (hC3L hy) t ⟨by linarith [ht.1], ht.2⟩ hxσ
        exact (hprod2 y (hC3L hy) t ht).2 (hC3fσ ▸ ⟨hy, hyσ⟩)
    · intro x hx
      exact ⟨hC24 hx, (hC2σ hx).1⟩
  have hC4τ : C₄ ∩ Vτ = C₁ := by
    apply Subset.antisymm
    · rintro x ⟨hx4, hxV⟩
      rcases hZ4 1 ⟨hx4, hVττ hxV⟩ with ((hx | hx) | hx) | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact hx
      · have hxτ₂ : x ∈ τ₂ := by rw [← hVτG]; exact ⟨hxV, hC2G x hx⟩
        obtain ⟨w, hw, hwx⟩ := (hC2σ hx).1
        exact hXC1 ⟨⟨w, ⟨hw, by show 1 ≤ G (f w); rw [hwx]; exact hC2G x hx⟩, hwx⟩, hxτ₂⟩
      · exact hCτ1 (hC3Vτ ▸ ⟨hx, hxV⟩)
      · have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
        have hyV := (hc.mem_iff_of_restrict hcVτ (hC3L hy) ht').1 hxV
        exact (hprod1 y (hC3L hy) t ht).2 (hC3Vτ ▸ ⟨hy, hyV⟩)
    · intro x hx
      exact ⟨hC14 hx, (hVτG ▸ hC1τ hx : x ∈ Vτ ∩ {z | 1 ≤ G z}).1⟩
  -- the facets of `σ` and `τ`
  have hnotρ : ∀ V : Finset (Fin (N + 1)), ∀ i ∈ ρ, ¬ ρ ⊆ V.erase i :=
    fun V i hi h => Finset.notMem_erase i V (h hi)
  have hCσfac' : ∀ i ∈ σ, Disjoint Cσ (f '' face (σ.erase i)) := by
    intro i hi
    by_cases hiρ : i ∈ ρ
    · exact Set.disjoint_left.2 fun z hz hzf => hfarsh _ (hσF' i hi) (hnotρ σ i hiρ) z hzf
        (hLsh z (hSL z (hΛσS (hCσΛ hz))))
    · exact hCσfac i (Finset.mem_sdiff.2 ⟨hi, hiρ⟩)
  have hCτfac' : ∀ i ∈ τ, Disjoint Cτ (f '' face (τ.erase i)) := by
    intro i hi
    by_cases hiρ : i ∈ ρ
    · exact Set.disjoint_left.2 fun z hz hzf => hfarsh _ (hτF' i hi) (hnotρ τ i hiρ) z hzf
        (hLsh z (hSL z (hΛτS (hCτΛ hz))))
    · exact hCτfac i (Finset.mem_sdiff.2 ⟨hi, hiρ⟩)
  have hcylσ : ∀ i ∈ σ, ∀ y ∈ Cσ, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∉ f '' face (σ.erase i) :=
    fun i hi y hy t ht h => Set.disjoint_left.1 (hCσfac' i hi) hy
      (hprodF _ (hσF' i hi) y (hSL y (hΛσS (hCσΛ hy))) t ht h)
  have hcylτ : ∀ i ∈ τ, ∀ y ∈ Cτ, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∉ f '' face (τ.erase i) :=
    fun i hi y hy t ht h => Set.disjoint_left.1 (hCτfac' i hi) hy
      (hprodF _ (hτF' i hi) y (hSL y (hΛτS (hCτΛ hy))) t ht h)
  have hnotσ : ∀ x ∈ f '' face σ, x ∈ C₄ ∪ κ '' (C₃ ×ˢ Icc (-1 / 2 : ℝ) 0) →
      ∀ i ∈ σ, x ∉ f '' face (σ.erase i) := by
    rintro x hxσ (hx4 | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) i hi hxf
    · have hx2 : x ∈ C₂ := hC4σ ▸ ⟨hx4, hxσ⟩
      rcases hC2fac ⟨hx2, mem_iUnion₂.2 ⟨i, hi, hxf⟩⟩ with hxX | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact (hXfac x hxX).1 i hi hxf
      · exact hcylσ i hi y hy t ⟨by linarith [ht.1], ht.2⟩ hxf
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hyσ := hprodF σ hσF y (hC3L hy) t ht' hxσ
      exact hcylσ i hi y (hC3fσ ▸ ⟨hy, hyσ⟩) t ht' hxf
  have hnotτ : ∀ x ∈ Vτ, x ∈ C₄ ∪ κ '' (C₃ ×ˢ Icc (-1 / 2 : ℝ) 0) →
      ∀ i ∈ τ, x ∉ f '' face (τ.erase i) := by
    rintro x hxV (hx4 | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) i hi hxf
    · have hx1 : x ∈ C₁ := hC4τ ▸ ⟨hx4, hxV⟩
      rcases hC1fac ⟨hx1, mem_iUnion₂.2 ⟨i, hi, hxf⟩⟩ with hxX | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact (hXfac x hxX).2 i hi hxf
      · exact hcylτ i hi y hy t ⟨by linarith [ht.1], ht.2⟩ hxf
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hyV := (hc.mem_iff_of_restrict hcVτ (hC3L hy) ht').1 hxV
      exact hcylτ i hi y (hC3Vτ ▸ ⟨hy, hyV⟩) t ht' hxf
  -- the manifolds `f(face σ)` and `Δ * f(Λ_σ)`
  have himσ := image_face_facts (show #σ = (#σ - 2) + 2 by omega) (hfpl σ hσK) (hf.2.1 σ hσK)
  rw [show #σ - 2 + 1 = #σ - 1 by omega] at himσ
  have hjb := Φ.joinSet_base_ball_of_link hlam0 hδ0 h3.1 hΛσS
  rw [show Fintype.card γ - 1 + (mσ + 1) = #σ - 2 by rw [Fintype.card_coe]; omega] at hjb
  have hcVσ := faceV_collar ((isCompactPolyhedron_image_of_isSubOf hL₁.finite hfL
    (hL₁.isSubOf σ hσK) (hL₁.space_eq ▸ face_subset_space hσK)).inter hLp) hc hsh
    (hκX ⟨σ, hσF⟩) hσQ
  have hτd : #τ - #ρ = mτ + 2 := by omega
  have hτd1 : #τ - #ρ - 1 = mτ + 1 := by omega
  have hintVσ : ∀ x ∈ f '' face σ, x ∈ C₄ ∪ κ '' (C₃ ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint (#σ - 1) (f '' face σ) x := fun x hx h =>
    isPLInteriorPoint_of_notMem_plBoundary himσ.1 (himσ.2 x hx (hnotσ x hx h))
  have hintVτ : ∀ x ∈ Vτ, x ∈ C₄ ∪ κ '' (C₃ ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint (#τ - #ρ) Vτ x := fun x hx h => by
    rw [hτd]; exact isPLInteriorPoint_of_notMem_plBoundary hVτb (hVτint x hx (hnotτ x hx h))
  have hintLVτ : ∀ x ∈ C₃ ∩ Vτ, IsPLInteriorPoint (#τ - #ρ - 1) Λτ x := fun x hx => by
    have hxτ : x ∈ Cτ := hC3Vτ ▸ hx
    rw [hτd1]
    exact isPLInteriorPoint_of_notMem_plBoundary h4.1
      (h4.2.1 x (hCτΛ hxτ) fun i hi hxf => Set.disjoint_left.1 (hCτfac i hi) hxτ hxf)
  have hintLVσ : ∀ x ∈ C₃ ∩ f '' face σ,
      IsPLInteriorPoint (#σ - 2) (joinSet (Φ.base lam) Λσ) x := by
    intro x hx
    have hxσ : x ∈ Cσ := hC3fσ ▸ hx
    refine isPLInteriorPoint_of_notMem_plBoundary hjb.1 ?_
    rw [hjb.2]
    intro hxb
    have hxΛ : x ∈ plBoundary (mσ + 1) Λσ := Φ.link_inter_joinSet_base (lam := lam) hδ0
      (fun z hz => hΛσS (plBoundary_subset _ _ hz)) ⟨hC3S hx.1, hxb⟩
    exact h3.2.1 x (hCσΛ hxσ) (fun i hi hxf => Set.disjoint_left.1 (hCσfac i hi) hxσ hxf) hxΛ
  -- the ball `B` of the link sphere
  set Ufac : Set (Fin d → ℝ) := ⋃ i ∈ σ \ ρ, f '' face (σ.erase i) with hUfac
  have hUc : IsClosed Ufac := isClosed_biUnion_finset fun i hi =>
    (hfc _ (hσK' i (Finset.mem_sdiff.1 hi).1)).isClosed
  have hC3fac : ∀ i ∈ σ, Disjoint C₃ (f '' face (σ.erase i)) := fun i hi =>
    Set.disjoint_left.2 fun z hz hzf => Set.disjoint_left.1 (hCσfac' i hi)
      (hC3fσ ▸ ⟨hz, image_mono (face_subset_face_of_subset (Finset.erase_subset i σ)) hzf⟩) hzf
  have hC3U : C₃ ⊆ Ufacᶜ := fun z hz hzU => by
    obtain ⟨i, hi, hzf⟩ := mem_iUnion₂.1 hzU
    exact Set.disjoint_left.1 (hC3fac i (Finset.mem_sdiff.1 hi).1) hz hzf
  have hcolV : ∀ j : Fin 2, ∃ z ∈ C₃ ∩ ![Λσ, Λτ] j, Collapses (C₃ ∩ ![Λσ, Λτ] j) {z} := by
    intro j; fin_cases j
    · show ∃ z ∈ C₃ ∩ Λσ, Collapses (C₃ ∩ Λσ) {z}
      rw [hC3σ]; obtain ⟨z, hz⟩ := hcolσ; exact ⟨z, hz.subset (mem_singleton z), hz⟩
    · show ∃ z ∈ C₃ ∩ Λτ, Collapses (C₃ ∩ Λτ) {z}
      rw [hC3τ]; obtain ⟨z, hz⟩ := hcolτ; exact ⟨z, hz.subset (mem_singleton z), hz⟩
  have hintV : ∀ j : Fin 2, ∀ x ∈ C₃ ∩ ![Λσ, Λτ] j,
      IsPLInteriorPoint (![mσ + 1, mτ + 1] j) (![Λσ, Λτ] j) x := by
    intro j; fin_cases j
    · show ∀ x ∈ C₃ ∩ Λσ, IsPLInteriorPoint (mσ + 1) Λσ x
      rw [hC3σ]; intro x hx
      exact isPLInteriorPoint_of_notMem_plBoundary h3.1
        (h3.2.1 x (hCσΛ hx) fun i hi hxf => Set.disjoint_left.1 (hCσfac i hi) hx hxf)
    · show ∀ x ∈ C₃ ∩ Λτ, IsPLInteriorPoint (mτ + 1) Λτ x
      rw [hC3τ]; intro x hx
      exact isPLInteriorPoint_of_notMem_plBoundary h4.1
        (h4.2.1 x (hCτΛ hx) fun i hi hxf => Set.disjoint_left.1 (hCτfac i hi) hx hxf)
  obtain ⟨ψB, -, hBev⟩ := Φ.exists_weberB hn hδ0 hcol3 hC3S (r := 2) ![Λσ, Λτ]
    ![mσ + 1, mτ + 1] (fun j => by fin_cases j; exacts [h3.1.isPLManifold, h4.1.isPLManifold])
    (fun j => by fin_cases j; exacts [hΛσS, hΛτS]) hcolV hintV hUc.isOpen_compl hC3U
  obtain ⟨εB, hBball, -, hC3B, hBU, hBpairs⟩ := hBev.exists
  set B := {y ∈ Φ.link δ | ψB y ≤ εB} with hBdef
  have hBS : B ⊆ Φ.link δ := fun y hy => hy.1
  have hBσ : IsProperBallPair (n + 1 - 1) (#σ - #ρ - 1) B (B ∩ Λσ) := by
    rw [show n + 1 - 1 = n by omega, show #σ - #ρ - 1 = mσ + 1 by omega]; exact hBpairs 0
  have hBτ : IsProperBallPair (n + 1 - 1) (#τ - #ρ - 1) B (B ∩ Λτ) := by
    rw [show n + 1 - 1 = n by omega, hτd1]; exact hBpairs 1
  have hz₀ : ∃ z ∈ Φ.link δ, z ∉ B := by
    obtain ⟨z, hz⟩ := (IsPLBallE.isPLSphere_plBoundary h3.1).nonempty
    have hzΛ : z ∈ Λσ := plBoundary_subset _ _ hz
    refine ⟨z, hΛσS hzΛ, fun hzB => ?_⟩
    have hex : ∃ i ∈ σ \ ρ, z ∈ f '' face (σ.erase i) := by
      by_contra hno
      push Not at hno
      exact h3.2.1 z hzΛ hno hz
    obtain ⟨i, hi, hzf⟩ := hex
    exact hBU hzB (mem_iUnion₂.2 ⟨i, hi, hzf⟩)
  -- d): the faces `Tⱼ` disjoint from `σ`
  have hfarT : ∀ j, ∀ x ∈ face (T j), Bt < G (f x) := by
    intro j x hx
    have hρT : ¬ ρ ⊆ T j := fun h => by
      obtain ⟨i, hi⟩ := hρne
      exact Finset.disjoint_left.1 (hTσ j) (hρσ hi) (h hi)
    have h1' := one_lt_of_farCond hL₁ (hTK j) (bary_notMem_face hγne hγρ hspan hρT) (h10 j) hx
    rw [← Φ.gauge_div lam δ Bt] at h1'
    exact (one_lt_div hB0).1 h1'
  have hTC : ∀ j, Disjoint C₄ (f '' face (T j)) := by
    intro j
    refine Set.disjoint_left.2 fun x hx4 hxT => ?_
    have hGT : Bt < G x := by obtain ⟨w, hw, rfl⟩ := hxT; exact hfarT j w hw
    have hσT := hf.2.2 σ hσK _ (hTK j) (hTσ j)
    rcases hZ4 j.succ.succ ⟨hx4, hxT⟩ with ((hx | hx) | hx) | ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩
    · have hXc : x ∈ Xd ∪ κ '' (Cτ ×ˢ Icc (0 : ℝ) 1) := by
        rcases hZtsub j ⟨hxT, hτ₂τ (hC1τ hx)⟩ with hxF | hxZ
        · exact hC1fac ⟨hx, hxF⟩
        · exact hC1Z j ⟨hx, hxZ⟩
      rcases hXc with hxX | ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩
      · exact Set.disjoint_left.1 hσT (image_mono inter_subset_left hxX.1) hxT
      · rw [← he] at hGT
        exact absurd (hcylG y (hSL y (hΛτS (hCτΛ hy))) t ht) (not_le.2 hGT)
    · exact Set.disjoint_left.1 hσT (hC2σ hx).1 hxT
    · rw [show G x = 1 from hC3L hx] at hGT; linarith
    · rw [← he] at hGT
      exact absurd (hcylG y (hC3L hy) t ht) (not_le.2 hGT)
  have hTN : ∀ j, Disjoint (f '' face (T j))
      {z | z ∈ closedBall (0 : Fin d → ℝ) R ∧ G z ≤ Bt} := fun j =>
    Set.disjoint_left.2 fun x ⟨w, hw, hwx⟩ hz => by
      rw [← hwx] at hz; exact absurd hz.2 (not_le.2 (hfarT j w hw))
  -- the faces of the star of `σ` (`σ` maximal)
  have hstar : ∀ U ∈ K.faces, ¬ σ ⊆ U → (∃ T' ∈ K.faces, σ ⊆ T' ∧ U ⊆ T') →
      IsClosed (f '' face U) ∧ Disjoint C₄ (f '' face U) ∧
      ∀ y ∈ joinSet (Φ.base lam) B, ∀ t ∈ Icc (0 : ℝ) (1 / 2), κ (y, t) ∈ f '' face U →
        y ∈ Φ.base lam := by
    rintro U hUK hσU ⟨T', hT'K, hσT', hUT'⟩
    rw [hmax T' hT'K hσT'] at hUT'
    obtain ⟨i, hiσ, hiU⟩ := Finset.not_subset.1 hσU
    have hUi : face U ⊆ face (σ.erase i) := face_subset_face_of_subset fun j hj =>
      Finset.mem_erase.2 ⟨fun h => hiU (h ▸ hj), hUT' hj⟩
    have hUσ : f '' face U ⊆ f '' face σ := image_mono (face_subset_face_of_subset hUT')
    refine ⟨(hfc U hUK).isClosed, Set.disjoint_left.2 fun x hx4 hxU =>
      hnotσ x (hUσ hxU) (Or.inl hx4) i hiσ (image_mono hUi hxU), ?_⟩
    intro y hy t ht hyt
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hyL : y ∈ Lv := (Φ.gauge_eq_one_iff hlam0 hδ0 y).2 (joinSet_mono_right hBS hy)
    have hyf := hprodF _ (hσF' i hiσ) y hyL t ht' (image_mono hUi hyt)
    by_cases hiρ : i ∈ ρ
    · exact absurd (hLsh y hyL) (hfarsh _ (hσF' i hiσ) (hnotρ σ i hiρ) y hyf)
    · have hi' : i ∈ σ \ ρ := Finset.mem_sdiff.2 ⟨hiσ, hiρ⟩
      have hyj : y ∈ joinSet (Φ.base lam)
          (f '' {x | x ∈ face (σ.erase i) ∧ f x ∈ Φ.link δ}) := by
        rw [← (h6 i hi').join_σ]; exact ⟨hyf, hyL⟩
      have hΛiS : f '' {x | x ∈ face (σ.erase i) ∧ f x ∈ Φ.link δ} ⊆ Φ.link δ := by
        rintro _ ⟨x, hx, rfl⟩; exact hx.2
      have hyBF := Φ.inter_joinSet_base (lam := lam) hδ0 hBS hΛiS ⟨hy, hyj⟩
      have hBF : B ∩ f '' {x | x ∈ face (σ.erase i) ∧ f x ∈ Φ.link δ} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun z hz =>
          hBU hz.1 (mem_iUnion₂.2 ⟨i, hi', image_mono
            (s := {x | x ∈ face (σ.erase i) ∧ f x ∈ Φ.link δ}) (fun x hx => hx.1) hz.2⟩)
      rw [hBF] at hyBF
      simpa [joinSet] using hyBF
  -- Lemma 5 for the collar ball
  have hE' : ∀ U : Set (Fin d → ℝ), IsOpen U → C₄ ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE d (weberE G R ψ ε) ∧ weberE G R ψ ε ⊆ U ∧ C₄ ⊆ weberE G R ψ ε ∧
      C₄ ∩ plBoundary d (weberE G R ψ ε) ⊆ Lv ∧
      ∀ y ∈ Lv, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ weberE G R ψ ε ↔ y ∈ weberE G R ψ ε) :=
    fun U hU hCU => (hE U hU hCU).mono fun ε h => ⟨h.1, h.2.2⟩
  rw [hCA4] at hlowψ hintψ
  have hmain := eventually_weberLemma5_collar Φ (Nat.succ_pos n) hlam0 hδ0 hR0 hc hg0
    (fun x hx => (hg1 x hx).2) K f (bary γ) σ τ hστ hτσ (by rw [Fintype.card_coe, hcard])
    (by omega) (by have : 1 ≤ #(σ ∩ τ) := hρ1; omega) T hcol4 hC4Q hG4 hcol3 hCA4 hψpl hψ0
    hψZ hψκ hlowψ hintψ hE'
    (by rw [show n + 1 - 1 = n by omega]; exact hBball) hBS
    (by rw [show n + 1 - 1 = n by omega]; exact hC3B)
    (hYCσ.trans (subset_union_left.trans hC3sup)) hBσ hBτ (hXC2.trans hC24)
    (fun j => (hfc _ (hTK j)).isClosed) hTC hTN hstar hz₀
    (by rw [hτd]; exact hVτb.isPLManifold) (hVττ.trans hτQ) (by rw [inter_comm]; exact hVτL)
    hVτG hcVτ (by rw [hτd1]; exact h4.1.isPLManifold) (by rw [hC4τ]; exact hcol1) hintVτ
    (by rw [hC3Vτ]; exact hcolτ) hintLVτ himσ.1.isPLManifold hσQ h5.join_σ hcVσ
    hjb.1.isPLManifold (by rw [hC4σ]; exact hcol2) hintVσ (by rw [hC3fσ]; exact hcolσ) hintLVσ
  obtain ⟨ε, hε⟩ := hmain.exists
  exact ⟨_, _, _, hε (1 / 4) (by norm_num) (by norm_num)⟩

/-- **The faces of `S` satisfy the general-position hypothesis of `eventually_weberLemma5_prop7`**
for the faces `T ∈ S` disjoint from `σ`: in the situation of Prop. 7, `f(T) ∩ f(τ)` lies in the
images of the facets of `τ` (`prop7_face_hyps`), so the extra set can be taken empty. -/
theorem exists_tgp_of_mem {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    {σ τ T : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) (hρne : (σ ∩ τ).Nonempty) (hτS : τ ∈ S)
    (hTK : T ∈ K.faces) (hTS : T ∈ S) (hTσ : Disjoint σ T) (m : ℤ) :
    ∃ Z : Set (Fin d → ℝ), DimLE Z m ∧
      f '' face T ∩ f '' face τ ⊆ (⋃ i ∈ τ, f '' face (τ.erase i)) ∪ Z :=
  ⟨∅, dimLE_empty m, fun _ hx => Or.inl ((prop7_face_hyps hfS hσS hdown
    (hρne.mono Finset.inter_subset_left) hτS hTS (clean_of_disjoint hf hσK hTK hTσ)
    (not_subset_of_disjoint hρne hTσ)).2.1 hx)⟩

/-- **Weber's Lemma 6 in the situation of Prop. 7, in Weber's range**
(`weber_lemma6_of_subdiv` with Lemma 5 from `eventually_weberLemma5_prop7`). Let `f`, `S`, `σ`,
`τ`, `γ`, `Φ`, `θ`, `λ` be as in `eventually_weberLemma5_prop7`, the faces of `K` of
cardinality `≤ n + 1`, `3n + 3 ≤ 2d` (Weber's range), and `0 ≤ k ≤ p + q - r - d` (`p, q, r` the
dimensions of `σ`, `τ`, `σ ∩ τ`; `p + q - r - d` is the dimension of the double set in general
position). Let `Tⱼ` be all the faces of `K` disjoint from `σ`, each with `f(Tⱼ) ∩ f(τ)` in the
images of the facets of `τ` up to a set of dimension `≤ dim Tⱼ + dim τ - d` (general position of
`f`; for `Tⱼ ∈ S` see `exists_tgp_of_mem`). The other dimension bounds of
`eventually_weberLemma5_prop7` follow from the range. For all small `δ`, given general position
(i), there are `J`, `J'`, `B` and a move `Ψ` on `W = J ∪ (J' * c)` such that
`f₂' = starMove K σ Ψ f` satisfies Weber's invariant, keeps the clean pairs `(σ, Tⱼ)`,
`f₂'(B₁ᵖ) ∩ f₂'(B₁^q) ⊆ Δ_λ` and `f₂'(B₂ᵖ) ∩ f₂'(τ₂) = ∅`. -/
theorem weber_lemma6_prop7 (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    {S : Set (Finset (Fin (N + 1)))} (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    (hfS : InjOn f (spaceOf S)) (hτS : τ ∈ S)
    (hfirst : ∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ') (hmax : ∀ T ∈ K.faces, σ ⊆ T → T = σ)
    (hστ : ¬ σ ⊆ τ) (hτσ : ¬ τ ⊆ σ) (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) (hcard : #γ = #(σ ∩ τ))
    {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) {n : ℕ} (hKn : ∀ U ∈ K.faces, #U ≤ n + 1)
    (hdn : 3 * n + 3 ≤ 2 * d) {k : ℤ} (hk0 : 0 ≤ k) (hkX : k + d + #(σ ∩ τ) + 1 ≤ #σ + #τ)
    {r : ℕ} (T : Fin r → Finset (Fin (N + 1))) (hTK : ∀ j, T j ∈ K.faces)
    (hTσ : ∀ j, Disjoint σ (T j))
    (hTgp : ∀ j, ∃ Z : Set (Fin d → ℝ), DimLE Z ((#(T j) : ℤ) + #τ - 2 - d) ∧
      f '' face (T j) ∩ f '' face τ ⊆ (⋃ i ∈ τ, f '' face (τ.erase i)) ∪ Z)
    (hfar : ∀ T' ∈ K.faces, Disjoint σ T' → ∃ j, T j = T') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      DimLE (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
        f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) k →
      DimLE (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ})
        (k - 1) →
      ∃ (J J' : Set (Fin d → ℝ)) (Ψ : (Fin d → ℝ) → Fin d → ℝ),
        IsStarMove K σ f Ψ (J ∪ coneSet (vcentre (fun e : γ => f e.1)) J') ∧
        WInv K (starMove K σ Ψ f) ∧
        (∀ j, Clean f σ (T j) → Clean (starMove K σ Ψ f) σ (T j)) ∧
        starMove K σ Ψ f '' (face σ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ∩
            starMove K σ Ψ f '' (face τ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ⊆
          {y | Φ.ω y = 0 ∧ Φ.gauge lam δ y ≤ 1} ∧
        Disjoint (starMove K σ Ψ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}))
          (starMove K σ Ψ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
            (fun x => Φ.gauge lam δ (f x))) := by
  have hρσ : σ ∩ τ ⊆ σ := Finset.inter_subset_left
  have hρτ : σ ∩ τ ⊆ τ := Finset.inter_subset_right
  have hσn := hKn σ hσK
  have hτn := hKn τ (hSK hτS)
  have hTn : ∀ j, #(T j) ≤ n + 1 := fun j => hKn _ (hTK j)
  have hγ1 : 0 < #γ := Finset.card_pos.2 (L₁.nonempty_of_mem_faces hγ)
  have hcσ := Finset.card_sdiff_add_card_eq_card hρσ
  have hcτ := Finset.card_sdiff_add_card_eq_card hρτ
  have hm : m + #γ = d + 1 := by have := Φ.card_eq; rwa [Fintype.card_coe] at this
  have hσne : σ.Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_le_card hρσ
    omega
  have hp : 3 ≤ #σ := by omega
  -- the dimension bounds of Lemma 5 in Weber's range
  obtain ⟨mσ, hmσ⟩ : ∃ mσ, #(σ \ (σ ∩ τ)) = mσ + 2 := ⟨#(σ \ (σ ∩ τ)) - 2, by omega⟩
  obtain ⟨mτ, hmτ⟩ : ∃ mτ, #(τ \ (σ ∩ τ)) = mτ + 2 := ⟨#(τ \ (σ ∩ τ)) - 2, by omega⟩
  have hkσ : 2 * k ≤ mσ := by omega
  have hkτ : 2 * k ≤ mτ := by omega
  have hkm : 2 * k + 3 ≤ m := by omega
  have hkd : 2 * k + 5 ≤ d := by omega
  have hkσd : k + #σ + 2 ≤ d := by omega
  have hkτd : k + #τ + 2 ≤ d := by omega
  have hTd : ∀ j, k + #(T j) + 2 ≤ d := fun j => by have := hTn j; omega
  have hTd' : ∀ j, k + #(T j) + #(σ ∩ τ) ≤ d := fun j => by have := hTn j; omega
  have hlam1 : lam < 1 := by linarith
  have h5 := eventually_weberLemma5_prop7 hL₁ hfL hf hSK hσK hσS hlow hdown hmono hfS hτS
    hfirst hmax hστ hτσ hγ hγρ hcard Φ hlam0 hθ0 hlamθ hmσ hmτ hk0 hkσ hkτ hkm hkd hkσd hkτd T
    hTK hTσ hTd hTd' hTgp
  have h6 := eventually_of_forall_le (weber_lemma6_of_subdiv hL₁ hfL hf hσK (hSK hτS) hστ hτσ hγ
    hγρ hcard Φ hlam0 hlam1 hσn hτn hdn hp hTK
    (fun j h => Finset.disjoint_left.1 (hTσ j) hσne.choose_spec (h hσne.choose_spec)) hfar)
  filter_upwards [h5, h6] with δ h5 h6
  intro hXk hYk
  obtain ⟨J, J', B, hP, hE⟩ := h5 hXk hYk
  obtain ⟨Ψ, hΨ⟩ := h6 J J' B hP hE
  exact ⟨J, J', Ψ, hΨ⟩

end Weber

end TopComb.HW
