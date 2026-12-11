module

public import TopComb.Unknot.AbsorbGlue
public import TopComb.PLMfd.Absorb

@[expose] public section

/-!
# The absorption glue in corner form (for S0)

`absorbModel_E`, `mem_frontier_absRegionE` and `exists_plEquiv_absorb` (AbsorbGlue.lean) take the
general `AbsorbModelStmt`, which is not proved. This file restates them with the proved corner form
`absorbModelCornerStmt`: the hypothesis `∃ y, ∀ i, 0 < L i y` (a point inside all walls) becomes a
corner point, just outside every attached wall (`-1 < L j y < 0`, `j ∈ J`) and inside every free
wall. The proofs are those of `AbsorbGlue.lean`, with that substitution.
-/

noncomputable section

open Set TauCeti Module Filter Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The absorption model in `E`, corner form** (from the proved `absorbModelCornerStmt`). The
walls `L i` and the bounds `α`, `β` are invariant in the direction `e`, along which the height `τ`
has slope `1`. -/
theorem absorbModel_E_corner {ι : Type} [Fintype ι] (L : ι → E →ᴬ[ℝ] ℝ)
    (J : Set ι) (τ α β : E →ᴬ[ℝ] ℝ) {e : E} (he : τ.contLinear e = 1)
    (hLe : ∀ i, (L i).contLinear e = 0) (hαe : α.contLinear e = 0) (hβe : β.contLinear e = 0)
    {κ : Type} [Fintype κ] (g : κ → E →ᴬ[ℝ] ℝ)
    (hint : ∃ y, (∀ j ∈ J, -1 < L j y ∧ L j y < 0) ∧ (∀ i ∉ J, 0 < L i y) ∧
      τ y = α y - 1 / 2 ∧ ∀ c, g c y = 0) (hcpt : IsCompact (absRegionE L J τ α β))
    (hαβ : ∀ y ∈ absRegionE L J τ α β, α y ≤ β y) :
    ∃ H : PLEquiv (absRegionE L J τ α β) (absCupE L J τ α β),
      (∀ y : ↥(absRegionE L J τ α β), (y : E) ∈ absCupE L J τ α β →
        (y : E) ∈ frontier (absRegionE L J τ α β) → (H.toHomeomorph y : E) = y) ∧
      ∀ y : ↥(absRegionE L J τ α β),
        ((∀ c, g c (H.toHomeomorph y : E) = 0) ↔ ∀ c, g c (y : E) = 0) := by
  obtain ⟨n, A, B, hAB, hBA, hτA, hAe⟩ := exists_affine_coords he
  have hinv : ∀ (f : E →ᴬ[ℝ] ℝ), f.contLinear e = 0 → ∀ v t, f (A (v, t)) = f (A (v, 0)) := by
    intro f hf v t
    rw [hAe v t, add_comm, ← vadd_eq_add, f.map_vadd, map_smul, hf, smul_zero, zero_vadd]
  let i₀ : (Fin n → ℝ) →ᴬ[ℝ] ((Fin n → ℝ) × ℝ) :=
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap
  let ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun i => ((L i).comp (A.comp i₀)).toAffineMap
  let α' : (Fin n → ℝ) →ᵃ[ℝ] ℝ := (α.comp (A.comp i₀)).toAffineMap
  let β' : (Fin n → ℝ) →ᵃ[ℝ] ℝ := (β.comp (A.comp i₀)).toAffineMap
  have hℓ : ∀ i p, ℓ i p.1 = L i (A p) := fun i p => (hinv (L i) (hLe i) p.1 p.2).symm
  have hα : ∀ p, α' p.1 = α (A p) := fun p => (hinv α hαe p.1 p.2).symm
  have hβ : ∀ p, β' p.1 = β (A p) := fun p => (hinv β hβe p.1 p.2).symm
  have hτ : ∀ p : (Fin n → ℝ) × ℝ, p.2 = τ (A p) := fun p => (hτA p.1 p.2).symm
  have hreg : absRegion ℓ J α' β' = A ⁻¹' absRegionE L J τ α β := by
    ext p
    simp only [absRegion, absRegionE, mem_ofPred_eq, mem_preimage, hℓ, hα, hβ, hτ]
  have hcup : absCup ℓ J α' β' = A ⁻¹' absCupE L J τ α β := by
    ext p
    simp only [absCup, absCupE, absRegion, absRegionE, Set.mem_sdiff, mem_ofPred_eq, mem_preimage,
      hℓ, hα, hβ, hτ]
  have hAh : IsCompact (absRegion ℓ J α' β') := by
    rw [hreg]
    have : A ⁻¹' absRegionE L J τ α β = B '' absRegionE L J τ α β := by
      ext p
      exact ⟨fun hp => ⟨A p, hp, hBA p⟩, fun ⟨y, hy, hyp⟩ => by rw [← hyp, mem_preimage, hAB]; exact hy⟩
    rw [this]
    exact hcpt.image B.continuous
  obtain ⟨y₀, hy₀J, hy₀F, hy₀τ, hy₀g⟩ := hint
  have hpt : ((B y₀).1, α' (B y₀).1 - 1 / 2) = B y₀ :=
    Prod.ext rfl (by rw [hα (B y₀), hAB, ← hy₀τ, ← hAB y₀, ← hτ, hAB])
  obtain ⟨h, hfix, hgh⟩ := exists_plEquiv_absCup_of_corner ℓ J α' β' (B y₀).1
    (fun j hj => by rw [hℓ j (B y₀), hAB]; exact hy₀J j hj)
    (fun i hi => by rw [hℓ i (B y₀), hAB]; exact hy₀F i hi)
    hAh (fun p hp => by
      rw [hα, hβ]
      exact hαβ _ (by rw [hreg] at hp; exact hp)) (fun c => (g c).comp A)
    (fun c => by
      show g c (A ((B y₀).1, α' (B y₀).1 - 1 / 2)) = 0
      rw [hpt, hAB]; exact hy₀g c)
  let e₁ := (PLEquiv.ofAffineInverse A B hAB hBA (absRegionE L J τ α β)).symm.trans
    ((h.cast hreg hcup).trans (PLEquiv.ofAffineInverse A B hAB hBA (absCupE L J τ α β)))
  have key : ∀ (R C : Set ((Fin n → ℝ) × ℝ)) (hR : absRegion ℓ J α' β' = R)
      (hC : absCup ℓ J α' β' = C) (p : R) (hp : (p : (Fin n → ℝ) × ℝ) ∈ absRegion ℓ J α' β'),
      ((h.cast hR hC).toHomeomorph p : (Fin n → ℝ) × ℝ) = h.toHomeomorph ⟨p, hp⟩ := by
    rintro R C rfl rfl p hp
    rfl
  have hyR' : ∀ y : ↥(absRegionE L J τ α β), B y ∈ absRegion ℓ J α' β' := fun y => by
    rw [hreg, mem_preimage, hAB]; exact y.2
  have he₁ : ∀ y : ↥(absRegionE L J τ α β),
      (e₁.toHomeomorph y : E) = A (h.toHomeomorph ⟨B y, hyR' y⟩ : (Fin n → ℝ) × ℝ) := fun y => by
    show A ((h.cast hreg hcup).toHomeomorph ⟨B y, _⟩ : (Fin n → ℝ) × ℝ) = _
    rw [key _ _ hreg hcup _ (hyR' y)]
  refine ⟨e₁, fun y hyc hyf => ?_, fun y => ?_⟩
  swap
  · rw [he₁]
    have := hgh ⟨B y, hyR' y⟩
    simp only [ContinuousAffineMap.comp_apply] at this
    rw [this, hAB]
  let hA' : ((Fin n → ℝ) × ℝ) ≃ₜ E := ⟨⟨A, B, hBA, hAB⟩, A.continuous, B.continuous⟩
  have hfr : A ⁻¹' frontier (absRegionE L J τ α β) = frontier (A ⁻¹' absRegionE L J τ α β) :=
    hA'.preimage_frontier _
  have hyR : B y ∈ absRegion ℓ J α' β' := by rw [hreg, mem_preimage, hAB]; exact y.2
  have hyC : B y ∈ absCup ℓ J α' β' := by rw [hcup, mem_preimage, hAB]; exact hyc
  have hyF : B y ∈ frontier (absRegion ℓ J α' β') := by
    rw [hreg, ← hfr, mem_preimage, hAB]; exact hyf
  have := hfix ⟨B y, hyR⟩ hyC hyF
  rw [he₁, this, hAB]



omit [FiniteDimensional ℝ E] in
open Classical in
/-- A point of the region on one of its walls is in the frontier of the region (corner form). -/
theorem mem_frontier_absRegionE_corner {ι : Type*} {L : ι → E →ᴬ[ℝ] ℝ} {J : Set ι}
    {τ α β : E →ᴬ[ℝ] ℝ} {e : E} (he : τ.contLinear e = 1) (hαe : α.contLinear e = 0)
    (hβe : β.contLinear e = 0) {y₀ : E} (hy₀ : ∀ i, (if i ∈ J then (-1 : ℝ) else 0) < L i y₀) {y : E}
    (hy : y ∈ absRegionE L J τ α β) {w : ι ⊕ Bool} (hw : absWalls L J τ α β w y = 0) :
    y ∈ frontier (absRegionE L J τ α β) := by
  classical
  refine ⟨subset_closure hy, fun hint => ?_⟩
  -- a direction along which the wall functional decreases
  obtain ⟨d, hd⟩ : ∃ d : E, 0 < (absWalls L J τ α β w).contLinear d := by
    rcases w with i | (_ | _)
    · refine ⟨y - y₀, ?_⟩
      rw [contLinear_eq_sub]
      have h1 : absWalls L J τ α β (Sum.inl i) y = _ := hw
      simp only [absWalls, Sum.elim_inl, ContinuousAffineMap.sub_apply,
        ContinuousAffineMap.coe_const, Function.const_apply] at h1 ⊢
      have h0 := hy₀ i
      have hl := (L i).map_vadd y₀ (y - y₀)
      rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at hl
      have h2 := (L i).map_vadd y₀ (-(y - y₀))
      linarith [contLinear_eq_sub (L i) (y - y₀)]
    · refine ⟨-e, ?_⟩
      simp [absWalls, map_neg, he, hαe]
    · refine ⟨e, ?_⟩
      simp [absWalls, he, hβe]
  have hcont : Continuous fun t : ℝ => y + t • d := continuous_const.add
    (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • d ∈ absRegionE L J τ α β := by
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨t, ht, htpos⟩ := ((Filter.Eventually.filter_mono (nhdsWithin_le_nhds
    (s := Ioi (0 : ℝ))) hev).and self_mem_nhdsWithin).exists
  rw [absRegionE_eq] at ht
  have := ht w
  have hv := (absWalls L J τ α β w).map_vadd y (t • d)
  rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, hw] at hv
  rw [add_comm, hv] at this
  have : 0 < t * (absWalls L J τ α β w).contLinear d := mul_pos htpos hd
  linarith

/-- **Gluing the absorption into a homeomorphism of neighbourhoods, corner form.** If `NX = R ∪ NY` and
`NY ∩ R` is the cup, the absorption of the region `R` onto the cup, extended by the identity,
is a PL homeomorphism `NX ≅ NY` that is the identity off `R`. -/
theorem exists_plEquiv_absorb_corner {ι : Type} [Fintype ι]
    (L : ι → E →ᴬ[ℝ] ℝ) (J : Set ι) (τ α β : E →ᴬ[ℝ] ℝ) {e : E} (he : τ.contLinear e = 1)
    (hLe : ∀ i, (L i).contLinear e = 0) (hαe : α.contLinear e = 0) (hβe : β.contLinear e = 0)
    {κ : Type} [Fintype κ] (g : κ → E →ᴬ[ℝ] ℝ)
    (hint : ∃ y, (∀ j ∈ J, -1 < L j y ∧ L j y < 0) ∧ (∀ i ∉ J, 0 < L i y) ∧
      τ y = α y - 1 / 2 ∧ ∀ c, g c y = 0) (hcpt : IsCompact (absRegionE L J τ α β))
    (hαβ : ∀ y ∈ absRegionE L J τ α β, α y ≤ β y) {NX NY : Set E}
    (hNY : IsCompactPolyhedron NY) (hNX : NX = absRegionE L J τ α β ∪ NY)
    (hcup : NY ∩ absRegionE L J τ α β = absCupE L J τ α β) :
    ∃ Φ : PLEquiv NX NY, (∀ y : NX, (y : E) ∉ absRegionE L J τ α β → (Φ.toHomeomorph y : E) = y) ∧
      (∀ y : NX, (y : E) ∈ absRegionE L J τ α β →
        (Φ.toHomeomorph y : E) ∈ absRegionE L J τ α β) ∧
      ∀ y : NX, ((∀ c, g c (Φ.toHomeomorph y : E) = 0) ↔ ∀ c, g c (y : E) = 0) := by
  classical
  obtain ⟨H, hH, hHg⟩ := absorbModel_E_corner L J τ α β he hLe hαe hβe g hint hcpt hαβ
  obtain ⟨y₀, hy₀J, hy₀F, -, -⟩ := hint
  have hy₀ : ∀ i, (if i ∈ J then (-1 : ℝ) else 0) < L i y₀ := fun i => by
    split_ifs with hi
    · exact (hy₀J i hi).1
    · exact hy₀F i hi
  obtain ⟨hf, hg, hhf, hhg, hfe, hge⟩ := H.exists_maps
  have hfix : ∀ y (hy : y ∈ absRegionE L J τ α β), y ∈ absCupE L J τ α β → y ∈ frontier (absRegionE L J τ α β) → hf y = y := fun y hy hc hfr => by
    rw [hfe ⟨y, hy⟩]; exact hH ⟨y, hy⟩ hc hfr
  have hgfix : ∀ y (hy : y ∈ absCupE L J τ α β), y ∈ frontier (absRegionE L J τ α β) → hg y = y := fun y hy hfr => by
    rw [hge ⟨y, hy⟩]
    have := hH ⟨y, sdiff_subset hy⟩ hy hfr
    rw [H.toHomeomorph.symm_apply_eq.2 (Subtype.ext this.symm)]
  have hHC : ∀ y (hy : y ∈ absRegionE L J τ α β), hf y ∈ absCupE L J τ α β := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact (H.toHomeomorph ⟨y, hy⟩).2
  have hHR : ∀ y (hy : y ∈ absCupE L J τ α β), hg y ∈ absRegionE L J τ α β := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (H.toHomeomorph.symm ⟨y, hy⟩).2
  have hgf : ∀ y (hy : y ∈ absRegionE L J τ α β), hg (hf y) = y := fun y hy => by
    have h1 := hfe ⟨y, hy⟩
    rw [h1, hge ⟨_, (H.toHomeomorph ⟨y, hy⟩).2⟩]
    simp
  have hfg : ∀ y (hy : y ∈ absCupE L J τ α β), hf (hg y) = y := fun y hy => by
    have h1 := hge ⟨y, hy⟩
    rw [h1, hfe ⟨_, (H.toHomeomorph.symm ⟨y, hy⟩).2⟩]
    simp
  have hfg' : ∀ y (hy : y ∈ absRegionE L J τ α β),
      ((∀ c, g c (hf y) = 0) ↔ ∀ c, g c y = 0) := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact hHg ⟨y, hy⟩
  clear hfe hge hH hHg
  set R := absRegionE L J τ α β with hRdef
  set Cp := absCupE L J τ α β with hCpdef
  have hReq : R = {y | ∀ w, absWalls L J τ α β w y ≤ 0} := absRegionE_eq L J τ α β
  have hRcell : IsConvexCell R := ⟨by rw [hReq]; exact isConvexPolyhedron_setOf_forall _, hcpt⟩
  have hRpoly := hRcell.isCompactPolyhedron
  have hCpoly : IsCompactPolyhedron Cp := hcup ▸ hNY.inter hRpoly
  have hCR : Cp ⊆ R := sdiff_subset
  -- the part of `NY` on or outside the walls
  set B := NY ∩ ⋃ w, {y | (-absWalls L J τ α β w) y ≤ 0}
  have hBpoly : IsCompactPolyhedron B := by
    have : B = ⋃ w, NY ∩ {y | (-absWalls L J τ α β w) y ≤ 0} := inter_iUnion _ _
    rw [this]
    exact IsCompactPolyhedron.iUnion fun w =>
      hNY.inter_convexPolyhedron (isConvexPolyhedron_setOf_le _)
  have hBR : ∀ y ∈ B, y ∈ R → y ∈ Cp ∧ y ∈ frontier R := by
    rintro y ⟨hyN, hyw⟩ hyR
    obtain ⟨w, hw⟩ := mem_iUnion.1 hyw
    have h1 : absWalls L J τ α β w y ≤ 0 := by rw [hReq] at hyR; exact hyR w
    have h2 : 0 ≤ absWalls L J τ α β w y := by
      simpa [ContinuousAffineMap.neg_apply] using hw
    exact ⟨hcup ▸ ⟨hyN, hyR⟩, mem_frontier_absRegionE_corner he hαe hβe hy₀ hyR (le_antisymm h1 h2)⟩
  have hNYB : NY = Cp ∪ B := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset (hcup ▸ inter_subset_left)
      inter_subset_left)
    by_cases hyR : y ∈ R
    · exact Or.inl (hcup ▸ ⟨hy, hyR⟩)
    · right
      refine ⟨hy, ?_⟩
      rw [hReq, mem_ofPred_eq, not_forall] at hyR
      obtain ⟨w, hw⟩ := hyR
      exact mem_iUnion.2 ⟨w, by simp only [mem_ofPred_eq, ContinuousAffineMap.neg_apply]; linarith⟩
  have hNX' : NX = R ∪ B := by
    rw [hNX, hNYB, ← union_assoc, union_eq_left.2 hCR]
  set f : E → E := fun y => if y ∈ R then hf y else y
  set gm : E → E := fun y => if y ∈ Cp then hg y else y
  have hfB : ∀ y ∈ B, f y = y := fun y hy => by
    simp only [f]
    split_ifs with hR
    · exact hfix y hR (hBR y hy hR).1 (hBR y hy hR).2
    · rfl
  have hgB : ∀ y ∈ B, gm y = y := fun y hy => by
    simp only [gm]
    split_ifs with hC
    · exact hgfix y hC (hBR y hy (hCR hC)).2
    · rfl
  have hfPL : TauCeti.IsPLOn f NX := by
    rw [hNX']
    exact isPLOn_union hRpoly hBpoly (hhf.congr fun y hy => by simp [f, hy])
      ((isPLOn_id B).congr fun y hy => hfB y hy)
  have hgPL : TauCeti.IsPLOn gm NY := by
    rw [hNYB]
    exact isPLOn_union hCpoly hBpoly (hhg.congr fun y hy => by simp [gm, hy])
      ((isPLOn_id B).congr fun y hy => hgB y hy)
  have hNYNX : NY ⊆ NX := hNX ▸ subset_union_right
  refine ⟨PLEquiv.ofInverse f gm hfPL hgPL (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    (fun y hy => ?_), fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
  · simp only [f]
    split_ifs with hR
    · exact ((hcup ▸ hHC y hR : hf y ∈ NY ∩ R)).1
    · rw [hNX'] at hy
      exact hy.resolve_left hR |>.1
  · simp only [gm]
    split_ifs with hC
    · exact hNX ▸ Or.inl (hHR y hC)
    · exact hNYNX hy
  · simp only [f, gm]
    by_cases hR : y ∈ R
    · rw [ite_eq_left hR, ite_eq_left (hHC y hR), hgf y hR]
    · rw [ite_eq_right hR, ite_eq_right fun h => hR (hCR h)]
  · simp only [f, gm]
    by_cases hC : y ∈ Cp
    · rw [ite_eq_left hC, ite_eq_left (hHR y hC), hfg y hC]
    · rw [ite_eq_right hC]
      have : y ∉ R := fun hR => hC (hcup ▸ ⟨hy, hR⟩)
      rw [ite_eq_right this]
  · show f y = y
    simp only [f, ite_eq_right hy]
  · show f y ∈ R
    simp only [f, ite_eq_left hy]
    exact hCR (hHC y hy)
  · show ((∀ c, g c (f y) = 0) ↔ _)
    by_cases hR : (y : E) ∈ R
    · simp only [f, ite_eq_left hR]
      exact hfg' y hR
    · simp only [f, ite_eq_right hR]

end TopComb
