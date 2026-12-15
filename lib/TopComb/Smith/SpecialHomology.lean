module

public import TopComb.Smith.Sequence

@[expose] public section

/-!
# The special Smith group `H^σ` and the orbit space

Bredon, *Introduction to Compact Transformation Groups*, Section III.3, (3.4) and (3.5)
(p. 124). Let `G` of prime order `p` act regularly on `K`, `L ⊆ K` invariant, `K* = K/G`, and
let `K^G ∪ L*` be the image in `K*` of the subcomplex `K^G ∪ L` of `K`
(`Smith.fixedSupSubcomplex`; the book identifies `K^G` with its copy in `K*`). Then:

* `σ : C(K, L) → C(K, L)` has the same kernel as the composition
  `C(K, L) → C(K, K^G ∪ L) → C(K*, K^G ∪ L*)` (`Smith.quotientFixedChainMap`), and the images are
  isomorphic, as chain complexes, via `σ c ↦ π j (c)` (`Smith.sigmaChainIso`):
  `σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)`.
* **(3.4)**: `H^σ(K, L; 𝔽_p) ≅ H(K*, K^G ∪ L*; 𝔽_p)` (`Smith.smithHomologySigmaIso`).
* **(3.5)**: the ladder from the Smith sequence for `ρ = σ` to the sequence of the triple
  `(K*, K^G ∪ L*, L*)` commutes (`Smith.smithSquare_3_5_left`, `Smith.smithSquare_3_5_right`);
  the bottom row `0 → C(K^G, L^G) → C(K*, L*) → C(K*, K^G ∪ L*) → 0` is short exact
  (`Smith.quotientTripleShortComplex_shortExact`), with `C(K^G ∪ L*, L*)` identified with
  `C(K^G, L^G)` through the orbit map (the excision used on p. 132).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Subcomplex

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι]

variable (G) in
/-- The subcomplex `K^G ∪ L` of `K` (faces of `K` fixed pointwise, and faces of `L`). Its image
in `K* = K/G` is the subcomplex `K^G ∪ L*` of Bredon, p. 124. -/
def fixedSupSubcomplex (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι :=
  fixedSubcomplex G K.toPreAbstractSimplicialComplex ⊔ L

theorem mem_fixedSupSubcomplex {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} {s : Finset ι} :
    s ∈ fixedSupSubcomplex G K L ↔ (s ∈ K ∧ ∀ v ∈ s, ∀ g : G, g • v = v) ∨ s ∈ L :=
  Iff.rfl

theorem le_fixedSupSubcomplex {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} : L ≤ fixedSupSubcomplex G K L :=
  fun _ hs => Or.inr hs

theorem fixedSupSubcomplex_le {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} (hLK : L ≤ K.toPreAbstractSimplicialComplex) :
    fixedSupSubcomplex G K L ≤ K.toPreAbstractSimplicialComplex := by
  rintro s (⟨hs, _⟩ | hs)
  · exact hs
  · exact hLK hs

/-- `K^G ∪ L` is invariant. -/
instance (K : AbstractSimplicialComplex ι) [K.IsSimplicialAction G]
    (L : PreAbstractSimplicialComplex ι) [IsInvariant L G] :
    IsInvariant (fixedSupSubcomplex G K L) G where
  smul_mem g s hs := by
    rcases hs with ⟨hsK, hfix⟩ | hsL
    · left
      have : s.map ⟨(g • ·), MulAction.injective g⟩ = s := by
        ext v
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hav⟩ => by rw [← hav, hfix a ha g]; exact ha,
          fun hv => ⟨v, hv, hfix v hv g⟩⟩
      rw [this]; exact ⟨hsK, hfix⟩
    · exact Or.inr (IsInvariant.smul_mem g hsL)

end Subcomplex

section Cells

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {n p : ℕ}

omit [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
/-- A cell of `(K, L)` lies in `K^G ∪ L` iff `G` fixes it. -/
theorem cell_mem_fixedSupSubcomplex_iff (c : RelCell K L n) :
    c.cell.1.1 ∈ fixedSupSubcomplex G K L ↔ c ∈ MulAction.fixedPoints G (RelCell K L n) := by
  constructor
  · rintro (⟨_, hfix⟩ | hL) h
    · refine RelCell.ext (RealizationCell.ext ?_)
      rw [RelCell.smul_cell_val]
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hav⟩ => by rw [← hav, hfix a ha h]; exact ha,
        fun hv => ⟨v, hv, hfix v hv h⟩⟩
    · exact absurd hL c.notMem
  · intro hc
    refine Or.inl ⟨c.cell.1.2, fun v hv h => ?_⟩
    refine (IsRegularAction.conditionA' (K := K) (G := G)).smul_eq_of_map_eq c.cell.1.2 ?_ v hv
    have := congrArg (fun c : RelCell K L n => c.cell.1.1) (hc h)
    simpa only [RelCell.smul_cell_val] using this

omit [LinearOrder ι] [IsRegularAction K G] [IsInvariant L G] [IsOrbitOrder G ι] in
variable (L) in
theorem quotientFixed_mapsTo :
    ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image (K.quotientProjSimplicialMap G) ∈ preQuotient G (fixedSupSubcomplex G K L) :=
  fun _ hs => quotientProjSimplicialMap_mapsTo (le_fixedSupSubcomplex hs)

/-- The composition `C(K, L) → C(K, K^G ∪ L) → C(K*, K^G ∪ L*)` of Bredon, p. 124. -/
def quotientFixedChainMap (R : Type*) [Ring R] (n : ℕ) :
    RelChain K L R n →ₗ[R]
      RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R n :=
  RelChain.map R (K.quotientProjSimplicialMap G) (quotientFixed_mapsTo L) n

/-- The chain map `C(K, L) → C(K*, K^G ∪ L*)`. -/
def quotientFixedChainComplexMap (R : Type*) [Ring R] :
    relChainComplex K L R ⟶
      relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R :=
  relChainComplexMap R (K.quotientProjSimplicialMap G) (quotientFixed_mapsTo L)

theorem quotientProj_face (c : RealizationCell K n) :
    (c.map (K.quotientProjSimplicialMap G)
      (strictMonoOn_quotientProj IsRegularAction.conditionA' c.1.2).injOn).1.1 =
        c.1.1.image (orbitQuotMk G) := by
  rw [RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  rfl

variable (hLK : L ≤ K.toPreAbstractSimplicialComplex)
include hLK

/-- The image cell in `(K*, K^G ∪ L*)` of a cell of `(K, L)` not fixed by `G`. -/
def quotientCell (c : RelCell K L n) (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)) :
    RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n :=
  ⟨c.cell.map (K.quotientProjSimplicialMap G)
    (strictMonoOn_quotientProj IsRegularAction.conditionA' c.cell.1.2).injOn, by
    rw [quotientProj_face, image_mem_preQuotient_iff (fixedSupSubcomplex_le hLK) c.cell.1.2,
      cell_mem_fixedSupSubcomplex_iff]
    exact hc⟩

theorem quotientCell_val (c : RelCell K L n)
    (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)) :
    (quotientCell hLK c hc).cell.1.1 = c.cell.1.1.image (orbitQuotMk G) :=
  quotientProj_face _

omit hLK in
theorem quotientFixedChainMap_single_of_mem (c : RelCell K L n)
    (hc : c ∈ MulAction.fixedPoints G (RelCell K L n)) (r : ZMod p) :
    quotientFixedChainMap (G := G) (ZMod p) n (single c r) = 0 := by
  rw [quotientFixedChainMap, RelChain.map_single_of_strictMonoOn _ _ c
    (strictMonoOn_quotientProj IsRegularAction.conditionA' c.cell.1.2)]
  refine RelChain.proj_single_of_mem ?_ r
  rw [quotientProj_face]
  exact quotientProjSimplicialMap_mapsTo (K := K) ((cell_mem_fixedSupSubcomplex_iff c).mpr hc)

theorem quotientFixedChainMap_single (c : RelCell K L n)
    (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)) (r : ZMod p) :
    quotientFixedChainMap (G := G) (ZMod p) n (single c r) = single (quotientCell hLK c hc) r := by
  rw [quotientFixedChainMap, RelChain.map_single_of_strictMonoOn _ _ c
    (strictMonoOn_quotientProj IsRegularAction.conditionA' c.cell.1.2)]
  exact RelChain.proj_single_of_notMem (quotientCell hLK c hc).notMem r

omit hLK [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
theorem not_mem_fixedPoints_smul {c : RelCell K L n}
    (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)) (h : G) :
    h • c ∉ MulAction.fixedPoints G (RelCell K L n) := fun hhc => hc fun k => by
  have := hhc (h * k * h⁻¹)
  rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this

/-- Translates have the same image cell. -/
theorem quotientCell_smul (c : RelCell K L n)
    (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)) (h : G) :
    quotientCell hLK (h • c) (not_mem_fixedPoints_smul hc h) = quotientCell hLK c hc := by
  refine RelCell.ext (RealizationCell.ext ?_)
  rw [quotientCell_val, quotientCell_val, RelCell.smul_cell_val, Finset.map_eq_image,
    Finset.image_image]
  refine Finset.image_congr fun v _ => ?_
  exact Quotient.sound ⟨h, rfl⟩

/-- Cells with the same image cell are translates (Bredon, p. 117, for regular actions). -/
theorem exists_smul_of_quotientCell_eq {c c' : RelCell K L n}
    (hc : c ∉ MulAction.fixedPoints G (RelCell K L n))
    (hc' : c' ∉ MulAction.fixedPoints G (RelCell K L n))
    (h : quotientCell hLK c hc = quotientCell hLK c' hc') : ∃ k : G, c' = k • c := by
  have hv := congrArg (fun d : RelCell (K.quotient G) _ n => d.cell.1.1) h
  simp only [quotientCell_val] at hv
  obtain ⟨k, hk⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
    c.cell.1.2 c'.cell.1.2 hv
  refine ⟨k, RelCell.ext (RealizationCell.ext ?_)⟩
  rw [RelCell.smul_cell_val, Finset.map_eq_image, ← hk]
  rfl

/-- Every cell of `(K*, K^G ∪ L*)` is the image of a cell of `(K, L)`. -/
theorem exists_quotientCell_eq
    (d : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n) :
    ∃ (c : RelCell K L n) (hc : c ∉ MulAction.fixedPoints G (RelCell K L n)),
      quotientCell hLK c hc = d := by
  obtain ⟨σ, hσ, hσd⟩ := mem_quotient_iff_image.mp d.cell.1.2
  have hinj := (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hσ
  have hcard : σ.card = n + 1 := by
    rw [← Finset.card_image_of_injOn hinj, hσd]; exact d.cell.2
  have hσL' : σ ∉ fixedSupSubcomplex G K L := fun h => d.notMem (by
    rw [← hσd]
    exact quotientProjSimplicialMap_mapsTo (K := K) h)
  have hσL : σ ∉ L := fun h => hσL' (le_fixedSupSubcomplex h)
  let c : RelCell K L n := ⟨⟨⟨σ, hσ⟩, hcard⟩, hσL⟩
  have hc : c ∉ MulAction.fixedPoints G (RelCell K L n) := fun h =>
    hσL' ((cell_mem_fixedSupSubcomplex_iff c).mpr h)
  refine ⟨c, hc, RelCell.ext (RealizationCell.ext ?_)⟩
  rw [quotientCell_val]
  exact hσd

/-- A chosen lift of each cell of `(K*, K^G ∪ L*)`. -/
def quotientCellLift
    (d : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n) : RelCell K L n :=
  (exists_quotientCell_eq hLK d).choose

theorem quotientCellLift_not_mem
    (d : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n) :
    quotientCellLift hLK d ∉ MulAction.fixedPoints G (RelCell K L n) :=
  (exists_quotientCell_eq hLK d).choose_spec.choose

theorem quotientCell_quotientCellLift
    (d : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n) :
    quotientCell hLK (quotientCellLift hLK d) (quotientCellLift_not_mem hLK d) = d :=
  (exists_quotientCell_eq hLK d).choose_spec.choose_spec

theorem quotientCellLift_injective :
    Function.Injective (quotientCellLift (K := K) (L := L) (G := G) (n := n) hLK) :=
  fun d d' h => by
    rw [← quotientCell_quotientCellLift hLK d, ← quotientCell_quotientCellLift hLK d']
    congr 1

end Cells

section Sigma

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ}
  {g : G} {n : ℕ} (hLK : L ≤ K.toPreAbstractSimplicialComplex)

/-- The lift `C(K*, K^G ∪ L*) → C(K, L)` on the chosen cells. -/
def quotientLiftChainMap (n : ℕ) :
    RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) n →ₗ[ZMod p]
      RelChain K L (ZMod p) n :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (quotientCellLift hLK)

/-- `π' ∘ ℓ = id`. -/
theorem quotientFixedChainMap_comp_lift :
    quotientFixedChainMap (K := K) (L := L) (G := G) (ZMod p) n ∘ₗ quotientLiftChainMap hLK n =
      LinearMap.id := by
  refine lhom_ext fun d r => ?_
  rw [LinearMap.comp_apply, quotientLiftChainMap, lmapDomain_apply, mapDomain_single,
    quotientFixedChainMap_single hLK _ (quotientCellLift_not_mem hLK d),
    quotientCell_quotientCellLift, LinearMap.id_apply]

variable [Fact p.Prime] (hS : SmithHypotheses K p g)

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
include hS in
/-- `σ` of a cell depends only on its orbit. -/
theorem sigma_single_smul (c : RelCell K L n) (h : G) (r : ZMod p) :
    (tauChain p g n ^ (p - 1)) (single (h • c) r) = (tauChain p g n ^ (p - 1)) (single c r) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hS.card_eq]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite G
  rw [tauChain_eq_tauOp hS.mono, ← permOp_single,
    tauOp_pow_pred_permOp hS.mem_zpowers hS.card_eq]

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
include hS in
/-- `σ` kills fixed cells. -/
theorem sigma_single_of_mem (c : RelCell K L n)
    (hc : c ∈ MulAction.fixedPoints G (RelCell K L n)) (r : ZMod p) :
    (tauChain p g n ^ (p - 1)) (single c r) = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hS.card_eq]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite G
  rw [tauChain_eq_tauOp hS.mono]
  refine tauOp_pow_pred_of_mem_fixedChains hS.mem_zpowers hS.card_eq ?_
  rw [fixedChains, mem_supported]
  intro x hx
  rw [Finset.mem_coe] at hx
  rw [Finset.mem_singleton.mp (support_single_subset hx)]
  exact hc

include hS in
/-- `σ = σ ∘ ℓ ∘ π'`: `σ` factors through `C(K*, K^G ∪ L*)`. -/
theorem sigma_eq_comp :
    tauChain p g n ^ (p - 1) = (tauChain p g n ^ (p - 1)) ∘ₗ quotientLiftChainMap hLK n ∘ₗ
      quotientFixedChainMap (K := K) (L := L) (G := G) (ZMod p) n := by
  refine lhom_ext fun c r => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hc : c ∈ MulAction.fixedPoints G (RelCell K L n)
  · rw [quotientFixedChainMap_single_of_mem c hc, map_zero, map_zero,
      sigma_single_of_mem hS c hc]
  · rw [quotientFixedChainMap_single hLK c hc, quotientLiftChainMap, lmapDomain_apply,
      mapDomain_single]
    obtain ⟨k, hk⟩ := exists_smul_of_quotientCell_eq hLK hc (quotientCellLift_not_mem hLK _)
      (quotientCell_quotientCellLift hLK _).symm
    rw [hk, sigma_single_smul hS]

include hS in
/-- `σ ∘ ℓ` is injective: at the chosen lift of a cell `d`, `σ ℓ z` takes the value `z d`. -/
theorem sigma_lift_apply
    (z : RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) n)
    (d : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n) :
    (tauChain p g n ^ (p - 1)) (quotientLiftChainMap hLK n z) (quotientCellLift hLK d) = z d := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hS.card_eq]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite G
  rw [tauChain_eq_tauOp hS.mono, tauOp_pow_pred_apply hS.mem_zpowers hS.card_eq,
    Finset.sum_eq_single 1]
  · rw [one_smul, quotientLiftChainMap, lmapDomain_apply,
      mapDomain_apply_of_injective (quotientCellLift_injective hLK)]
  · intro h _ hh1
    rw [quotientLiftChainMap, lmapDomain_apply]
    by_cases hr : h • quotientCellLift hLK d ∈ Set.range (quotientCellLift (G := G) (n := n) hLK)
    · exfalso
      obtain ⟨d', hd'⟩ := hr
      have e1 : quotientCell hLK (h • quotientCellLift hLK d)
          (not_mem_fixedPoints_smul (quotientCellLift_not_mem hLK d) h) = d := by
        rw [quotientCell_smul hLK _ (quotientCellLift_not_mem hLK d),
          quotientCell_quotientCellLift]
      have e2 : quotientCell hLK (h • quotientCellLift hLK d)
          (not_mem_fixedPoints_smul (quotientCellLift_not_mem hLK d) h) = d' := by
        rw [← quotientCell_quotientCellLift hLK d']
        congr 1
        exact hd'.symm
      obtain rfl : d = d' := e1.symm.trans e2
      have hstab : h ∈ MulAction.stabilizer G (quotientCellLift hLK d) := hd'.symm
      rw [stabilizer_eq_bot_of_notMem hS.card_eq (quotientCellLift_not_mem hLK d),
        Subgroup.mem_bot] at hstab
      exact hh1 hstab
    · exact mapDomain_of_notMem_range _ _ hr
  · simp

include hS in
theorem sigma_lift_injective :
    Function.Injective ((tauChain p g n ^ (p - 1)) ∘ₗ quotientLiftChainMap (K := K) (L := L)
      (G := G) hLK n) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  ext d
  rw [← sigma_lift_apply hLK hS z d, LinearMap.comp_apply] at *
  rw [hz]; rfl

include hS in
theorem range_sigma_lift :
    LinearMap.range ((tauChain p g n ^ (p - 1)) ∘ₗ quotientLiftChainMap (K := K) (L := L)
      (G := G) hLK n) = smithChains p g (p - 1) n := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (LinearMap.congr_fun (sigma_eq_comp hLK hS) x).symm⟩

/-- `C_n(K*, K^G ∪ L*) ≅ σ C_n(K, L)`, `z ↦ σ ℓ z`; its inverse sends `σ c` to `π j(c)`. -/
def sigmaChainEquiv (n : ℕ) :
    RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) n ≃ₗ[ZMod p]
      smithChains (K := K) (L := L) p g (p - 1) n :=
  (LinearEquiv.ofInjective _ (sigma_lift_injective hLK hS)).trans
    (LinearEquiv.ofEq _ _ (range_sigma_lift hLK hS))

theorem sigmaChainEquiv_apply (n : ℕ)
    (z : RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) n) :
    (sigmaChainEquiv hLK hS n z : RelChain K L (ZMod p) n) =
      (tauChain p g n ^ (p - 1)) (quotientLiftChainMap hLK n z) :=
  rfl

/-- The inverse of `sigmaChainEquiv` sends `σ c` to the image of `c` (Bredon, p. 124:
`σ c ↦ π j(c)`). -/
theorem sigmaChainEquiv_symm_sigma (x : RelChain K L (ZMod p) n) :
    (sigmaChainEquiv hLK hS n).symm ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩ =
      quotientFixedChainMap (G := G) (ZMod p) n x := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [sigmaChainEquiv_apply]
  exact LinearMap.congr_fun (sigma_eq_comp hLK hS) x

include hS in
/-- `σ ℓ` commutes with the boundaries. -/
theorem boundary_sigma_lift (n : ℕ)
    (z : RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) (n + 1)) :
    RelChain.boundary (ZMod p) n ((tauChain p g (n + 1) ^ (p - 1))
        (quotientLiftChainMap hLK (n + 1) z)) =
      (tauChain p g n ^ (p - 1)) (quotientLiftChainMap hLK n (RelChain.boundary (ZMod p) n z)) := by
  rw [boundary_tauChain_pow]
  have h1 := LinearMap.congr_fun (sigma_eq_comp hLK hS (n := n))
    (RelChain.boundary (ZMod p) n (quotientLiftChainMap hLK (n + 1) z))
  rw [h1, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 2
  have h2 : RelChain.boundary (ZMod p) n (quotientFixedChainMap (G := G) (ZMod p) (n + 1)
      (quotientLiftChainMap hLK (n + 1) z)) = quotientFixedChainMap (ZMod p) n
        (RelChain.boundary (ZMod p) n (quotientLiftChainMap hLK (n + 1) z)) :=
    LinearMap.congr_fun (RelChain.boundary_comp_map (K.quotientProjSimplicialMap G)
      (quotientFixed_mapsTo L) n) _
  rw [← h2, ← LinearMap.comp_apply (quotientFixedChainMap (ZMod p) (n + 1)),
    quotientFixedChainMap_comp_lift, LinearMap.id_apply]

/-- **`σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)`** as chain complexes (Bredon, p. 124). -/
def sigmaChainIso :
    relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) ≅
      smithChainComplex K L p g (p - 1) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (sigmaChainEquiv hLK hS n).toModuleIso) (by
      rintro i j (rfl : j + 1 = i)
      rw [relChainComplex_d, smithChainComplex_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun z => Subtype.ext ?_
      exact boundary_sigma_lift hLK hS j z)

/-- **(3.4)** (Bredon, p. 124): `H^σ_n(K, L; 𝔽_p) ≅ H_n(K*, K^G ∪ L*; 𝔽_p)`. -/
def smithHomologySigmaIso (n : ℕ) :
    smithHomology K L p g (p - 1) n ≅
      (relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology
        n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (sigmaChainIso hLK hS).symm

end Sigma

section Triple

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {n : ℕ}
  (hLK : L ≤ K.toPreAbstractSimplicialComplex)

omit [LinearOrder ι] [IsRegularAction K G] [IsInvariant L G] [IsOrbitOrder G ι] in
theorem preQuotient_le_fixedSup :
    ∀ ⦃s⦄, s ∈ preQuotient G L →
      s.image (PreAbstractSimplicialComplex.SimplicialMap.id
        (K.quotient G).toPreAbstractSimplicialComplex) ∈
        preQuotient G (fixedSupSubcomplex G K L) := fun s hs => by
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_id, Finset.image_id]
  exact preQuotient_mono le_fixedSupSubcomplex hs

omit [LinearOrder ι] [IsRegularAction K G] [IsInvariant L G] [IsOrbitOrder G ι] in
variable (K L G) in
/-- The projection `C(K*, L*) → C(K*, K^G ∪ L*)` (the map `j` of (3.5)). -/
def quotientTripleProj (R : Type v) [Ring R] :
    relChainComplex (K.quotient G) (preQuotient G L) R ⟶
      relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R :=
  relChainComplexMap R (PreAbstractSimplicialComplex.SimplicialMap.id _) preQuotient_le_fixedSup

omit [LinearOrder ι] [IsRegularAction K G] [IsInvariant L G] [IsOrbitOrder G ι] in
/-- The projection `C(K*, L*) → C(K*, K^G ∪ L*)` forgets the cells of `K^G ∪ L*`. -/
theorem quotientTripleProj_apply (R : Type v) [Ring R]
    (x : RelChain (K.quotient G) (preQuotient G L) R n) :
    RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id _)
        (preQuotient_le_fixedSup (K := K) (L := L) (G := G)) n x =
      RelChain.proj R (preQuotient G (fixedSupSubcomplex G K L)) n (RelChain.incl R n x) := by
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun (lhom_ext fun d r => ?_) x
  have hm : StrictMonoOn (PreAbstractSimplicialComplex.SimplicialMap.id
      (K.quotient G).toPreAbstractSimplicialComplex) (↑d.cell.1.1 : Set _) := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_id]; exact strictMono_id.strictMonoOn _
  rw [RelChain.map_single_of_strictMonoOn _ _ d hm, LinearMap.comp_apply, RelChain.incl_single]
  congr 2
  exact RealizationCell.map_id _

/-- The bottom-left map of (3.5): `C(K^G, L^G) → C(K*, L*)`, the inclusion followed by the orbit
map; it identifies `C(K^G, L^G)` with `C(K^G ∪ L*, L*)`. -/
def quotientFixedInclusion (R : Type v) [Ring R] :
    relChainComplex (fixedComplex G K) (preFixedComplex G L) R ⟶
      relChainComplex (K.quotient G) (preQuotient G L) R :=
  fixedChainComplexMap G R ≫ quotientChainComplexMap R

/-- The image cell in `(K*, L*)` of a cell of `(K, L)`. -/
def quotientRelCell (c : RelCell K L n) : RelCell (K.quotient G) (preQuotient G L) n :=
  ⟨c.cell.map (K.quotientProjSimplicialMap G)
    (strictMonoOn_quotientProj IsRegularAction.conditionA' c.cell.1.2).injOn, by
    rw [quotientProj_face, image_mem_preQuotient_iff hLK c.cell.1.2]; exact c.notMem⟩

theorem quotientRelCell_val (c : RelCell K L n) :
    (quotientRelCell hLK c).cell.1.1 = c.cell.1.1.image (orbitQuotMk G) :=
  quotientProj_face _

theorem quotientChainMap_fixedChainMap_apply (R : Type v) [Ring R]
    (x : RelChain (fixedComplex G K) (preFixedComplex G L) R n) :
    quotientChainMap (G := G) R n (fixedChainMap G R n x) =
      Finsupp.mapDomain (quotientRelCell (G := G) hLK ∘ fixedCellMap G) x := by
  rw [← LinearMap.comp_apply, ← lmapDomain_apply (M := R) (R := R)]
  refine LinearMap.congr_fun (lhom_ext fun c r => ?_) x
  rw [LinearMap.comp_apply, fixedChainMap_single', quotientChainMap_single_of_regular R hLK,
    lmapDomain_apply, mapDomain_single]
  rfl

theorem quotientRelCell_fixedCellMap_injective :
    Function.Injective
      (quotientRelCell (G := G) hLK ∘ fixedCellMap G (K := K) (L := L) (n := n)) := by
  intro c c' h
  apply fixedCellMap_injective (G := G)
  have hv := congrArg (fun d : RelCell (K.quotient G) _ n => d.cell.1.1) h
  simp only [Function.comp_apply, quotientRelCell_val] at hv
  obtain ⟨k, hk⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
    (fixedCellMap G c).cell.1.2 (fixedCellMap G c').cell.1.2 hv
  have hfix : fixedCellMap G c ∈ MulAction.fixedPoints G (RelCell K L n) := by
    rw [← range_fixedCellMap IsRegularAction.conditionA']; exact ⟨c, rfl⟩
  rw [← hfix k]
  refine RelCell.ext (RealizationCell.ext ?_)
  rw [RelCell.smul_cell_val, Finset.map_eq_image, ← hk]
  rfl

/-- The cells of `(K*, L*)` lying in `K^G ∪ L*` are the images of the cells of `(K^G, L^G)`. -/
theorem range_quotientRelCell_fixedCellMap :
    Set.range (quotientRelCell (G := G) hLK ∘ fixedCellMap G (K := K) (L := L) (n := n)) =
      {d | d.cell.1.1 ∈ preQuotient G (fixedSupSubcomplex G K L)} := by
  ext d
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply, quotientRelCell_val]
    refine quotientProjSimplicialMap_mapsTo (K := K) ((cell_mem_fixedSupSubcomplex_iff _).mpr ?_)
    rw [← range_fixedCellMap IsRegularAction.conditionA']; exact ⟨c, rfl⟩
  · intro hd
    obtain ⟨σ, hσ, hσd⟩ := mem_preQuotient_iff.mp hd
    have hσd' : σ.image (orbitQuotMk G) = d.cell.1.1 := by
      rw [← Finset.coe_inj, Finset.coe_image]; exact hσd
    have hσK : σ ∈ K := fixedSupSubcomplex_le hLK hσ
    have hσL : σ ∉ L := fun h => d.notMem (by
      rw [← hσd']; exact quotientProjSimplicialMap_mapsTo (K := K) h)
    have hinj := (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hσK
    have hcard : σ.card = n + 1 := by
      rw [← Finset.card_image_of_injOn hinj, hσd']; exact d.cell.2
    let c : RelCell K L n := ⟨⟨⟨σ, hσK⟩, hcard⟩, hσL⟩
    have hc : c ∈ MulAction.fixedPoints G (RelCell K L n) := by
      rw [← cell_mem_fixedSupSubcomplex_iff]; exact hσ
    rw [← range_fixedCellMap IsRegularAction.conditionA'] at hc
    obtain ⟨c', hc'⟩ := hc
    refine ⟨c', RelCell.ext (RealizationCell.ext ?_)⟩
    rw [Function.comp_apply, quotientRelCell_val, hc']
    exact hσd'

/-- The cells of `(K^G, L^G)` go to cells of `K^G ∪ L*`. -/
theorem proj_incl_mapDomain_quotientRelCell (R : Type v) [Ring R]
    (x : RelChain (fixedComplex G K) (preFixedComplex G L) R n) :
    RelChain.proj R (preQuotient G (fixedSupSubcomplex G K L)) n
      (RelChain.incl R n (Finsupp.mapDomain (quotientRelCell (G := G) hLK ∘ fixedCellMap G) x)) =
        0 := by
  have h : (RelChain.proj R (preQuotient G (fixedSupSubcomplex G K L)) n ∘ₗ RelChain.incl R n) ∘ₗ
      Finsupp.lmapDomain R R (quotientRelCell (G := G) hLK ∘ fixedCellMap G (K := K) (L := L)
        (n := n)) = 0 := lhom_ext fun c r => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single,
      RelChain.incl_single, LinearMap.zero_apply]
    exact RelChain.proj_single_of_mem ((range_quotientRelCell_fixedCellMap hLK).subset ⟨c, rfl⟩) r
  exact LinearMap.congr_fun h x

include hLK in
/-- The bottom row of (3.5): `0 → C(K^G, L^G) → C(K*, L*) → C(K*, K^G ∪ L*) → 0`. -/
def quotientTripleShortComplex (R : Type v) [Ring R] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (quotientFixedInclusion (K := K) (L := L) (G := G) R)
    (quotientTripleProj K L G R) (by
      ext n : 1
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x : RelChain (fixedComplex G K) (preFixedComplex G L) R n) => ?_
      change RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id _)
        (preQuotient_le_fixedSup (K := K) (L := L) (G := G)) n
          (quotientChainMap (G := G) R n (fixedChainMap G R n x)) = 0
      rw [quotientTripleProj_apply, quotientChainMap_fixedChainMap_apply hLK]
      exact proj_incl_mapDomain_quotientRelCell hLK R x)

/-- **The sequence of the triple `(K*, K^G ∪ L*, L*)` is short exact** (with
`C(K^G ∪ L*, L*)` identified with `C(K^G, L^G)`). -/
theorem quotientTripleShortComplex_shortExact (R : Type v) [Ring R] :
    (quotientTripleShortComplex (K := K) (L := L) (G := G) hLK R).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  -- the cells of `(K*, L*)` not in `K^G ∪ L*`, as cells of `(K*, L*)`
  let incC : RelCell (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) n →
      RelCell (K.quotient G) (preQuotient G L) n := fun e =>
    ⟨e.cell, fun h => e.notMem (preQuotient_mono le_fixedSupSubcomplex h)⟩
  have hincC : Function.Injective incC := fun a b h => RelCell.ext (by
    have := congrArg RelCell.cell h; exact this)
  have hproj : ∀ (y : RelChain (K.quotient G) (preQuotient G L) R n) e,
      RelChain.proj R (preQuotient G (fixedSupSubcomplex G K L)) n (RelChain.incl R n y) e =
        y (incC e) := fun y e => by
    rw [RelChain.proj_apply, RelChain.incl, lmapDomain_apply]
    exact mapDomain_apply_of_injective RelCell.cell_injective y (incC e)
  refine ModuleCat.shortComplex_shortExact _
    (fun (y : RelChain (K.quotient G) (preQuotient G L) R n) => ?_) ?_ ?_
  · change RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id _)
        (preQuotient_le_fixedSup (K := K) (L := L) (G := G)) n y = 0 ↔
      y ∈ Set.range (fun x : RelChain (fixedComplex G K) (preFixedComplex G L) R n =>
        quotientChainMap (G := G) R n (fixedChainMap G R n x))
    simp_rw [quotientChainMap_fixedChainMap_apply hLK]
    rw [quotientTripleProj_apply]
    have hrange : Set.range (fun x : RelChain (fixedComplex G K) (preFixedComplex G L) R n =>
        Finsupp.mapDomain (quotientRelCell (G := G) hLK ∘ fixedCellMap G) x) =
        (Finsupp.supported R R {d : RelCell (K.quotient G) (preQuotient G L) n |
          d.cell.1.1 ∈ preQuotient G (fixedSupSubcomplex G K L)} :
          Set (RelChain (K.quotient G) (preQuotient G L) R n)) := by
      rw [← range_quotientRelCell_fixedCellMap hLK]
      have := Finsupp.lmapDomain_supported R R
        (quotientRelCell (G := G) hLK ∘ fixedCellMap G (K := K) (L := L) (n := n)) Set.univ
      rw [Finsupp.supported_univ, Set.image_univ, Submodule.map_top] at this
      rw [← this, LinearMap.coe_range]
      rfl
    rw [hrange, SetLike.mem_coe, mem_supported]
    constructor
    · intro h0 d hd
      by_contra hdL
      have := DFunLike.congr_fun h0 ⟨d.cell, hdL⟩
      rw [hproj, Finsupp.zero_apply] at this
      exact (Finsupp.mem_support_iff.mp hd) this
    · intro hsupp
      ext e
      rw [hproj, Finsupp.zero_apply]
      exact Finsupp.notMem_support_iff.mp fun h => e.notMem (hsupp h)
  · change Function.Injective (fun x : RelChain (fixedComplex G K) (preFixedComplex G L) R n =>
      quotientChainMap (G := G) R n (fixedChainMap G R n x))
    simp_rw [quotientChainMap_fixedChainMap_apply hLK]
    exact Finsupp.mapDomain_injective (quotientRelCell_fixedCellMap_injective hLK)
  · rintro (y : RelChain (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R n)
    refine ⟨Finsupp.mapDomain incC y, ?_⟩
    change RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id _)
        (preQuotient_le_fixedSup (K := K) (L := L) (G := G)) n _ = y
    rw [quotientTripleProj_apply]
    ext e
    rw [hproj, mapDomain_apply_of_injective hincC]

end Triple

section Ladder

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G} (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hS : SmithHypotheses K p g)

omit [IsOrbitOrder G ι] in
/-- **(3.5), left square** (Bredon, p. 124): `π ∘ (incl + incl) = (π ∘ incl) ∘ (0 + 1)` on
`τ C(K, L) ⊕ C(K^G, L^G)`; the orbit map kills `τ C(K, L)`. -/
theorem smithSquare_3_5_left :
    smithSumInclusion (K := K) (L := L) (p := p) g (p - (p - 1)) ≫
        quotientChainComplexMap (G := G) (ZMod p) =
      prodChainComplex.snd _ _ ≫ quotientFixedInclusion (ZMod p) := by
  have hp := (Fact.out : p.Prime).one_lt
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : smithChains (K := K) (L := L) p g (p - (p - 1)) n ×
    RelChain (fixedComplex G K) (preFixedComplex G L) (ZMod p) n) => ?_
  change quotientChainMap (ZMod p) n ((x.1 : RelChain K L (ZMod p) n) +
      fixedChainMap G (ZMod p) n x.2) = quotientChainMap (ZMod p) n (fixedChainMap G (ZMod p) n x.2)
  rw [map_add, add_eq_right]
  obtain ⟨w, hw⟩ := x.1.2
  rw [← hw]
  obtain ⟨k, hk⟩ : ∃ k, p - (p - 1) = k + 1 := ⟨0, by omega⟩
  rw [hk, pow_succ', mul_apply_eq_comp]
  change quotientChainMap (ZMod p) n ((1 - chainRep (ZMod p) n g) _) = 0
  have hπ := LinearMap.congr_fun (quotientChainMap_comp_chainRep (K := K) (L := L) (G := G)
    (ZMod p) g n) ((tauChain p g n ^ k) w)
  rw [LinearMap.comp_apply] at hπ
  rw [LinearMap.sub_apply, map_sub, one_apply_eq_self, hπ, sub_self]

include hS in
/-- **(3.5), right square** (Bredon, p. 124): `(σC ≅ C(K*, K^G ∪ L*)) ∘ σ = j ∘ π`. -/
theorem smithSquare_3_5_right :
    smithProjection (K := K) (L := L) (p := p) g (p - 1) ≫ (sigmaChainIso hLK hS).inv =
      quotientChainComplexMap (G := G) (ZMod p) ≫ quotientTripleProj K L G (ZMod p) := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : RelChain K L (ZMod p) n) => ?_
  change (sigmaChainEquiv hLK hS n).symm ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩ = _
  rw [sigmaChainEquiv_symm_sigma]
  change _ = RelChain.map (ZMod p) _ preQuotient_le_fixedSup n
    (RelChain.map (ZMod p) (K.quotientProjSimplicialMap G) quotientProjSimplicialMap_mapsTo n x)
  rw [← LinearMap.comp_apply, ← RelChain.map_comp _ _ _ _ (fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.id_comp]; exact quotientFixed_mapsTo L hs)]
  simp only [PreAbstractSimplicialComplex.SimplicialMap.id_comp]
  rfl

end Ladder

end TopComb.Smith
