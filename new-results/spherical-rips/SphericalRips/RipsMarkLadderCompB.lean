import SphericalRips.RipsMarkLadderComp
import SphericalRips.RipsMarkLadderTetra
import SphericalRips.RipsMarkedNine
import SphericalRips.RipsPentNoPent

/-!
# The absolute comparisons of the marked ladders (law-space side)

Manuscript, Section `sec:marked`, proof of Theorem `thm:marked`. The law spaces of the three
ladders are `B₅ = B_6(r₅)` (`BFive`), `B₇ = B_8(r₇)` (`BSeven`) and `B₉ = B'_{10}(r₉)` with no
pair-covering set of `7` points (`BNine`), with the subspaces `B⁰₅` (pentagon-free laws),
`B⁰₇` (`condSeven`) and `B⁰₉` (`condNine`).

* `qFive : Q₃ → B⁰₅`, uniform laws on regular tetrahedra: a homology isomorphism
  (`bijective_qFive`; `R⁰ ∘ q = id` and `R⁰` is a homotopy equivalence, Proposition
  `prop:nopent`).
* `bSeven : B₅ → B⁰₇` (padding, then the descent `B_8(r₅) → B^{(7)}_8(r₇)` of Proposition
  `prop:third`) and `bNine : B₇ → B⁰₉` (padding, then `B_{10}(r₇) → B^{(9)}_{10}(r₉)` of
  Proposition `prop:fourth`): homology isomorphisms (`bijective_bSeven`, `bijective_bNine`).
* `tetra_eq`: the composite `Q₃ → B⁰₅ ⊆ B₅ → B⁰₇ ⊆ B₇` is the regular-tetrahedron map
  `tetraSeven`.

All identities between laws at different levels and label numbers are proved on keys
(`BLaw.eq_of_key_eq`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real Finset
open TopComb.CriticalSphere.RegularFrame TopComb.Rips.Plateau

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw (padIter key_padIter)

/-! ### Keys -/

theorem key_forgetC {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (q : BLaw m N α C) :
    (forgetC q).key = q.key := by
  induction q using BLaw.ind with
  | h z => rfl

theorem key_cond {m N : ℕ} {α : ℝ} {C C' : Finset (Eu m) → Prop}
    (h : ∀ x ∈ bandTup m (Fin N) α, C (univ.image x) → C' (univ.image x)) (q : BLaw m N α C) :
    (BLaw.cond h q).key = q.key := by
  induction q using BLaw.ind with
  | h z => rfl

/-! ### The spaces -/

/-- `B₅ = B_6(r₅)`. -/
abbrev BFive : Type := TLaw 3 6 (αs 1)

/-- The pentagon-free laws `B⁰₅ ⊆ B₅`. -/
abbrev B0Five : Set BFive := Set.range (forgetC : C(BLaw 3 6 (αs 1) PentFreePts, BFive))

/-- `B₇ = B_8(r₇)`. -/
abbrev BSeven : Type := TLaw 3 8 α7

/-- `B⁰₇ ⊆ B₇`: no pair-covering set of `8` points. -/
abbrev B0Seven : Set BSeven := Set.range (forgetC : C(BLaw 3 8 α7 condSeven, BSeven))

/-- `B₉ = B'_{10}(r₉)`: no pair-covering set of `7` points. -/
abbrev BNine : Type := BLaw 3 10 α9 (NoPairCov 7)

/-- `B⁰₉ ⊆ B₉`: also no pair-covering set of `10` points. -/
abbrev B0Nine : Set BNine := Set.range (forgetRel relCond_nonagon : C(BLaw 3 10 α9 condNine, BNine))

theorem bandParam_αs1 : BandParam 3 (αs 1) := bandParam_αs 1

theorem isEmbedding_forgetC_five :
    IsEmbedding (forgetC : C(BLaw 3 6 (αs 1) PentFreePts, BFive)) :=
  (isClosedEmbedding_forgetC bandParam_αs1 (cAdm_pentFree bandParam_αs1).cClosed).isEmbedding

theorem isEmbedding_forgetC_seven :
    IsEmbedding (forgetC : C(BLaw 3 8 α7 condSeven, BSeven)) :=
  (isClosedEmbedding_forgetC bandParam_seven cAdm_seven.cClosed).isEmbedding

theorem isEmbedding_forgetRel_nine :
    IsEmbedding (forgetRel relCond_nonagon : C(BLaw 3 10 α9 condNine, BNine)) := by
  have := compactSpace_bLaw bandParam_nine (cAdm_nine (N := 10)).cClosed
  have : T2Space BNine := inferInstance
  refine ((forgetRel relCond_nonagon).continuous.isClosedEmbedding fun a b h => ?_).isEmbedding
  apply forgetC_injective (C := condNine)
  rw [← forgetC_forgetRel relCond_nonagon a, ← forgetC_forgetRel relCond_nonagon b, h]

/-! ### `Q₃ → B⁰₅` -/

theorem one_third_le_αs1 : 1 / (((2 : ℕ) : ℝ) + 1) ≤ αs 1 := by
  change (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) ≤ -cos (rStar 2)
  rw [← rP_five, cos_rP (by norm_num), neg_neg,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = aP 3 by rw [aP_three]; norm_num]
  exact (aP_lt_aP (by norm_num) (by norm_num)).le

theorem pentFree_simplexTup (b : LabelledSimplex 2 (Fin (2 + 2))) :
    PentFreePts (univ.image (simplexTup (N := 6) b).1) := by
  intro T hT hcard
  exfalso
  have h4 : (univ.image (simplexTup (N := 6) b).1).card ≤ 4 := by
    calc (univ.image (simplexTup (N := 6) b).1).card
        ≤ (univ.image fun i : Fin (2 + 2) => (b.vertex i : Eu 3)).card := by
          apply card_le_card
          intro v hv
          obtain ⟨j, -, rfl⟩ := mem_image.1 hv
          obtain ⟨i, hi⟩ := exists_vertex_simplexTup b j
          exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
      _ ≤ 4 := card_image_le.trans (by simp)
  have := card_le_card hT
  omega

/-- Uniform laws on inscribed regular tetrahedra, as labelled pentagon-free laws. -/
def simplexLabPF : C(LabelledSimplex 2 (Fin (2 + 2)), BalLab 3 6 (αs 1) PentFreePts) :=
  ⟨fun b => ⟨simplexTup b, (simplexTup_mem (by norm_num) one_third_le_αs1 b).1,
    pentFree_simplexTup b, (simplexTup_mem (by norm_num) one_third_le_αs1 b).2.2⟩,
    continuous_simplexTup.subtype_mk _⟩

/-- **`Q₃ → B⁰₅`** on the space of uniform regular-simplex laws. -/
def simplexInclPF : C(SimplexSpace 2, BLaw 3 6 (αs 1) PentFreePts) :=
  (isQuotientMap_law 2).lift (f := lawMap 2)
    ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab 3 6 (αs 1) PentFreePts, _)).comp simplexLabPF)
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr (lawKey_simplexTup_eq (by norm_num) h)

theorem simplexInclPF_law (b : LabelledSimplex 2 (Fin (2 + 2))) :
    simplexInclPF (LabelledSimplex.law (card_fin_vert 2) b) = BLaw.mk (simplexLabPF b) :=
  DFunLike.congr_fun ((isQuotientMap_law 2).lift_comp (f := lawMap 2)
    ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab 3 6 (αs 1) PentFreePts, _)).comp simplexLabPF)
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr (lawKey_simplexTup_eq (by norm_num) h)) b

theorem recZero_simplexInclPF :
    (recZero (n := 2) bandParam_αs1).comp simplexInclPF = ContinuousMap.id _ := by
  ext1 P
  obtain ⟨b, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert 2) P
  rw [ContinuousMap.comp_apply, simplexInclPF_law, recZero_mk]
  exact recF_simplexTup bandParam_αs1 (by norm_num) b _ rfl

theorem bijective_hs_id {X : Type} [TopologicalSpace X] (k : ℕ) :
    Function.Bijective (hs (TopCat.ofHom (ContinuousMap.id X)) k).hom := by
  have : hs (TopCat.ofHom (ContinuousMap.id X)) k = 𝟙 _ := by
    change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) Rz k = _
    rw [CategoryTheory.Functor.map_id]
    exact SSet.homologyMap_id _ _ _
  rw [this]
  exact Function.bijective_id

theorem bijective_simplexInclPF (k : ℕ) :
    Function.Bijective (hs (TopCat.ofHom simplexInclPF) k).hom := by
  obtain ⟨e, he⟩ := recZero_homotopyEquiv (n := 2) (b := rStar 2) le_rfl
    (zeta_lt_rStar (by norm_num)) (rStar_lt_zeta_pred (by norm_num)) (N := 6) (by norm_num)
  have hR := bijective_hs_of_hequiv e k
  rw [he] at hR
  refine bijective_hs_of_comp (b := recZero (n := 2) bandParam_αs1) ?_ hR
  rw [recZero_simplexInclPF]
  exact bijective_hs_id k

/-- The homeomorphism `Q₃ ≅` uniform regular-simplex laws, as a continuous map. -/
def qLaw : C(Q3, SimplexSpace 2) :=
  ⟨simplexModuliHomeomorph 2, (simplexModuliHomeomorph 2).continuous⟩

/-- **`q : Q₃ → B⁰₅`**, uniform laws on regular tetrahedra. -/
def qFive : C(Q3, B0Five) :=
  coRes ((forgetC : C(BLaw 3 6 (αs 1) PentFreePts, BFive)).comp (simplexInclPF.comp qLaw))
    (S := Set.range forgetC) fun x => ⟨simplexInclPF.comp qLaw x, rfl⟩

theorem bijective_qFive (k : ℕ) : Function.Bijective (hs (TopCat.ofHom qFive) k).hom :=
  bijective_hs_coRes isEmbedding_forgetC_five _ k
    (bijective_hs_comp (bijective_hs_of_homeo (simplexModuliHomeomorph 2) k)
      (bijective_simplexInclPF k))

/-! ### `B₅ → B⁰₇` and `B₇ → B⁰₉` -/

theorem padIter_two_eq {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α) :
    padIter (N := N) (C := C) hα 2 = (BLaw.pad hα).comp (BLaw.pad hα) := by
  ext1 q; rfl

/-- `B₅ → B^{(7)}_8(r₇)`: padding by two labels, then the descent of Proposition `prop:third`. -/
def bSevenRaw : C(BFive, BLaw 3 8 α7 condSeven) :=
  (compSeven 8).comp (padIter (N := 6) bandParam_αs1 2)

theorem hequiv_bSevenRaw :
    ∃ e : ContinuousMap.HomotopyEquiv BFive (BLaw 3 8 α7 condSeven), e.toFun = bSevenRaw := by
  have h1 := exists_homotopyEquiv_pad_rStar (k := 1) le_rfl (N := 6) (by norm_num)
  have h2 := exists_homotopyEquiv_pad_rStar (k := 1) le_rfl (N := 7) (by norm_num)
  have h12 := CircLaw.hequiv_comp h1 h2
  rw [← padIter_two_eq] at h12
  exact CircLaw.hequiv_comp h12 (exists_hequiv_compSeven 8)

/-- **`b : B₅ → B⁰₇`.** -/
def bSeven : C(BFive, B0Seven) :=
  coRes ((forgetC : C(BLaw 3 8 α7 condSeven, BSeven)).comp bSevenRaw)
    (S := Set.range forgetC) fun x => ⟨bSevenRaw x, rfl⟩

theorem bijective_bSeven (k : ℕ) : Function.Bijective (hs (TopCat.ofHom bSeven) k).hom := by
  obtain ⟨e, he⟩ := hequiv_bSevenRaw
  have h := bijective_hs_of_hequiv e k
  rw [he] at h
  exact bijective_hs_coRes isEmbedding_forgetC_seven _ k h

/-- `B₇ → B^{(9)}_{10}(r₉)`: padding by two labels, then the inclusion of Proposition
`prop:fourth`. -/
def bNineRaw : C(BSeven, BLaw 3 10 α9 condNine) :=
  (compNine 10).comp (padIter (N := 8) bandParam_seven 2)

theorem hequiv_bNineRaw :
    ∃ e : ContinuousMap.HomotopyEquiv BSeven (BLaw 3 10 α9 condNine), e.toFun = bNineRaw := by
  have h12 := CircLaw.hequiv_comp (exists_pad_seven 8 le_rfl) (exists_pad_seven 9 (by norm_num))
  rw [← padIter_two_eq] at h12
  exact CircLaw.hequiv_comp h12 (exists_hequiv_compNine 10)

/-- **`b : B₇ → B⁰₉`.** -/
def bNine : C(BSeven, B0Nine) :=
  coRes ((forgetRel relCond_nonagon : C(BLaw 3 10 α9 condNine, BNine)).comp bNineRaw)
    (S := Set.range (forgetRel relCond_nonagon)) fun x => ⟨bNineRaw x, rfl⟩

theorem bijective_bNine (k : ℕ) : Function.Bijective (hs (TopCat.ofHom bNine) k).hom := by
  obtain ⟨e, he⟩ := hequiv_bNineRaw
  have h := bijective_hs_of_hequiv e k
  rw [he] at h
  exact bijective_hs_coRes isEmbedding_forgetRel_nine _ k h

/-! ### The regular-tetrahedron map -/

theorem key_compSeven {N : ℕ} (q : BLaw 3 N (-cos (rStar (1 + 1))) fun _ => True) :
    (compSeven N q).key = q.key := by
  simp only [compSeven, ContinuousMap.comp_apply]
  rw [BLaw.key_mono, ContinuousMap.coe_mk]
  change (BLaw.cond _ _).key = _
  rw [key_cond, BLaw.key_mono]

theorem key_simplexInclPF (b : LabelledSimplex 2 (Fin (2 + 2))) :
    (simplexInclPF (LabelledSimplex.law (card_fin_vert 2) b)).key =
      (simplexIncl (n := 2) (N := 8) (by norm_num) one_third_le_α7
        (LabelledSimplex.law (card_fin_vert 2) b)).key := by
  rw [simplexInclPF_law, simplexIncl_law, BLaw.key_mk, BLaw.key_mk]
  exact lawKey_eq_of_lawFun_eq' fun f =>
    (sum_simplexTup (N := 6) (by norm_num) b (fun a => a.2 * f a) fun _ => zero_mul _).trans
      (sum_simplexTup (N := 8) (by norm_num) b (fun a => a.2 * f a) fun _ => zero_mul _).symm

/-- **The composite `Q₃ → B⁰₅ ⊆ B₅ → B⁰₇ ⊆ B₇` is the regular-tetrahedron map `j`.** -/
theorem tetra_eq :
    (valMap B0Seven).comp (bSeven.comp ((valMap B0Five).comp qFive)) = tetraSeven := by
  ext1 x
  apply BLaw.eq_of_key_eq
  obtain ⟨b, hb⟩ := LabelledSimplex.law_surjective (card_fin_vert 2) (qLaw x)
  change (forgetC (compSeven 8 (padIter bandParam_αs1 2 (forgetC (simplexInclPF (qLaw x)))))).key =
    (simplexIncl (n := 2) (N := 8) (by norm_num) one_third_le_α7 (qLaw x)).key
  rw [key_forgetC, key_compSeven, key_padIter, key_forgetC, ← hb, key_simplexInclPF]

end SphericalRips.MarkLadder
