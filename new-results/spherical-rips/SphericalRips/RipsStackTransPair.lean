import SphericalRips.RipsStackTransDisk

/-!
# The pentagon-free pairs at `r₅` and at `r₉`

Manuscript, proof of Proposition `prop:stacksphere`, first paragraph. Let `𝓑 = B^{(9)}_{10}(r₉)`
(`BB`) and `𝓑⁰ ⊆ 𝓑` its pentagon-free part, the laws carried by pentagon-free tuples (`BBzero`;
a pentagon-free set contains neither `Σ` nor the nonagon pyramid, since both carry equilibrium
stresses at `r₉ ∈ (ζ₂, ζ₁)`, Corollary `cor:nopentstat`, so pentagon-free laws lie in `𝓑`,
`pentFree_condNine`). At the level `r₅ = r*₂` let `B₅ = B_{10}(r₅)` (`B5`) and `B₅⁰` its
pentagon-free part (`B5zero`).

* `ιmap : B₅ → 𝓑` (the level inclusions), a map of pairs (`pairMapI`). It is an isomorphism on
  `H₁` and `H₂` (`ιmap_bijective`): it factors through descent equivalences and the rank-four
  attachment `B^{(7)}_{10}(r₇) ⊆ B_{10}(r₇)`, whose relative groups vanish below degree four. On
  the pentagon-free parts it is the level inclusion, a homotopy equivalence (`prop:nopent`). By
  the five lemma `H₂(B₅, B₅⁰) ≅ H₂(𝓑, 𝓑⁰)` (`isIso_pairMapI`).
* `attachMap : (B₅, B₅⁰) → (Y₃, Q₃)` is a homotopy equivalence on both spaces
  (`exists_homotopyEquiv_Yd`, `recZero_homotopyEquiv`), hence an isomorphism on relative
  homology (`isIso_pairMapA`). With `prop:Yhom` (`Yd.exists_Yd_two_int`) this gives
  **`exists_j5`**: there are `e : H₂(B₅) ≅ ℤ` and the class `φ₅ ∈ H₂(B₅, B₅⁰)` of a fibre of
  `D_*` (it maps to the fibre class of `Y₃`), of infinite order, such that the image of `y ∈ H₂(B₅)`
  in `H₂(B₅, B₅⁰)` is `(3 · e y) • φ₅`.
-/

noncomputable section

open CategoryTheory Topology TauCeti Module Finset
open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Law SphericalRips.Conn
open SphericalRips.Marked SphericalRips.S2Hom

namespace SphericalRips.StackTrans

/-! ### Maps of pairs between images of embeddings -/

section Sub

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [TopologicalSpace B]

/-- The homology map of a continuous map between types, as the map of singular simplicial sets. -/
theorem homologyMap_ofHom_eq (f : C(X, Y)) (n : ℕ) :
    (SSet.homologyMap (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom f)) Rz n).hom =
      ContinuousMap.singularHomologyMap ℤ n f := rfl

/-- **Restrictions to images of embeddings**: if `f ∘ iA = iB ∘ g` for embeddings `iA`, `iB` and
`g` induces a bijection on `Hₙ`, so does the restriction `range iA → range iB` of `f`. -/
theorem bijective_snd_ofSubsetMap (f : C(X, Y)) {iA : C(A, X)} {iB : C(B, Y)}
    (hA : IsEmbedding iA) (hB : IsEmbedding iB) (g : C(A, B)) (hfg : ∀ a, f (iA a) = iB (g a))
    (n : ℕ) (hg : Function.Bijective (ContinuousMap.singularHomologyMap ℤ n g))
    (hmaps : Set.MapsTo (_root_.TopCat.ofHom f) (Set.range iA) (Set.range iB)) :
    Function.Bijective (SSet.homologyMap (_root_.TopCat.toSSet.map (TopPair.Hom.snd
      (TopPair.ofSubsetMap (X := _root_.TopCat.of X) (Y := _root_.TopCat.of Y)
        (_root_.TopCat.ofHom f) hmaps))) Rz n).hom := by
  set eA := hA.toHomeomorph
  set eB := hB.toHomeomorph
  have hsnd : ∀ x, (TopPair.Hom.snd (TopPair.ofSubsetMap (X := _root_.TopCat.of X)
      (Y := _root_.TopCat.of Y) (_root_.TopCat.ofHom f) hmaps)).hom x =
      (((eB : C(B, Set.range iB)).comp g).comp (eA.symm : C(Set.range iA, A))) x := by
    intro x
    have hx : iA (eA.symm x) = x.1 := congrArg Subtype.val (eA.apply_symm_apply x)
    refine Subtype.ext ?_
    refine (TopPair.ofSubsetMap_snd_apply _ hmaps x).trans ?_
    change f x.1 = iB (g (eA.symm x))
    rw [← hx, hfg]
  have key : ContinuousMap.singularHomologyMap ℤ n (TopPair.Hom.snd (TopPair.ofSubsetMap
      (X := _root_.TopCat.of X) (Y := _root_.TopCat.of Y) (_root_.TopCat.ofHom f) hmaps)).hom =
      ContinuousMap.singularHomologyMap ℤ n
        (((eB : C(B, Set.range iB)).comp g).comp (eA.symm : C(Set.range iA, A))) :=
    congrArg _ (ContinuousMap.ext hsnd)
  have e1 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ n eA.symm.toHomotopyEquiv
  have e2 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ n eB.toHomotopyEquiv
  have hb : Function.Bijective (ContinuousMap.singularHomologyMap ℤ n
      (((eB : C(B, Set.range iB)).comp g).comp (eA.symm : C(Set.range iA, A)))) := by
    have : ⇑(ContinuousMap.singularHomologyMap ℤ n (((eB : C(B, Set.range iB)).comp g).comp
        (eA.symm : C(Set.range iA, A)))) = ContinuousMap.singularHomologyMap ℤ n (eB : C(B, _)) ∘
          ContinuousMap.singularHomologyMap ℤ n g ∘
            ContinuousMap.singularHomologyMap ℤ n (eA.symm : C(_, A)) := by
      funext x
      simp only [Function.comp_apply, ContinuousMap.singularHomologyMap_comp]
    rw [this]
    exact e2.comp (hg.comp e1)
  change Function.Bijective (ContinuousMap.singularHomologyMap ℤ n (TopPair.Hom.snd
    (TopPair.ofSubsetMap (X := _root_.TopCat.of X) (Y := _root_.TopCat.of Y)
      (_root_.TopCat.ofHom f) hmaps)).hom)
  rw [key]
  exact hb

end Sub

/-- A map in `ModuleCat ℤ` with bijective underlying map is an isomorphism. -/
theorem isIso_of_bijective {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) (h : Function.Bijective f.hom) :
    IsIso f :=
  (ConcreteCategory.isIso_iff_bijective f).2 h

/-! ### Pentagon-free laws at `r₉` lie in `𝓑` -/

theorem zeta_two_lt_nine : zeta 2 < rP 9 :=
  zeta_two_lt_seven.trans (rP_lt_rP (by norm_num) (by norm_num))

theorem nine_lt_zeta_one : rP 9 < zeta (2 - 1) := by
  have := seven_add_lt; simp only [add_sub_cancel] at this; exact this

/-- A congruent copy of a configuration carrying a nonzero stress at `r₉` is not pentagon-free
(Corollary `cor:nopentstat`). -/
theorem not_pentFree_of_copy {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {z : κ → Eu 3}
    (hz : z ∈ bandTup 3 κ (aP 9)) (hst : PosStressed z (aP 9)) {T : Finset (Eu 3)}
    (hT : IsCopyOf z T) : ¬ PentFreePts T := by
  obtain ⟨e, L, hL⟩ := hT
  have hTe : T = univ.image fun i => L.toLinearIsometry (z i) := by
    ext v
    simp only [mem_image, mem_univ, true_and, LinearIsometryEquiv.coe_toLinearIsometry]
    constructor
    · intro hv; exact ⟨e.symm ⟨v, hv⟩, by rw [hL, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; rw [hL]; exact (e i).2
  rw [hTe, pentFree_iso L.toLinearIsometry StackSphere.bandParam_aP_nine hz]
  intro hpf
  obtain ⟨w, hw, hdeg⟩ := hst
  have hc : -Real.cos (rP 9) = aP 9 := by rw [cos_rP (by norm_num), neg_neg]
  refine not_stationary_of_pentFree (n := 2) (by norm_num) zeta_two_lt_nine nine_lt_zeta_one z
    hz.1 (by rw [hc]; exact hz.2) (w := w) (by rw [hc]; exact hw) (posStressed_ne_zero hdeg) hpf

/-- **Pentagon-free laws at `r₉` have property `condNine`.** -/
theorem pentFree_condNine {N : ℕ} {x : Fin N → Eu 3} (hx : x ∈ bandTup 3 (Fin N) α9)
    (hpf : PentFreePts (univ.image x)) : condNine (univ.image x) := by
  obtain ⟨hu, hb⟩ := points_nine hx
  constructor
  · by_contra h
    obtain ⟨T, hTP, hT⟩ := (not_noPairCov_seven_iff hu hb).1 h
    exact not_pentFree_of_copy StackSphere.stack_mem_bandTup stack_posStressed hT
      (hereditary_pentFree T _ hTP hpf)
  · by_contra h
    obtain ⟨T, hTP, hT⟩ := (not_noPairCov_ten_iff hu hb).1 h
    have : Nonempty (Option (Fin 9)) := ⟨none⟩
    exact not_pentFree_of_copy ⟨pyramid_unit (by norm_num), pyramid_pairBound (by decide)
      (by norm_num)⟩ (pyramid_posStressed (by decide) (by norm_num)) hT
      (hereditary_pentFree T _ hTP hpf)

/-! ### Degree casts -/

section Cast

/-- Relative homology in two ways of writing the same degree. -/
def castH (P : TopPair.{0}) {n n' : ℕ} (h : n = n') : Hr P n ≃+ Hr P n' :=
  (eqToIso (congrArg (Hr P) h)).toLinearEquiv.toAddEquiv

theorem castH_map {P P' : TopPair.{0}} (f : P ⟶ P') {n n' : ℕ} (h : n = n') (x : Hr P n) :
    castH P' h (TopPair.singularHomologyMap f Rz n x) =
      TopPair.singularHomologyMap f Rz n' (castH P h x) := by
  subst h; rfl

theorem castH_smul (P : TopPair.{0}) {n n' : ℕ} (h : n = n') (k : ℤ) (x : Hr P n) :
    castH P h (k • x) = k • castH P h x := map_zsmul _ k x

end Cast

/-! ### The spaces and the pairs -/

/-- `B₅ = B_{10}(r₅)`, at the level `r₅ = r*₂`. -/
abbrev B5 : Type := TLaw 3 10 (αs 1)

/-- The pentagon-free laws at `r₅`. -/
abbrev B5P : Type := BLaw 3 10 (αs 1) PentFreePts

/-- The pentagon-free laws at `r₉`. -/
abbrev BBP : Type := BLaw 3 10 α9 PentFreePts

theorem bandParam_five : BandParam 3 (αs 1) := bandParam_αs 1

theorem αs_le_α7 : αs 1 ≤ α7 := le_rStar2_tFive.trans le_tFive_seven

theorem αs_le_α9 : αs 1 ≤ α9 := (αs_le_α7.trans le_seven_tSeven).trans le_tSeven_nine

/-- The inclusion of the pentagon-free laws at `r₉` in `𝓑`. -/
def cond9 : C(BBP, BB) := BLaw.cond fun _ hx hpf => pentFree_condNine hx hpf

theorem cClosed_pentFree_nine : CClosed 3 10 α9 PentFreePts :=
  (cAdm_pentFree bandParam_nine).cClosed

theorem cClosed_pentFree_five : CClosed 3 10 (αs 1) PentFreePts :=
  (cAdm_pentFree bandParam_five).cClosed

@[simp] theorem coe_balLabMono {m N : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop} (h : α ≤ α')
    (w : BalLab m N α C) :
    ((balLabMono h w : BalLab m N α' C) : (Fin N → Eu m) × (Fin N → ℝ)) = w.1 := rfl

@[simp] theorem coe_balLabCond {m N : ℕ} {α : ℝ} {C C' : Finset (Eu m) → Prop}
    (h : ∀ x ∈ bandTup m (Fin N) α, C (univ.image x) → C' (univ.image x)) (w : BalLab m N α C) :
    ((balLabCond h w : BalLab m N α C') : (Fin N → Eu m) × (Fin N → ℝ)) = w.1 := rfl

@[simp] theorem coe_forgetLab {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (w : BalLab m N α C) :
    ((forgetLab w : TLab m N α) : (Fin N → Eu m) × (Fin N → ℝ)) = w.1 := rfl

theorem cond9_injective : Function.Injective cond9 := by
  intro a b hab
  induction a using BLaw.ind with
  | h z =>
    induction b using BLaw.ind with
    | h z' =>
      simp only [cond9, BLaw.cond_mk] at hab
      have := BLaw.mk_eq_mk_iff.mp hab
      simp only [coe_balLabCond] at this
      exact BLaw.mk_eq_mk_iff.mpr this

theorem isClosedEmbedding_cond9 : IsClosedEmbedding cond9 := by
  have := compactSpace_bLaw bandParam_nine cClosed_pentFree_nine
  exact cond9.continuous.isClosedEmbedding cond9_injective

theorem isClosedEmbedding_forgetC5 : IsClosedEmbedding (forgetC : B5P → B5) :=
  isClosedEmbedding_forgetC bandParam_five cClosed_pentFree_five

/-- The pentagon-free part `𝓑⁰ ⊆ 𝓑`. -/
abbrev BBzero : Set BB := Set.range cond9

/-- The pentagon-free part `B₅⁰ ⊆ B₅`. -/
abbrev B5zero : Set B5 := Set.range (forgetC : B5P → B5)

/-- The pair `(𝓑, 𝓑⁰)`. -/
abbrev pairB : TopPair.{0} := TopPair.ofSubset (X := _root_.TopCat.of BB) BBzero

/-- The pair `(B₅, B₅⁰)`. -/
abbrev pair5 : TopPair.{0} := TopPair.ofSubset (X := _root_.TopCat.of B5) B5zero

/-- **The comparison map `B₅ → 𝓑`**: the level inclusions, through `B_{10}(r₇)`. -/
def ιmap : C(B5, BB) :=
  (compNine 10).comp ((forgetC : C(BLaw 3 10 α7 condSeven, TLaw 3 10 α7)).comp (compSeven 10))

theorem compSeven_apply (h : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tFive),
    True → condSeven (univ.image x)) (q : BLaw 3 10 (αs 1) fun _ => True) :
    compSeven 10 q = BLaw.mono le_tFive_seven (BLaw.cond h (BLaw.mono le_rStar2_tFive q)) := rfl

theorem compNine_apply (h : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tSeven),
    True → condNine (univ.image x)) (q : BLaw 3 10 α7 fun _ => True) :
    compNine 10 q = BLaw.mono le_tSeven_nine (BLaw.cond h (BLaw.mono le_seven_tSeven q)) := rfl

theorem ιmap_forgetC (z : B5P) : ιmap (forgetC z) = cond9 (BLaw.mono αs_le_α9 z) := by
  induction z using BLaw.ind with
  | h z =>
    have h7 : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tFive), True → condSeven (univ.image x) :=
      fun _ hx _ => condSeven_of_lt katzTiling (points_of_mem_bandTup hx).1 tFive_pos.le
        tFive_spec.2.2.2 (points_of_mem_bandTup hx).2
    have h9 : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tSeven), True → condNine (univ.image x) :=
      fun _ hx _ => condNine_of_lt katzTiling (points_of_mem_bandTup hx).1 tSeven_pos.le
        tSeven_spec.2 (points_of_mem_bandTup hx).2
    rw [ιmap, ContinuousMap.comp_apply, ContinuousMap.comp_apply, compSeven_apply h7,
      compNine_apply h9]
    simp only [forgetC_mk, BLaw.mono_mk, BLaw.cond_mk]
    rw [cond9, BLaw.cond_mk]
    apply BLaw.mk_eq_mk_iff.mpr
    rw [coe_balLabMono, coe_balLabCond, coe_balLabMono, coe_forgetLab, coe_balLabMono,
      coe_balLabCond, coe_balLabMono, coe_forgetLab, coe_balLabCond, coe_balLabMono]

/-- `ιmap` as a map of pairs `(B₅, B₅⁰) → (𝓑, 𝓑⁰)`. -/
def pairMapI : pair5 ⟶ pairB :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom ιmap) (by
    rintro _ ⟨z, rfl⟩; exact ⟨_, (ιmap_forgetC z).symm⟩)

/-! ### `ιmap` on homology -/

/-- The inclusion `Q → Q ∪_f D` is bijective on `Hⱼ` two below the rank. -/
theorem attIn_bijective {n : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Eu (n + 1)} (D : AttData (n + 1) α X) {Q : Type} [TopologicalSpace Q]
    (f : C(SStar D.inj, Q)) (hα : BandParam (n + 1) α) (j : ℕ)
    (hj : j + 1 < finrank ℝ (plane X)) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j (attIn (SStar D.inj) f)) := by
  have := (lowEquiv D f hα j hj).bijective
  convert this using 1
  funext x
  rw [lowEquiv_apply]
  change _ = ContinuousMap.singularHomologyMap ℤ j ⟨Subtype.val, continuous_subtype_val⟩
    (ContinuousMap.singularHomologyMap ℤ j ⟨attInHomeo D f, (attInHomeo D f).continuous⟩ x)
  rw [← ContinuousMap.singularHomologyMap_comp]
  rfl

/-- `forgetC : B^{(7)}_N(r₇) → B_N(r₇)` is bijective on `Hⱼ` for `j ≤ 2` (`N = 8`). -/
theorem forgetC_seven_bijective8 (j : ℕ) (hj : j ≤ 2) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 8 α7 condSeven, TLaw 3 8 α7))) := by
  obtain ⟨e, he⟩ := exists_hequiv_Y7
  have hc : e.toFun.comp forgetC = (attIn (SStar attData_seven.inj) fSeven).comp
      (eqvSeven 8 (by norm_num)).toFun := ContinuousMap.ext he
  have h1 := attIn_bijective attData_seven fSeven bandParam_seven j
    (by rw [finrank_plane_seven]; omega)
  have h2 :=
    ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j (eqvSeven 8 (by norm_num))
  have h3 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e
  have h4 : Function.Bijective (ContinuousMap.singularHomologyMap ℤ j e.toFun ∘
      ContinuousMap.singularHomologyMap ℤ j
        (forgetC : C(BLaw 3 8 α7 condSeven, TLaw 3 8 α7))) := by
    have : ContinuousMap.singularHomologyMap ℤ j e.toFun ∘
        ContinuousMap.singularHomologyMap ℤ j
          (forgetC : C(BLaw 3 8 α7 condSeven, TLaw 3 8 α7)) =
        ContinuousMap.singularHomologyMap ℤ j (attIn (SStar attData_seven.inj) fSeven) ∘
          ContinuousMap.singularHomologyMap ℤ j (eqvSeven 8 (by norm_num)).toFun := by
      funext x
      simp only [Function.comp_apply]
      rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp, hc]
    rw [this]; exact h1.comp h2
  exact (Function.Bijective.of_comp_iff' h3 _).1 h4

/-- Padding commutes with `forgetC`, so bijectivity on `Hⱼ` passes from `N` to `N + 1`. -/
theorem forgetC_seven_bijective_succ (N : ℕ) (hN : 8 ≤ N) (j : ℕ)
    (h : Function.Bijective (ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 N α7 condSeven, TLaw 3 N α7)))) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 (N + 1) α7 condSeven, TLaw 3 (N + 1) α7))) := by
  obtain ⟨p, hp⟩ := exists_pad_condSeven N (by omega)
  obtain ⟨q, hq⟩ := exists_pad_seven N hN
  have hc : (forgetC : C(BLaw 3 (N + 1) α7 condSeven, TLaw 3 (N + 1) α7)).comp p.toFun =
      q.toFun.comp forgetC := by
    rw [hp, hq]; ext z; exact forgetC_pad bandParam_seven z
  have hp' := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j p
  have hq' := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j q
  have : ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 (N + 1) α7 condSeven, TLaw 3 (N + 1) α7)) ∘
        ContinuousMap.singularHomologyMap ℤ j p.toFun =
      ContinuousMap.singularHomologyMap ℤ j q.toFun ∘ ContinuousMap.singularHomologyMap ℤ j
        (forgetC : C(BLaw 3 N α7 condSeven, TLaw 3 N α7)) := by
    funext x
    simp only [Function.comp_apply]
    rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp, hc]
  have h2 : Function.Bijective (ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 (N + 1) α7 condSeven, TLaw 3 (N + 1) α7)) ∘
        ContinuousMap.singularHomologyMap ℤ j p.toFun) := by
    rw [this]; exact hq'.comp h
  exact (Function.Bijective.of_comp_iff _ hp').1 h2

theorem forgetC_seven_bijective (j : ℕ) (hj : j ≤ 2) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j
      (forgetC : C(BLaw 3 10 α7 condSeven, TLaw 3 10 α7))) :=
  forgetC_seven_bijective_succ 9 (by norm_num) j
    (forgetC_seven_bijective_succ 8 le_rfl j (forgetC_seven_bijective8 j hj))

/-- **`ιmap : B₅ → 𝓑` is bijective on `Hⱼ` for `j ≤ 2`.** -/
theorem ιmap_bijective (j : ℕ) (hj : j ≤ 2) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j ιmap) := by
  obtain ⟨e₁, he₁⟩ := exists_hequiv_compSeven 10
  obtain ⟨e₂, he₂⟩ := exists_hequiv_compNine 10
  have h1 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e₁
  have h2 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e₂
  rw [he₁] at h1
  rw [he₂] at h2
  have : ⇑(ContinuousMap.singularHomologyMap ℤ j ιmap) =
      ContinuousMap.singularHomologyMap ℤ j (compNine 10) ∘
        ContinuousMap.singularHomologyMap ℤ j
          (forgetC : C(BLaw 3 10 α7 condSeven, TLaw 3 10 α7)) ∘
          ContinuousMap.singularHomologyMap ℤ j (compSeven 10) := by
    funext x
    simp only [Function.comp_apply, ιmap, ContinuousMap.singularHomologyMap_comp]
  rw [this]
  exact h2.comp ((forgetC_seven_bijective j hj).comp h1)

/-- **`H₂(B₅, B₅⁰) ≅ H₂(𝓑, 𝓑⁰)`** (five lemma). -/
theorem isIso_pairMapI : IsIso (TopPair.singularHomologyMap pairMapI Rz 2) := by
  have hsnd (j : ℕ) : IsIso (SSet.homologyMap (_root_.TopCat.toSSet.map
      (TopPair.Hom.snd pairMapI)) Rz j) := by
    obtain ⟨e, he⟩ := pentFree_descent (n := 2) (by norm_num) (a := rStar (1 + 1)) (b := rP 9)
      (zeta_lt_rStar (by norm_num)) (by rw [← rP_five]; exact (rP_lt_rP (by norm_num)
        (by norm_num)).le) nine_lt_zeta_one 10
    refine isIso_of_bijective _ (bijective_snd_ofSubsetMap ιmap
      isClosedEmbedding_forgetC5.isEmbedding isClosedEmbedding_cond9.isEmbedding
      (BLaw.mono αs_le_α9) ιmap_forgetC j ?_ _)
    have := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e
    rw [he] at this
    exact this
  have hfst (j : ℕ) (hj : j ≤ 2) : IsIso (SSet.homologyMap (_root_.TopCat.toSSet.map
      (TopPair.Hom.fst pairMapI)) Rz j) :=
    isIso_of_bijective _ (ιmap_bijective j hj)
  exact TopPair.isIso_singularHomologyMap_of_isIso Rz pairMapI 2 (hfst 2 le_rfl) (hsnd 2)
    (fun m hm => hfst m (by omega)) (fun m _ => hsnd m)

/-! ### The comparison with `Y₃` -/

/-- `Y₃ = Q₃ ∪_f D_*` (the space `Y_d` for `d = 3`). -/
abbrev Y3 : Type := Yd (k := 1) le_rfl

/-- The closed copy of `Q₃` in `Y₃`. -/
abbrev Q3 : Set Y3 := Set.range (attIn (SStarCrit 1) (fCrit le_rfl))

/-- The pair `(Y₃, Q₃)`. -/
abbrev pairY : TopPair.{0} := TopPair.ofSubset (X := _root_.TopCat.of Y3) Q3

/-- The homotopy equivalence `B₅ ≃ Y₃` of `thm:second` (`R⁰` on the pentagon-free laws). -/
def aMap : C(B5, Y3) :=
  attachMap (bandParam_αs 1) (critData 1) (critCond 1 le_rfl) (cAdm_pentFree (bandParam_αs 1))
    hereditary_pentFree (recZero (n := 1 + 1) (bandParam_αs 1)) (fCrit le_rfl)
    (fCrit_compat le_rfl 10)

theorem aMap_forgetC (z : B5P) :
    aMap (forgetC z) =
      attIn (SStarCrit 1) (fCrit le_rfl) (recZero (n := 1 + 1) (bandParam_αs 1) z) :=
  attachMap_forgetC _ _ _ _ _ _ _ _ z

/-- `aMap` as a map of pairs `(B₅, B₅⁰) → (Y₃, Q₃)`. -/
def pairMapA : pair5 ⟶ pairY :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom aMap) (by
    rintro _ ⟨z, rfl⟩; exact ⟨_, (aMap_forgetC z).symm⟩)

theorem aMap_bijective (j : ℕ) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ j aMap) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_Yd (k := 1) le_rfl (N := 10) (by norm_num)
  have := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e
  rw [he] at this
  exact this

/-- **`H₂(B₅, B₅⁰) ≅ H₂(Y₃, Q₃)`** (five lemma). -/
theorem isIso_pairMapA (n : ℕ) : IsIso (TopPair.singularHomologyMap pairMapA Rz n) := by
  have hsnd (j : ℕ) : IsIso (SSet.homologyMap (_root_.TopCat.toSSet.map
      (TopPair.Hom.snd pairMapA)) Rz j) := by
    obtain ⟨e, he⟩ := recZero_homotopyEquiv (n := 1 + 1) (N := 10) le_rfl
      (zeta_lt_rStar (by norm_num)) (rStar_lt_zeta_pred (by norm_num)) (by norm_num)
    refine isIso_of_bijective _ (bijective_snd_ofSubsetMap aMap
      isClosedEmbedding_forgetC5.isEmbedding
      (isClosedEmbedding_attIn _ _ (isClosed_sStar _ (critData 1).intPt)).isEmbedding
      (recZero (n := 1 + 1) (bandParam_αs 1)) aMap_forgetC j ?_ _)
    have := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ j e
    rw [he] at this
    exact this
  have hfst (j : ℕ) : IsIso (SSet.homologyMap (_root_.TopCat.toSSet.map
      (TopPair.Hom.fst pairMapA)) Rz j) :=
    isIso_of_bijective _ (aMap_bijective j)
  exact TopPair.isIso_singularHomologyMap_of_isIso Rz pairMapA n (hfst n) (hsnd n)
    (fun m _ => hfst m) (fun m _ => hsnd m)

/-- `Y₃`'s fibre has dimension two. -/
theorem two_eq_finrank : 2 = finrank ℝ (plane (critM 1)) := Conn.finrank_plane_eq 1

/-- **`H₂(Y₃, Q₃) ≅ ℤ`**, sending the fibre class to `1`. -/
def JY : Hr pairY 2 ≃+ ℤ :=
  (castH pairY two_eq_finrank).trans (attachTopEquivInt (attGrp (critM 1))
    (pRep (critM_injective 1)) (pGauge_pRep _) (isDiskGauge_pGauge _ (critM_hasIntPt 1))
    (Conn.isAttachment_Yd' le_rfl) det_pRep_pos_one)

/-- The fibre class of `Y₃` in degree two. -/
def fibY : Hr pairY 2 :=
  (castH pairY two_eq_finrank).symm (attachFibreClass (attGrp (critM 1))
    (pRep (critM_injective 1)) (pGauge_pRep _) (isDiskGauge_pGauge _ (critM_hasIntPt 1))
    (Conn.isAttachment_Yd' le_rfl))

theorem JY_fibY : JY fibY = 1 := by
  rw [JY, fibY, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact attachTopEquivInt_fibreClass _ _ _ _ _ _

theorem castH_π (P : TopPair.{0}) {n n' : ℕ} (h : n = n') (y : Mono.Hs P.fst n) :
    castH P h (P.singularHomologyπ Rz n y) =
      P.singularHomologyπ Rz n' ((eqToIso (congrArg (Mono.Hs P.fst) h)).hom y) := by
  subst h; rfl

/-- **`prop:Yhom` for `Y₃` in degree two**: the image of `y ∈ H₂(Y₃)` in `H₂(Y₃, Q₃) ≅ ℤ` is
`3 · eY y`. -/
theorem exists_JY_π : ∃ eY : Mono.Hs (_root_.TopCat.of Y3) 2 ≃+ ℤ,
    ∀ y, JY (pairY.singularHomologyπ Rz 2 y) = 3 * eY y := by
  obtain ⟨eY, heY⟩ := Yd.exists_Yd_two_int
  refine ⟨eY, fun y => ?_⟩
  rw [JY, AddEquiv.trans_apply]
  exact (congrArg _ (castH_π pairY two_eq_finrank y)).trans (heY y)

/-- **The relative group at `r₅`** (`prop:stacksphere`, first paragraph, at `t₀ = r₅`): there
are `e : H₂(B₅) ≅ ℤ` and the fibre class `φ ∈ H₂(B₅, B₅⁰)`, of infinite order, such that the image
of `y ∈ H₂(B₅)` is `(3 · e y) • φ`; a class whose image in `H₂(Y₃, Q₃) ≅ ℤ` is `±1` is `±φ`. -/
theorem exists_j5 : ∃ (e : Hz B5 2 ≃+ ℤ) (φ : Hr pair5 2),
    (∀ k : ℤ, k • φ = 0 → k = 0) ∧
    (∀ y, pair5.singularHomologyπ Rz 2 y = (3 * e y) • φ) ∧
    (∀ ψ : Hr pair5 2, (JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = 1 ∨
      JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = -1) → ψ = φ ∨ ψ = -φ) := by
  obtain ⟨eY, heY⟩ := exists_JY_π
  have hiso := isIso_pairMapA 2
  set aRel := TopPair.singularHomologyMap pairMapA Rz 2
  have hinj : Function.Injective aRel.hom := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
  have hsurj : Function.Surjective aRel.hom :=
    ((ConcreteCategory.isIso_iff_bijective _).1 hiso).2
  obtain ⟨φ, hφ⟩ := hsurj fibY
  have hJφ : JY (aRel φ) = 1 := by rw [← JY_fibY]; exact congrArg JY hφ
  have hJ (k : ℤ) : JY (aRel (k • φ)) = k := by
    rw [map_zsmul, map_zsmul, hJφ, smul_eq_mul, mul_one]
  let e : Hz B5 2 ≃+ ℤ := (AddEquiv.ofBijective _ (aMap_bijective 2)).trans eY
  refine ⟨e, φ, fun k hk => ?_, fun y => ?_, fun ψ hψ => ?_⟩
  · have := hJ k; rw [hk, map_zero, map_zero] at this; exact this.symm
  · apply hinj
    apply JY.injective
    change JY (aRel (pair5.singularHomologyπ Rz 2 y)) = JY (aRel ((3 * e y) • φ))
    rw [hJ]
    have hnat : aRel (pair5.singularHomologyπ Rz 2 y) =
        pairY.singularHomologyπ Rz 2 (ContinuousMap.singularHomologyMap ℤ 2 aMap y) :=
      (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality pairMapA Rz 2) y).symm
    rw [hnat]
    exact heY _
  · rcases hψ with h | h
    · left; apply hinj; apply JY.injective
      change JY (aRel ψ) = JY (aRel φ)
      rw [h, hJφ]
    · right; apply hinj; apply JY.injective
      change JY (aRel ψ) = JY (aRel (-φ))
      rw [h, map_neg, map_neg, hJφ]

end SphericalRips.StackTrans
