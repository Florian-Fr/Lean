import SphericalRips.RipsStackTransLoc

/-!
# Transport of the pentagonal facets and the proof of `prop:stacksphere`

Manuscript, proof of Proposition `prop:stacksphere`, second and third paragraphs.

* `law10`: the law, with ten labels, of a weighted six-tuple (the extra labels carry weight zero
  at the first point).
* For each pentagonal facet of `P_s` (the facet of `vₖ`, with its labeling `fk k`), a path `γ`
  inside the set `E` of pentagonal six-tuples of diameter at most `r₉` joins `Σ ∖ {vₖ}` to a
  labeled regular pentagonal pyramid `y` (`exists_joinedIn_pyramid`); the positive bases are
  constant along `γ`, and the radial maps of the polygons `P(γ t)` give a homotopy of maps of
  pairs `(D, ∂D) → (𝓑, 𝓑⁰)` (the boundary laws have at most five points) from the facet of `vₖ`
  composed with the law map of `∂P_s` to the radial map of `P(y)` (**`facet_class`**).
* `y` is a rotated relabeled copy of `X*₃` (Lemma `lem:attach` data `critCond`), so the radial
  map of `P(y)` is, after `B₅ ≃ Y₃`, a homeomorphism onto a fibre of `D_*`; its class is `±φ₅`
  (`pyr_class`).
* **`stackSphere_generator`**: `[∂P_s]` generates `H₂(𝓑) ≅ ℤ`: its image in `H₂(𝓑, 𝓑⁰)` is
  `Σₖ ±ι φ₅` (module `RipsStackTransLoc`), which is `±1` or `±3` times `ι φ₅`, and the image of
  `H₂(𝓑)` is `3ℤ · ι φ₅` (module `RipsStackTransPair`).
* **`stackSphereBoundary`**: the hypothesis `S2Hom.StackSphereBoundary` of the S² homology table
  holds: `∂₃ : H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)` is bijective.
-/

noncomputable section

open CategoryTheory Topology TauCeti Module Set
open SphericalRips.Law SphericalRips.AttHom SphericalRips.Attach SphericalRips.Marked
open SphericalRips.StackSphere

namespace SphericalRips.StackTrans

/-! ### Laws of weighted six-tuples with ten labels -/

/-- The point index of a label (the extra labels go to the first point). -/
def idx10 (i : Fin 10) : Fin 6 := if h : (i : ℕ) < 6 then ⟨i, h⟩ else 0

/-- Weights on six labels, extended by zero to ten labels. -/
def w10 (p : Fin 6 → ℝ) (i : Fin 10) : ℝ := if h : (i : ℕ) < 6 then p ⟨i, h⟩ else 0

theorem sum_w10 {M : Type*} [AddCommMonoid M] (x : Fin 6 → Eu 3) (p : Fin 6 → ℝ)
    (F : Eu 3 → ℝ → M) (hF : ∀ v, F v 0 = 0) :
    ∑ i : Fin 10, F (x (idx10 i)) (w10 p i) = ∑ j : Fin 6, F (x j) (p j) := by
  refine (Fin.sum_univ_add (a := 6) (b := 4) (fun i => F (x (idx10 i)) (w10 p i))).trans ?_
  have h2 : ∑ i : Fin 4, F (x (idx10 (Fin.natAdd 6 i))) (w10 p (Fin.natAdd 6 i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ ((Fin.natAdd 6 i : Fin 10) : ℕ) < 6 := by simp
    simp only [w10, this, dite_false, hF]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((Fin.castAdd 4 j : Fin 10) : ℕ) < 6 := by simp
  simp only [idx10, w10, this, dite_true]
  rfl

theorem w10_nonneg {p : Fin 6 → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin 10) : 0 ≤ w10 p i := by
  unfold w10; split_ifs; exacts [hp _, le_rfl]

theorem idx10_surjective : Function.Surjective idx10 := fun j =>
  ⟨⟨j, by omega⟩, by simp [idx10, j.2]⟩

theorem image_idx10 (x : Fin 6 → Eu 3) :
    Finset.univ.image (x ∘ idx10) = Finset.univ.image x := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩; obtain ⟨i, hi⟩ := idx10_surjective j; exact ⟨i, by rw [hi]⟩

theorem mem_balLab10 {α : ℝ} (hα : BandParam 3 α) {C : Finset (Eu 3) → Prop}
    {x : Fin 6 → Eu 3} (hx : x ∈ bandTup 3 (Fin 6) α) (hC : C (Finset.univ.image x))
    {p : Fin 6 → ℝ} (hp : IsBal x Finset.univ p) :
    (x ∘ idx10, w10 p) ∈ balLab 3 10 α C := by
  refine ⟨⟨fun i => hx.1 _, fun i j _ => ?_⟩, ?_, ⟨w10_nonneg hp.1, fun i hi =>
    absurd (Finset.mem_univ i) hi, ?_, ?_⟩⟩
  · by_cases h : idx10 i = idx10 j
    · change -α ≤ inner ℝ (x (idx10 i)) (x (idx10 j))
      rw [h, real_inner_self_eq_norm_sq, hx.1]; linarith [hα.1]
    · exact hx.2 _ _ h
  · rw [image_idx10]; exact hC
  · have := sum_w10 x p (fun _ w => w) fun _ => rfl
    rw [this]; exact hp.2.2.1
  · have := sum_w10 x p (fun v w => w • v) fun _ => zero_smul _ _
    change ∑ i, w10 p i • x (idx10 i) = 0
    rw [this]; exact hp.2.2.2

/-- The key of the padded tuple is computed from the six labels. -/
theorem lawKey_w10 (x : Fin 6 → Eu 3) (p : Fin 6 → ℝ) (z : (Fin 10 → Eu 3) × (Fin 10 → ℝ))
    (h : ∀ f : C(Eu 3 × ℝ, ℝ), ∑ j, p j * f (x j, p j) = ∑ i, z.2 i * f (z.1 i, z.2 i)) :
    lawKey (x ∘ idx10, w10 p) = lawKey z :=
  lawKey_eq_of_lawFun_eq fun f =>
    (sum_w10 x p (fun v w => w * f (v, w)) fun _ => zero_mul _).trans (h f)

/-- The support points of the padded tuple lie among the points of nonzero weight. -/
theorem card_suppF_w10 (x : Fin 6 → Eu 3) {p : Fin 6 → ℝ} {j₀ : Fin 6} (h0 : p j₀ = 0) :
    (suppF (x ∘ idx10) (w10 p)).card ≤ 5 := by
  have hsub : suppF (x ∘ idx10) (w10 p) ⊆ (Finset.univ.erase j₀).image x := by
    intro v hv
    simp only [suppF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have hlt : (i : ℕ) < 6 := by
      by_contra hn; exact hi (by simp only [w10, hn, dite_false])
    have hi' : p ⟨i, hlt⟩ ≠ 0 := by simpa only [w10, hlt, dite_true] using hi
    refine Finset.mem_image.2 ⟨⟨i, hlt⟩, Finset.mem_erase.2 ⟨fun e => hi' (e ▸ h0),
      Finset.mem_univ _⟩, by simp only [idx10, hlt, dite_true]⟩
  calc _ ≤ ((Finset.univ.erase j₀).image x).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.erase j₀).card := Finset.card_image_le
    _ = 5 := by simp

/-- A law of `𝓑` carried by a pentagon-free set of points lies in `𝓑⁰`. -/
theorem mem_BBzero (z : BalLab 3 10 α9 condNine) (h : PentFreePts (suppF z.1.1 z.1.2)) :
    BLaw.mk z ∈ BBzero := by
  let z₀ : TLab 3 10 α9 := forgetLab z
  refine ⟨BLaw.mk ⟨(cleanX z₀, z₀.1.2), cleanX_mem bandParam_nine z₀ h⟩, ?_⟩
  rw [cond9, BLaw.cond_mk]
  apply BLaw.mk_eq_mk_iff.mpr
  rw [coe_balLabCond]
  exact lawKey_cleanX z₀

/-- A law of `B₅` carried by a pentagon-free set of points lies in `B₅⁰`. -/
theorem mem_B5zero (z : TLab 3 10 (αs 1)) (h : PentFreePts (suppF z.1.1 z.1.2)) :
    BLaw.mk z ∈ B5zero := by
  refine ⟨BLaw.mk ⟨(cleanX z, z.1.2), cleanX_mem bandParam_five z h⟩, ?_⟩
  rw [forgetC_mk]
  apply BLaw.mk_eq_mk_iff.mpr
  rw [coe_forgetLab]
  exact lawKey_cleanX z

/-! ### The law map of `∂P_s` -/

/-- The unsplit fibre point of `D_s` over the base point with weights `Wt w`. -/
abbrev unsplitS1 (w : Sph) :=
  (unsplitTot (hN_stack (N := 10) (by norm_num)) attData_stack ((1 : SOg 3), w.1)).2

theorem forgetC_sphLaw (w : Sph) :
    forgetC (sphLaw w) = BLaw.mk (rotLab (1 : SOg 3) (unsplitS1 w).1) := by
  change forgetC (lawCStackIn 10 _) = _
  rw [lawCStackIn, forgetC_lawCRel]
  rfl

theorem rot_one_apply (v : Eu 3) : rot 3 (1 : SOg 3) v = v := by
  rw [map_one]; rfl

theorem sum_unsplitS1 (w : Sph) (f : Eu 3 × ℝ → ℝ) :
    ∑ i, (rotLab (1 : SOg 3) (unsplitS1 w).1).1.2 i *
      f ((rotLab (1 : SOg 3) (unsplitS1 w).1).1.1 i, (rotLab (1 : SOg 3) (unsplitS1 w).1).1.2 i) =
      ∑ I, Wt w I * f (stack I, Wt w I) := by
  have := sum_unsplitTot (hN_stack (N := 10) (by norm_num)) attData_stack (1 : SOg 3)
    ((1 : SOg 3), w.1) f
  refine this.trans ?_
  simp only [rot_one_apply]
  rfl

/-- The keys of a representative of the law of `w ∈ ∂P_s`. -/
theorem lawKey_sphLaw {w : Sph} {z : BalLab 3 10 α9 condNine} (hz : BLaw.mk z = sphLaw w) :
    lawKey z.1 = lawKey (rotLab (1 : SOg 3) (unsplitS1 w).1).1 := by
  have h := congrArg forgetC hz
  rw [forgetC_mk, forgetC_sphLaw] at h
  have := BLaw.mk_eq_mk_iff.mp h
  rwa [coe_forgetLab] at this

theorem sum_sphLaw {w : Sph} {z : BalLab 3 10 α9 condNine} (hz : BLaw.mk z = sphLaw w)
    (f : Eu 3 × ℝ → ℝ) :
    ∑ i, z.1.2 i * f (z.1.1 i, z.1.2 i) = ∑ I, Wt w I * f (stack I, Wt w I) := by
  rw [sum_eq_lawKey, lawKey_sphLaw hz, ← sum_eq_lawKey]
  exact sum_unsplitS1 w f

theorem suppF_sphLaw {w : Sph} {z : BalLab 3 10 α9 condNine} (hz : BLaw.mk z = sphLaw w) :
    suppF z.1.1 z.1.2 ⊆ (Finset.univ.filter fun I => Wt w I ≠ 0).image stack := by
  intro v hv
  rw [suppF_eq_of_lawKey_eq (lawKey_sphLaw hz), mem_suppF] at hv
  obtain ⟨i, hi, hne⟩ := hv
  have hpad : ∃ e, enc (hN_stack (N := 10) (by norm_num)) e = i := by
    by_contra hn
    push Not at hn
    exact hne (padW_of_not _ _ hn)
  obtain ⟨e, rfl⟩ := hpad
  refine Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · change padW _ (uVec attData_stack ((1 : SOg 3), w.1)) _ ≠ 0 at hne
    rwa [padW_enc] at hne
  · rw [← hi]
    change stack e = rot 3 1 (stack (padIdx _ (pt0 attData_stack) (enc _ e)))
    rw [padIdx_enc, rot_one_apply]

/-- The points of positive weight of a point of `K'` form a pentagon-free set. -/
theorem pentFree_Kset {w : Sph} (hw : w ∈ Kset) :
    PentFreePts ((Finset.univ.filter fun I => Wt w I ≠ 0).image stack) := by
  obtain ⟨I, hI⟩ := exists_Wt_zero w
  by_cases h2 : ∃ J, J ≠ I ∧ Wt w J = 0
  · obtain ⟨J, hJ, hJ0⟩ := h2
    refine StackSphere.pentFreePts_of_card_le ?_
    have hsub : Finset.univ.filter (fun I => Wt w I ≠ 0) ⊆ (Finset.univ.erase I).erase J := by
      intro K hK
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e => hK (e ▸ hJ0), fun e => hK (e ▸ hI)⟩
    calc _ ≤ (Finset.univ.filter fun I => Wt w I ≠ 0).card := Finset.card_image_le
      _ ≤ ((Finset.univ.erase I).erase J).card := Finset.card_le_card hsub
      _ = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hJ, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
  · push Not at h2
    have hsub : (Finset.univ.filter fun I => Wt w I ≠ 0).image stack ⊆
        (Finset.univ.erase I).image stack := by
      refine Finset.image_subset_image fun K hK => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      exact Finset.mem_erase.2 ⟨fun e => hK (e ▸ hI), Finset.mem_univ _⟩
    refine hereditary_pentFree _ _ hsub ?_
    obtain ⟨f, hf, hfI⟩ := exists_facet_labeling I
    have himg : (Finset.univ.erase I).image stack = Finset.univ.image (stack ∘ f) := by
      have hr : Finset.univ.image f = Finset.univ.erase I := by
        apply Finset.eq_of_subset_of_card_le
        · intro K hK
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hK
          exact Finset.mem_erase.2 ⟨hfI j, Finset.mem_univ _⟩
        · rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp
      rw [← hr, Finset.image_image]
    rw [himg]
    rcases I with i | i | u
    · exact (pentFree_stack_comp_u i hf hfI).2
    · exfalso
      obtain ⟨J, hJ, hJ0⟩ := hw i hI
      exact h2 J hJ hJ0
    · exact (pentFree_stack_comp_z hf (fun k => by simpa using hfI k)).2

/-- **The law map of `∂P_s` as a map of pairs `(∂P_s, K') → (𝓑, 𝓑⁰)`.** -/
def sigmaK : PK ⟶ pairB :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom sphLaw) fun w hw => by
    obtain ⟨z, hz⟩ := BLaw.mk_surjective (sphLaw w)
    change sphLaw w ∈ BBzero
    rw [← hz]
    exact mem_BBzero z (hereditary_pentFree _ _ (suppF_sphLaw hz) (pentFree_Kset hw))

/-! ### The data at `r₅` -/

/-- The isomorphism `H₂(B₅) ≅ ℤ` of `exists_j5`. -/
def e5 : Conn.Hz B5 2 ≃+ ℤ := exists_j5.choose

/-- The fibre class `φ₅ ∈ H₂(B₅, B₅⁰)` of `exists_j5`. -/
def φ5 : Hr pair5 2 := exists_j5.choose_spec.choose

theorem φ5_spec : (∀ k : ℤ, k • φ5 = 0 → k = 0) ∧
    (∀ y, pair5.singularHomologyπ Rz 2 y = (3 * e5 y) • φ5) ∧
    (∀ ψ : Hr pair5 2, (JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = 1 ∨
      JY (TopPair.singularHomologyMap pairMapA Rz 2 ψ) = -1) → ψ = φ5 ∨ ψ = -φ5) :=
  exists_j5.choose_spec.choose_spec

theorem αs_one_eq : αs 1 = aP 5 := by
  rw [αs, show (1 + 1 : ℕ) = 2 from rfl, ← rP_five, cos_rP (by norm_num), neg_neg]

theorem condNine_of_card_le {P : Finset (Eu 3)} (h : P.card ≤ 6) : condNine P :=
  ⟨fun T hT hc => absurd (hc ▸ Finset.card_le_card hT |>.trans h) (by norm_num),
    fun T hT hc => absurd (hc ▸ Finset.card_le_card hT |>.trans h) (by norm_num)⟩

theorem card_image_six (x : Fin 6 → Eu 3) : (Finset.univ.image x).card ≤ 6 :=
  Finset.card_image_le.trans (by simp)

theorem continuous_w10 : Continuous (w10 : (Fin 6 → ℝ) → Fin 10 → ℝ) := by
  refine continuous_pi fun i => ?_
  unfold w10
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-! ### The pentagonal pyramid -/

section Pyr

variable {y : Fin 6 → Eu 3} (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) (hfr : PolyFrame y Bk1 Bk2 5)
include hy hfr

/-- The radial map of `P(y)` into `B₅ = B_{10}(r₅)`. -/
def pyrMap : C(D0, B5) :=
  ⟨fun s => BLaw.mk ⟨(y ∘ idx10, w10 (polyMap y Bk1 Bk2 s)), mem_balLab10 bandParam_five hy trivial
      (polyMap_isBal hfr (norm_le_one s))⟩,
    BLaw.continuous_mk.comp (Continuous.subtype_mk (continuous_const.prodMk
      (continuous_w10.comp ((continuous_radMap (cenW_pos hfr.pos₁) (cenW_isBal hfr.pos₁).2.2.1
        (sum_polyU₁ hfr.pos₁) (sum_polyU₁ hfr.pos₂) (frameL_poly_injective hfr)).comp
          continuous_subtype_val))) _)⟩

theorem pyrMap_sphere (s : D0) (hs : s ∈ sphereIn μ0) : pyrMap hy hfr s ∈ B5zero := by
  obtain ⟨j, hj⟩ := (polyMap_eq_zero_iff hfr (norm_le_one s)).2 hs
  exact mem_B5zero _ (StackSphere.pentFreePts_of_card_le (card_suppF_w10 y hj))

/-- The radial map of `P(y)` as a map of pairs `(D, ∂D) → (B₅, B₅⁰)`. -/
def pyrPair : fibrePair μ0 ⟶ pair5 :=
  TopPair.ofSubsetMap (_root_.TopCat.ofHom (pyrMap hy hfr)) fun s hs => pyrMap_sphere hy hfr s hs

end Pyr

/-! ### The pyramid is a fibre of `D_*` -/

theorem castH_symm (P : TopPair.{0}) {n n' : ℕ} (h : n = n') :
    (castH P h).symm = castH P h.symm := by subst h; rfl

/-- The fibre pair of `D_*`. -/
abbrev μst : plane (critM 1) → ℝ := pGauge (critData 1).inj

theorem hμst : IsDiskGauge μst := isDiskGauge_pGauge _ (critM_hasIntPt 1)

/-- **A labeled pentagonal pyramid at `r₅` is a rotated relabeled copy of `X*₃`.** -/
theorem exists_pyr_copy {y : Fin 6 → Eu 3} (hy : y ∈ bandTup 3 (Fin 6) (αs 1))
    (hfr : PolyFrame y Bk1 Bk2 5) (hnp : ¬ PentFreePts (Finset.univ.image y)) :
    ∃ g : SOg 3, ∃ π : (ZMod 5 ⊕ Fin 1) ≃ Fin 6, ∀ e, y (π e) = rot 3 g (critM 1 e) := by
  have hfps := fullPosSpan_of_mem bandParam_five hy (cenW_isBal hfr.pos₁)
  obtain ⟨g, hg⟩ := ((critCond 1 le_rfl).fail y hy hfps).1 hnp
  choose π hπ using hg
  have hinj : Function.Injective π := fun e e' h =>
    critM_injective 1 ((rot 3 g).injective (by rw [← hπ e, ← hπ e', h]))
  have hbij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).2 ⟨hinj, by simp⟩
  exact ⟨g, Equiv.ofBijective π hbij, hπ⟩

section PyrClass

variable {y : Fin 6 → Eu 3} (hfr : PolyFrame y Bk1 Bk2 5) {g : SOg 3}
  {π : (ZMod 5 ⊕ Fin 1) ≃ Fin 6} (hπ : ∀ e, y (π e) = rot 3 g (critM 1 e))

/-- The weights of the radial map of `P(y)`, on the labels of `X*₃`. -/
def qW (π : (ZMod 5 ⊕ Fin 1) ≃ Fin 6) (s : Eu 2) : ZMod 5 ⊕ Fin 1 → ℝ :=
  polyMap y Bk1 Bk2 s ∘ π

include hfr hπ in
theorem qW_isBal {s : Eu 2} (hs : ‖s‖ ≤ 1) : IsBal (critM 1) Finset.univ (qW (y := y) π s) := by
  have hb := polyMap_isBal hfr hs
  refine ⟨fun e => hb.1 _, fun e he => absurd (Finset.mem_univ e) he, ?_, ?_⟩
  · change ∑ i, polyMap y Bk1 Bk2 s (π i) = 1
    rw [Equiv.sum_comp π (polyMap y Bk1 Bk2 s)]; exact hb.2.2.1
  · apply (rot 3 g).injective
    rw [map_sum, map_zero]
    have : ∀ e, rot 3 g (qW (y := y) π s e • critM 1 e) = polyMap y Bk1 Bk2 s (π e) • y (π e) :=
      fun e => by rw [map_smul, ← hπ e]; rfl
    simp only [this]
    rw [Equiv.sum_comp π (fun j => polyMap y Bk1 Bk2 s j • y j)]
    exact hb.2.2.2

theorem card_critIdx1 : Fintype.card (ZMod 5 ⊕ Fin 1) ≤ 10 := by simp

include hfr hπ in
theorem pyrMap_eq (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) (s : D0) :
    pyrMap hy hfr s = lawD (critM 1) 10 (αs 1) (dMk (g, padFib card_critIdx1 (critData 1)
      (qW (y := y) π s) (qW_isBal hfr hπ (norm_le_one s)))) := by
  rw [lawD_dMk]
  apply BLaw.mk_eq_mk_iff.mpr
  refine lawKey_w10 _ _ _ fun f => ?_
  have h1 := sum_padFib card_critIdx1 (critData 1) g (qW (y := y) π s)
    (qW_isBal hfr hπ (norm_le_one s)) f
  refine Eq.trans ?_ h1.symm
  rw [← Equiv.sum_comp π]
  simp only [qW, Function.comp_apply, hπ]

/-- The radial map of `P(y)`, read in the fibre of `D_*`. -/
def psiD (s : D0) : Disk μst :=
  ⟨⟨qW (y := y) π s - Attach.ctr (critData 1).inj,
      sub_mem_depSub (qW_isBal hfr hπ (norm_le_one s)) (Attach.ctr_isBal _ (critData 1).intPt)⟩,
    (mem_diskSet_pGauge_iff _ (critData 1).intPt _).mpr (by
      simpa using qW_isBal hfr hπ (norm_le_one s))⟩

include hfr hπ in
theorem aMap_pyrMap (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) (s : D0) :
    aMap (pyrMap hy hfr s) = attDk (SStarCrit 1) (fCrit le_rfl)
      (attMk _ _ _ ((g, psiD hfr hπ s) : SOg 3 × Disk μst)) := by
  rw [pyrMap_eq hfr hπ hy, aMap, attachMap_lawD, merge_dMk]
  congr 3
  apply Subtype.ext; apply Subtype.ext
  show wt (padFib card_critIdx1 (critData 1) (qW (y := y) π s)
      (qW_isBal hfr hπ (norm_le_one s))) - Attach.ctr (critData 1).inj =
    qW (y := y) π s - Attach.ctr (critData 1).inj
  rw [wt_padFib]

include hfr hπ in
theorem continuous_psiD : Continuous (psiD hfr hπ) := by
  have hq : Continuous fun s : D0 => qW (y := y) π (s : Eu 2) :=
    (continuous_pi fun e => continuous_apply (π e)).comp ((continuous_radMap (cenW_pos hfr.pos₁)
      (cenW_isBal hfr.pos₁).2.2.1 (sum_polyU₁ hfr.pos₁) (sum_polyU₁ hfr.pos₂)
      (frameL_poly_injective hfr)).comp continuous_subtype_val)
  exact ((hq.sub continuous_const).subtype_mk _).subtype_mk _

include hfr hπ in
theorem psiD_injective : Function.Injective (psiD hfr hπ) := by
  intro s s' h
  have h1 : qW (y := y) π (s : Eu 2) = qW (y := y) π (s' : Eu 2) := by
    have := congrArg (fun v : Disk μst => ((v : plane (critM 1)) : ZMod 5 ⊕ Fin 1 → ℝ)) h
    simpa [psiD] using this
  have h2 : polyMap y Bk1 Bk2 s = polyMap y Bk1 Bk2 s' := by
    funext j
    have := congrFun h1 (π.symm j)
    simpa [qW] using this
  exact Subtype.ext (polyMap_injective hfr h2)

include hfr hπ in
theorem psiD_surjective (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) :
    Function.Surjective (psiD hfr hπ) := by
  intro v
  set w := Attach.ctr (critData 1).inj + ((v : plane (critM 1)) : ZMod 5 ⊕ Fin 1 → ℝ) with hw
  have hwb : IsBal (critM 1) Finset.univ w :=
    (mem_diskSet_pGauge_iff _ (critData 1).intPt v.1).mp v.2
  have hpb : IsBal y Finset.univ (w ∘ π.symm) := by
    refine ⟨fun j => hwb.1 _, fun j hj => absurd (Finset.mem_univ j) hj, ?_, ?_⟩
    · rw [← Equiv.sum_comp π (w ∘ π.symm)]
      simpa using hwb.2.2.1
    · rw [← Equiv.sum_comp π (fun j => (w ∘ π.symm) j • y j)]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hπ]
      have : ∀ e, w e • rot 3 g (critM 1 e) = rot 3 g (w e • critM 1 e) :=
        fun e => (map_smul _ _ _).symm
      simp only [this, ← map_sum, hwb.2.2.2, map_zero]
  have hdim : finrank ℝ (depSub y Finset.univ) = 2 := by
    rw [finrank_depSub (bandParam_five.noSmall hy Finset.univ) (cenW_isBal hfr.pos₁)]; simp
  obtain ⟨s, hs, hps⟩ := exists_polyMap_eq hfr hdim hpb
  refine ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext ?_)⟩
  change qW (y := y) π s - Attach.ctr (critData 1).inj = ((v : plane (critM 1)) : _ → ℝ)
  rw [qW, hps]
  funext e
  simp [w]

include hfr hπ in
theorem psiD_mem_sphere_iff (s : D0) : psiD hfr hπ s ∈ sphereIn μst ↔ s ∈ sphereIn μ0 := by
  have hb : IsBal (critM 1) Finset.univ (Attach.ctr (critData 1).inj +
      ((psiD hfr hπ s : plane (critM 1)) : ZMod 5 ⊕ Fin 1 → ℝ)) := by
    simpa [psiD] using qW_isBal hfr hπ (norm_le_one s)
  change pGauge (critData 1).inj (psiD hfr hπ s) = 1 ↔ ‖(s : Eu 2)‖ = 1
  rw [pGauge_eq_one_iff _ (critData 1).intPt _ hb, ← polyMap_eq_zero_iff hfr (norm_le_one s)]
  simp only [psiD, qW, Pi.sub_apply, Function.comp_apply, add_sub_cancel]
  constructor
  · rintro ⟨e, he⟩; exact ⟨π e, he⟩
  · rintro ⟨j, hj⟩; exact ⟨π.symm j, by simpa using hj⟩

/-- The radial map of `P(y)` read in the fibre of `D_*`: a homeomorphism. -/
def psiHomeo (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) : D0 ≃ₜ Disk μst :=
  have : CompactSpace D0 := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : Eu 2) 1 |>.of_isClosed_subset
      (isClosed_le continuous_norm continuous_const) fun s hs => by
        have h1 : ‖s‖ ≤ 1 := hs
        simpa using h1)
  (continuous_psiD hfr hπ).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨psiD_injective hfr hπ, psiD_surjective hfr hπ hy⟩)

/-- The radial map of `P(y)` as an isomorphism of pairs onto the fibre of `D_*`. -/
def psiPair (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) : fibrePair μ0 ≅ fibrePair μst :=
  TopPair.ofSubsetIso (X := _root_.TopCat.of D0) (Y := _root_.TopCat.of (Disk μst))
    (psiHomeo hfr hπ hy) fun s => (psiD_mem_sphere_iff hfr hπ s).symm

/-- The attachment `(D_*, S_*) → (Y₃, Q₃)` as a map of pairs. -/
abbrev attachY : attPair (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) ⟶ pairY :=
  AttHom.attachMap (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _)
    (Conn.isAttachment_Yd' le_rfl)

include hfr hπ in
theorem pyrPair_comp (hy : y ∈ bandTup 3 (Fin 6) (αs 1)) :
    pyrPair hy hfr ≫ pairMapA = (psiPair hfr hπ hy).hom ≫
      attFibreInclAt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) g ≫ attachY :=
  TopPair.hom_ext_of_fst _ (by
    ext s
    exact aMap_pyrMap hfr hπ hy s)

end PyrClass

/-- The generator of `H₂(P_*, ∂P_*)`. -/
def gst : Hr (fibrePair μst) 2 := castH (fibrePair μst) two_eq_finrank.symm (fibreGen hμst)

theorem gst_gen : ∀ x : Hr (fibrePair μst) 2, ∃ k : ℤ, x = k • gst :=
  gen_of_equiv (castH (fibrePair μst) two_eq_finrank.symm) (fun y => ⟨_, eq_zsmul_fibreGen hμst y⟩)

theorem gst_free : ∀ k : ℤ, k • gst = 0 → k = 0 :=
  free_of_equiv (castH (fibrePair μst) two_eq_finrank.symm)
    fun k => (zsmul_fibreGen_eq_zero_iff hμst k).1

theorem attachY_gst (g : SOg 3) :
    TopPair.singularHomologyMap attachY Rz 2 (TopPair.singularHomologyMap
      (attFibreInclAt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) g) Rz 2 gst) =
      fibY := by
  rw [gst, ← castH_map, ← castH_map, fibY, castH_symm]
  congr 1
  rw [singularHomologyMap_attFibreInclAt, map_comp_apply, attachFibreClass_eq]
  rfl

/-- **The radial map of a labeled pentagonal pyramid at `r₅` represents `±φ₅`.** -/
theorem pyr_class {y : Fin 6 → Eu 3} (hy : y ∈ bandTup 3 (Fin 6) (αs 1))
    (hfr : PolyFrame y Bk1 Bk2 5) (hnp : ¬ PentFreePts (Finset.univ.image y)) :
    TopPair.singularHomologyMap (pyrPair hy hfr) Rz 2 g0 = φ5 ∨
      TopPair.singularHomologyMap (pyrPair hy hfr) Rz 2 g0 = -φ5 := by
  obtain ⟨g, π, hπ⟩ := exists_pyr_copy hy hfr hnp
  apply φ5_spec.2.2
  have hcomp : TopPair.singularHomologyMap pairMapA Rz 2
      (TopPair.singularHomologyMap (pyrPair hy hfr) Rz 2 g0) =
      TopPair.singularHomologyMap attachY Rz 2 (TopPair.singularHomologyMap
        (attFibreInclAt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) g) Rz 2
          (TopPair.singularHomologyMap (psiPair hfr hπ hy).hom Rz 2 g0)) := by
    rw [map_comp_apply, pyrPair_comp hfr hπ hy, map_comp_apply, map_comp_apply]
  have hiso : IsIso (TopPair.singularHomologyMap (psiPair hfr hπ hy).hom Rz 2) :=
    (TopPair.singularHomologyMapIso Rz (psiPair hfr hπ hy) 2).isIso_hom
  have hb := gen_of_equiv (isoEquiv (TopPair.singularHomologyMap (psiPair hfr hπ hy).hom Rz 2))
    g0_gen
  rcases eq_or_eq_neg_of_gen gst_gen gst_free hb with h | h
  · left
    rw [hcomp]
    change JY (TopPair.singularHomologyMap attachY Rz 2 (TopPair.singularHomologyMap
      (attFibreInclAt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) g) Rz 2
        (isoEquiv (TopPair.singularHomologyMap (psiPair hfr hπ hy).hom Rz 2) g0))) = 1
    rw [h, attachY_gst, JY_fibY]
  · right
    rw [hcomp]
    change JY (TopPair.singularHomologyMap attachY Rz 2 (TopPair.singularHomologyMap
      (attFibreInclAt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _) g) Rz 2
        (isoEquiv (TopPair.singularHomologyMap (psiPair hfr hπ hy).hom Rz 2) g0))) = -1
    rw [h, map_neg, map_neg, attachY_gst, map_neg, JY_fibY]

/-! ### The transport of the pentagonal facets -/

theorem ιmap_mk (z : TLab 3 10 (αs 1)) (h : z.1 ∈ balLab 3 10 α9 condNine) :
    ιmap (BLaw.mk z) = BLaw.mk ⟨z.1, h⟩ := by
  have h7 : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tFive), True → condSeven (Finset.univ.image x) :=
    fun _ hx _ => condSeven_of_lt katzTiling (points_of_mem_bandTup hx).1 tFive_pos.le
      tFive_spec.2.2.2 (points_of_mem_bandTup hx).2
  have h9 : ∀ x ∈ bandTup 3 (Fin 10) (-Real.cos tSeven), True → condNine (Finset.univ.image x) :=
    fun _ hx _ => condNine_of_lt katzTiling (points_of_mem_bandTup hx).1 tSeven_pos.le
      tSeven_spec.2 (points_of_mem_bandTup hx).2
  rw [ιmap, ContinuousMap.comp_apply, ContinuousMap.comp_apply, compSeven_apply h7,
    compNine_apply h9]
  simp only [forgetC_mk, BLaw.mono_mk, BLaw.cond_mk]
  apply BLaw.mk_eq_mk_iff.mpr
  rw [coe_balLabMono, coe_balLabCond, coe_balLabMono, coe_forgetLab, coe_balLabMono,
    coe_balLabCond, coe_balLabMono]

/-- The start of the transport: the facet of `vₖ` composed with the law map of `∂P_s`. -/
theorem sphLaw_hk_eq (k : Fin 3) {x : Fin 6 → Eu 3} (hx : x = xk k) (s : D0)
    (hm : (x ∘ idx10, w10 (polyMap x Bk1 Bk2 (s : Eu 2))) ∈ balLab 3 10 α9 condNine) :
    sphLaw (hk k s) = BLaw.mk ⟨_, hm⟩ := by
  subst hx
  obtain ⟨z, hz⟩ := BLaw.mk_surjective (sphLaw (hk k s))
  rw [← hz]
  apply BLaw.mk_eq_mk_iff.mpr
  refine (lawKey_w10 _ _ _ fun f => ?_).symm
  rw [sum_sphLaw hz f, Wt_hk, hkW]
  exact (sum_extk k _ (fun I w => w * f (stack I, w)) fun _ => zero_mul _).symm

theorem pyrMap_apply {y : Fin 6 → Eu 3} (hy : y ∈ bandTup 3 (Fin 6) (αs 1))
    (hfr : PolyFrame y Bk1 Bk2 5) (s : D0) :
    pyrMap hy hfr s = BLaw.mk ⟨(y ∘ idx10, w10 (polyMap y Bk1 Bk2 (s : Eu 2))),
      mem_balLab10 bandParam_five hy trivial (polyMap_isBal hfr (norm_le_one s))⟩ := rfl

/-- The end of the transport: the radial map of the pyramid, included in `𝓑`. -/
theorem ιmap_pyrMap_eq {y x : Fin 6 → Eu 3} (hy : y ∈ bandTup 3 (Fin 6) (αs 1))
    (hfr : PolyFrame y Bk1 Bk2 5) (hx : x = y) (s : D0)
    (hm : (x ∘ idx10, w10 (polyMap x Bk1 Bk2 (s : Eu 2))) ∈ balLab 3 10 α9 condNine) :
    ιmap (pyrMap hy hfr s) = BLaw.mk ⟨_, hm⟩ := by
  subst hx
  rw [pyrMap_apply]
  have := ιmap_mk ⟨(x ∘ idx10, w10 (polyMap x Bk1 Bk2 (s : Eu 2))),
    mem_balLab10 bandParam_five hy trivial (polyMap_isBal hfr (norm_le_one s))⟩ hm
  exact this

theorem not_pentFree_of_pentTup5 {y : Fin 6 → Eu 3} (hy5 : y ∈ PentTup (aP 5)) :
    ¬ PentFreePts (Finset.univ.image y) := by
  obtain ⟨T, hT, hc, h5⟩ := PentTup.exists_posBases
    (bandParam_of_le aP_five_pos.le aP_five_lt_nine.le) hy5
  intro hpf
  have := hpf T hT hc
  omega

/-- **Each pentagonal facet class is `±ι φ₅`** (`prop:stacksphere`, second paragraph): the facet
of `vₖ`, composed with the law map of `∂P_s`, is homotopic as a map of pairs
`(D, ∂D) → (𝓑, 𝓑⁰)` to the radial map of a labeled pentagonal pyramid. -/
theorem facet_class (k : Fin 3) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    TopPair.singularHomologyMap sigmaK Rz 2 (TopPair.singularHomologyMap (hkK k) Rz 2 g0) =
      e • TopPair.singularHomologyMap pairMapI Rz 2 φ5 := by
  obtain ⟨y, hJ, hy5, -⟩ := exists_joinedIn_pyramid
    (stack_comp_mem_pentTup k (fk_injective k) (fk_ne k))
  let γ := hJ.somePath
  have hband : ∀ t, γ t ∈ bandTup 3 (Fin 6) (aP 9) := fun t => (hJ.somePath_mem t).1
  have hpb : ∀ t, posBasesOf (γ t) = posBasesOf (xk k) := fun t => by
    rw [posBases_eq_of_isPreconnected bandParam_aP_nine γ.continuous hband t 0, γ.source]
  have hfr : ∀ t, PolyFrame (γ t) Bk1 Bk2 5 := fun t =>
    ⟨by rw [← mem_posBasesOf, hpb t, mem_posBasesOf]; exact (polyFrame_xk k).pos₁,
      by rw [← mem_posBasesOf, hpb t, mem_posBasesOf]; exact (polyFrame_xk k).pos₂,
      by decide, by decide, by decide⟩
  have hband9 : ∀ t, γ t ∈ bandTup 3 (Fin 6) α9 := fun t => by rw [α9_eq]; exact hband t
  have hmem : ∀ q : unitInterval × D0, (γ q.1 ∘ idx10, w10 (polyMap (γ q.1) Bk1 Bk2 q.2)) ∈
      balLab 3 10 α9 condNine := fun q =>
    mem_balLab10 bandParam_nine (hband9 q.1) (condNine_of_card_le (card_image_six _))
      (polyMap_isBal (hfr q.1) (norm_le_one q.2))
  have hc1 : Continuous fun q : unitInterval × D0 => γ q.1 ∘ idx10 :=
    continuous_pi fun i => (continuous_apply (idx10 i)).comp (γ.continuous.comp continuous_fst)
  have hc2 : Continuous fun q : unitInterval × D0 => w10 (polyMap (γ q.1) Bk1 Bk2 q.2) := by
    have hsub : Continuous fun q : unitInterval × D0 => (q.1, (q.2 : Eu 2)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have := (continuous_polyMap_fam (γ := fun t => γ t) (B₁ := Bk1) (B₂ := Bk2) (k := 5)
      γ.continuous hfr).comp hsub
    exact (continuous_w10.comp this).congr fun _ => rfl
  let Tr : C(unitInterval × D0, BB) :=
    ⟨fun q => BLaw.mk ⟨_, hmem q⟩,
      BLaw.continuous_mk.comp ((hc1.prodMk hc2).subtype_mk _)⟩
  let F : ContinuousMap.Homotopy (Tr.comp ((ContinuousMap.const D0 (0 : unitInterval)).prodMk
      (ContinuousMap.id D0))) (Tr.comp ((ContinuousMap.const D0 (1 : unitInterval)).prodMk
      (ContinuousMap.id D0))) :=
    { toContinuousMap := Tr, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }
  have hF : ∀ (τ : unitInterval), ∀ s ∈ sphereIn μ0, F (τ, s) ∈ BBzero := by
    intro τ s hs
    obtain ⟨j, hj⟩ := (polyMap_eq_zero_iff (hfr τ) (norm_le_one s)).2 hs
    exact mem_BBzero _ (StackSphere.pentFreePts_of_card_le (card_suppF_w10 _ hj))
  have HP := TopPair.ofSubsetHomotopy (X := _root_.TopCat.of D0) (Y := _root_.TopCat.of BB)
    (B := sphereIn μ0) (B' := BBzero)
    (g₀ := _root_.TopCat.ofHom (Tr.comp ((ContinuousMap.const D0 (0 : unitInterval)).prodMk
      (ContinuousMap.id D0))))
    (g₁ := _root_.TopCat.ofHom (Tr.comp ((ContinuousMap.const D0 (1 : unitInterval)).prodMk
      (ContinuousMap.id D0)))) F hF
  have heq := HP.congr_singularHomologyMap Rz 2
  -- the two ends
  have hy : y ∈ bandTup 3 (Fin 6) (αs 1) := by rw [αs_one_eq]; exact hy5.1
  have hfr1 : PolyFrame y Bk1 Bk2 5 := by
    have := hfr 1; rwa [γ.target] at this
  have h0 : hkK k ≫ sigmaK = TopPair.ofSubsetMap (_root_.TopCat.ofHom
      (Tr.comp ((ContinuousMap.const D0 (0 : unitInterval)).prodMk (ContinuousMap.id D0))))
      (fun s hs => F.apply_zero s ▸ hF 0 s hs) := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext s
    exact sphLaw_hk_eq k γ.source s (hmem (0, s))
  have h1 : pyrPair hy hfr1 ≫ pairMapI = TopPair.ofSubsetMap (_root_.TopCat.ofHom
      (Tr.comp ((ContinuousMap.const D0 (1 : unitInterval)).prodMk (ContinuousMap.id D0))))
      (fun s hs => F.apply_one s ▸ hF 1 s hs) := by
    refine TopPair.hom_ext_of_fst _ ?_
    change _root_.TopCat.ofHom (pyrMap hy hfr1) ≫ _root_.TopCat.ofHom ιmap = _
    rw [← _root_.TopCat.ofHom_comp]
    congr 1
    ext s
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    exact ιmap_pyrMap_eq hy hfr1 γ.target s (hmem (1, s))
  rcases pyr_class hy hfr1 (not_pentFree_of_pentTup5 hy5) with hp | hp
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [map_comp_apply, h0, heq, ← h1, ← map_comp_apply, hp, one_smul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [map_comp_apply, h0, heq, ← h1, ← map_comp_apply, hp, map_neg]
    simp

/-! ### Assembly -/

theorem sigmaK_π (x : Mono.Hs XS 2) :
    TopPair.singularHomologyMap sigmaK Rz 2 (PK.singularHomologyπ Rz 2 x) =
      pairB.singularHomologyπ Rz 2 (ContinuousMap.singularHomologyMap ℤ 2 sphLaw x) :=
  (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality sigmaK Rz 2) x).symm

theorem pairMapI_π (y : Conn.Hz B5 2) :
    TopPair.singularHomologyMap pairMapI Rz 2 (pair5.singularHomologyπ Rz 2 y) =
      pairB.singularHomologyπ Rz 2 (ContinuousMap.singularHomologyMap ℤ 2 ιmap y) :=
  (ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality pairMapI Rz 2) y).symm

theorem ιφ5_free : ∀ k : ℤ, k • TopPair.singularHomologyMap pairMapI Rz 2 φ5 = 0 → k = 0 := by
  intro k hk
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 isIso_pairMapI).1
  rw [← map_zsmul] at hk
  exact φ5_spec.1 k (hinj (hk.trans (map_zero _).symm))

/-- **`prop:stacksphere`, first sentence**: the boundary sphere `∂P_s` represents a generator of
`H₂(𝓑) ≅ H₂(Y^{(7)}) ≅ ℤ`. -/
theorem stackSphere_generator : ∀ x : Conn.Hz BB 2, ∃ k : ℤ, x = k • stackSphereClass := by
  set ιφ := TopPair.singularHomologyMap pairMapI Rz 2 φ5
  -- the image of `[∂P_s]` in `H₂(𝓑, 𝓑⁰)` is a sum of three units times `ι φ₅`
  choose δ hδ hfac using facet_class
  obtain ⟨ε, hε, hdec⟩ := exists_decomp
  have hj1 : pairB.singularHomologyπ Rz 2 stackSphereClass =
      zmultiplesHom _ ιφ (∑ k, ε k * δ k) := by
    calc pairB.singularHomologyπ Rz 2 stackSphereClass
        = TopPair.singularHomologyMap sigmaK Rz 2 (PK.singularHomologyπ Rz 2 bdryGenS) :=
          (sigmaK_π bdryGenS).symm
      _ = ∑ k, ε k • TopPair.singularHomologyMap sigmaK Rz 2
            (TopPair.singularHomologyMap (hkK k) Rz 2 g0) := by
          rw [hdec, map_sum]; simp only [map_zsmul]
      _ = ∑ k, ε k • (δ k • ιφ) := by simp only [hfac]; rfl
      _ = zmultiplesHom _ ιφ (∑ k, ε k * δ k) := by
          rw [map_sum]; simp only [zmultiplesHom_apply, mul_zsmul]
  -- it is also the image of a class of `B₅`
  obtain ⟨y, hy⟩ := (ιmap_bijective 2 le_rfl).2 stackSphereClass
  have hj2 : pairB.singularHomologyπ Rz 2 stackSphereClass = zmultiplesHom _ ιφ (3 * e5 y) := by
    calc pairB.singularHomologyπ Rz 2 stackSphereClass
        = pairB.singularHomologyπ Rz 2 (ContinuousMap.singularHomologyMap ℤ 2 ιmap y) := by
          rw [hy]
      _ = TopPair.singularHomologyMap pairMapI Rz 2 (pair5.singularHomologyπ Rz 2 y) :=
          (pairMapI_π y).symm
      _ = TopPair.singularHomologyMap pairMapI Rz 2 ((3 * e5 y) • φ5) :=
          congrArg (fun z => TopPair.singularHomologyMap pairMapI Rz 2 z) (φ5_spec.2.1 y)
      _ = zmultiplesHom _ ιφ (3 * e5 y) := by rw [map_zsmul, zmultiplesHom_apply]
  have hinjZ : Function.Injective (zmultiplesHom _ ιφ) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    rw [zmultiplesHom_apply] at hn
    exact ιφ5_free n hn
  have hn : ∑ k, ε k * δ k = 3 * e5 y := hinjZ (hj1.symm.trans hj2)
  have he : e5 y = 1 ∨ e5 y = -1 := by
    rw [Fin.sum_univ_three] at hn
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
      rcases hδ 0 with d0 | d0 <;> rcases hδ 1 with d1 | d1 <;> rcases hδ 2 with d2 | d2 <;>
      rw [h0, h1, h2, d0, d1, d2] at hn <;> omega
  -- conclusion
  intro x
  obtain ⟨y', rfl⟩ := (ιmap_bijective 2 le_rfl).2 x
  have hyy : y' = (e5 y' * e5 y) • y := by
    apply e5.injective
    rw [map_zsmul, smul_eq_mul, mul_assoc]
    rcases he with h | h <;> rw [h] <;> simp
  refine ⟨e5 y' * e5 y, ?_⟩
  calc ContinuousMap.singularHomologyMap ℤ 2 ιmap y'
      = ContinuousMap.singularHomologyMap ℤ 2 ιmap ((e5 y' * e5 y) • y) := congrArg _ hyy
    _ = (e5 y' * e5 y) • stackSphereClass := by rw [map_zsmul, hy]

/-- **The hypothesis `StackSphereBoundary` of the S² homology table holds**
(`prop:stacksphere`): the boundary homomorphism `∂₃ : H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)`
of the rank-three stack attachment is bijective. -/
theorem stackSphereBoundary : S2Hom.StackSphereBoundary :=
  stackSphereBoundary_of stackSphere_generator

end SphericalRips.StackTrans
