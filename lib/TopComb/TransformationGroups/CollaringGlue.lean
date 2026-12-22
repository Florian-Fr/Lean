module

public import TopComb.TransformationGroups.CollaringModify

/-!
# Gluing two tame collars

The proof of Lemma V.1.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 227. Let `A = {ρ_A > 0}` and `C = {ρ_C > 0}` be cozero sets in `B`
carrying tame collars `H_A` and `H_C`. Split `A ∪ C` into the parts `R_A = {2ρ_C < ρ_A}`,
`R_C = {2ρ_A < ρ_C}` and the rest, which lies in `M = {ρ_C < 4ρ_A, ρ_A < 4ρ_C}`. After modifying
`H_C` so that it agrees with `H_A` on a spindle over `M`, the two collars fit together to an open
embedding `k` of a neighbourhood of `(A ∪ C) × {0}`; rescaling the depth gives a tame collar of
`A ∪ C` which agrees with `H_A` over `A - C` (`TopComb.Collaring.exists_glue`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- **Gluing two tame collars** (the proof of Lemma V.1.3 in Bredon, *Introduction to Compact
Transformation Groups*, p. 227). Let `A = {ρ_A > 0}` and `C = {ρ_C > 0}` carry tame collars `H_A`
and `H_C`. Then `A ∪ C` has a tame collar `H` with `H = H_A` on `(A - C) × J`, whose image lies
in the union of the images, and which preserves every structure preserved by `H_A` and `H_C`. -/
theorem exists_glue [NormalSpace B] [ParacompactSpace B] {A C : Set B}
    {HA HC : B × Ico (0 : ℝ) 1 → X} (hA : IsCollarOn A HA) (hC : IsCollarOn C HC)
    (tA : IsTameOn A HA) (tC : IsTameOn C HC) {ρA ρC : B → ℝ} (hρA : Continuous ρA)
    (hρC : Continuous ρC) (hρA0 : ∀ y, 0 ≤ ρA y) (hρC0 : ∀ y, 0 ≤ ρC y)
    (hAρ : ∀ y, y ∈ A ↔ 0 < ρA y) (hCρ : ∀ y, y ∈ C ↔ 0 < ρC y) :
    ∃ H : B × Ico (0 : ℝ) 1 → X, IsCollarOn (A ∪ C) H ∧ IsTameOn (A ∪ C) H ∧
      (∀ p ∈ (A \ C) ×ˢ (univ : Set (Ico (0 : ℝ) 1)), H p = HA p) ∧
      H '' ((A ∪ C) ×ˢ univ) ⊆ HA '' (A ×ˢ univ) ∪ HC '' (C ×ˢ univ) ∧
      ∀ {S : Type*} (s : X → S), PreservesStructureOn s A HA → PreservesStructureOn s C HC →
        PreservesStructureOn s (A ∪ C) H := by
  classical
  -- the middle region `M` and the modified collar `H_C'`
  set ρM : B → ℝ := fun y => max 0 (min (4 * ρA y - ρC y) (4 * ρC y - ρA y))
  have hρMc : Continuous ρM :=
    continuous_const.max (((continuous_const.mul hρA).sub hρC).min
      ((continuous_const.mul hρC).sub hρA))
  have hρMpos : ∀ y, 0 < ρM y ↔ ρC y < 4 * ρA y ∧ ρA y < 4 * ρC y := fun y => by
    simp only [ρM, lt_max_iff, lt_min_iff, lt_irrefl, false_or, sub_pos]
  have hMAC : ∀ y, 0 < ρM y → y ∈ A ∩ C := fun y hy => by
    rw [hρMpos] at hy
    exact ⟨(hAρ y).2 (by linarith [hρC0 y]), (hCρ y).2 (by linarith [hρA0 y])⟩
  have hMcl : ∀ y ∈ closure {y | 0 < ρM y}, (y ∈ A ↔ y ∈ C) := by
    intro y hy
    have hsub : closure {y | 0 < ρM y} ⊆ {y | ρC y ≤ 4 * ρA y ∧ ρA y ≤ 4 * ρC y} :=
      closure_minimal (fun y hy => by rw [mem_ofPred_eq, hρMpos] at hy; exact ⟨hy.1.le, hy.2.le⟩)
        ((isClosed_le hρC (continuous_const.mul hρA)).inter
          (isClosed_le hρA (continuous_const.mul hρC)))
    obtain ⟨h1, h2⟩ := hsub hy
    rw [hAρ, hCρ]
    constructor <;> intro h <;> linarith
  obtain ⟨μ, α, d, hμρ⟩ := exists_modData hA hC hρMc hMAC hMcl
  set HC' := modCollar A C HA HC μ α
  have hC' : IsCollarOn C HC' := d.isCollarOn_modCollar
  -- the three parts of the domain of `k`
  set RA := {y : B | 2 * ρC y < ρA y}
  set RC := {y : B | 2 * ρA y < ρC y}
  have hRAo : IsOpen RA := isOpen_lt (continuous_const.mul hρC) hρA
  have hRCo : IsOpen RC := isOpen_lt (continuous_const.mul hρA) hρC
  have hRAA : RA ⊆ A := fun y hy => (hAρ y).2 (by
    have : 2 * ρC y < ρA y := hy; linarith [hρC0 y])
  have hRCC : RC ⊆ C := fun y hy => (hCρ y).2 (by
    have : 2 * ρA y < ρC y := hy; linarith [hρA0 y])
  set DA := RA ×ˢ (univ : Set (Ico (0 : ℝ) 1))
  set DM := halfSpindle μ
  set DC := (RC ×ˢ (univ : Set (Ico (0 : ℝ) 1))) ∩ HC' ⁻¹' (closure (HA '' DA))ᶜ
  have hDMAC : ∀ p ∈ DM, p.1 ∈ A ∩ C := fun p hp =>
    hMAC _ ((hμρ _).1 (by have := mem_halfSpindle.1 hp; linarith [p.2.2.1]))
  have hDMo : IsOpen DM := isOpen_halfSpindle d.μ_cont
  have hDCo : IsOpen DC := (hC'.continuousOn.mono (prod_mono hRCC subset_rfl)).isOpen_inter_preimage
    (hRCo.prod isOpen_univ) isClosed_closure.isOpen_compl
  -- the glued map `k`
  set k : B × Ico (0 : ℝ) 1 → X := fun p => if p.1 ∈ RA then HA p else HC' p
  have hkA : EqOn k HA (DA ∪ DM) := by
    rintro p (hp | hp)
    · exact ite_eq_left hp.1
    · by_cases h : p.1 ∈ RA
      · exact ite_eq_left h
      · exact (show k p = HC' p from ite_eq_right h).trans (d.modCollar_eq hp)
  have hkC : EqOn k HC' (DM ∪ DC) := by
    rintro p (hp | hp)
    · by_cases h : p.1 ∈ RA
      · exact (show k p = HA p from ite_eq_left h).trans (d.modCollar_eq hp).symm
      · exact ite_eq_right h
    · refine ite_eq_right fun h => ?_
      have h1 : 2 * ρC p.1 < ρA p.1 := h
      have h2 : 2 * ρA p.1 < ρC p.1 := hp.1.1
      linarith [hρA0 p.1, hρC0 p.1]
  have hDAMsub : DA ∪ DM ⊆ A ×ˢ univ := by
    rintro p (hp | hp)
    · exact ⟨hRAA hp.1, trivial⟩
    · exact ⟨(hDMAC p hp).1, trivial⟩
  have hDMCsub : DM ∪ DC ⊆ C ×ˢ univ := by
    rintro p (hp | hp)
    · exact ⟨(hDMAC p hp).2, trivial⟩
    · exact ⟨hRCC hp.1.1, trivial⟩
  have e1 : IsOpenEmbOn (DA ∪ DM) k :=
    (hA.toIsOpenEmbOn.mono ((hRAo.prod isOpen_univ).union hDMo) hDAMsub).congr hkA.symm
  have e2 : IsOpenEmbOn (DM ∪ DC) k :=
    (hC'.toIsOpenEmbOn.mono (hDMo.union hDCo) hDMCsub).congr hkC.symm
  have hk : IsOpenEmbOn ((DA ∪ DM) ∪ (DM ∪ DC)) k := by
    refine e1.union e2 fun p hp q hq hpq => ?_
    rcases hq with hq | hq
    · exact e1.injOn hp (Or.inr hq) hpq
    rcases hp with hp | hp
    · exfalso
      refine hq.2 ?_
      rw [← hkC (Or.inr hq), ← hpq, hkA (Or.inl hp)]
      exact subset_closure (mem_image_of_mem HA hp)
    · exact e2.injOn (Or.inl hp) (Or.inr hq) hpq
  set D := (DA ∪ DM) ∪ (DM ∪ DC)
  -- `D` is a neighbourhood of `(A ∪ C) × {0}`
  have hcover : ∀ y, 0 < ρA y + ρC y → (y, zeroJ) ∈ D := by
    intro y hy
    by_cases hya : y ∈ RA
    · exact Or.inl (Or.inl ⟨hya, trivial⟩)
    by_cases hyc : y ∈ RC
    · refine Or.inr (Or.inr ⟨⟨hyc, trivial⟩, ?_⟩)
      have hy0 : HC' (y, zeroJ) = y := hC'.apply_zero y (hRCC hyc)
      rw [mem_preimage, hy0]
      refine hA.notMem_closure (tA y) hRAA fun hcl => ?_
      have hsub : closure RA ⊆ {z | 2 * ρC z ≤ ρA z} :=
        closure_minimal (fun z (hz : 2 * ρC z < ρA z) => show 2 * ρC z ≤ ρA z from hz.le)
          (isClosed_le (continuous_const.mul hρC) hρA)
      have hle : 2 * ρC y ≤ ρA y := hsub hcl
      have : 2 * ρA y < ρC y := hyc
      linarith [hρA0 y, hρC0 y]
    · refine Or.inl (Or.inr ?_)
      have h1 : ¬ 2 * ρC y < ρA y := hya
      have h2 : ¬ 2 * ρA y < ρC y := hyc
      have hM : 0 < ρM y := (hρMpos y).2 ⟨by linarith, by linarith⟩
      show ((zeroJ : Ico (0 : ℝ) 1) : ℝ) < μ y / 2
      rw [coe_zeroJ]
      linarith [(hμρ y).2 hM]
  obtain ⟨η, hηc, hη0, hη1, hηρ, hηD⟩ := exists_spindle_subset (hρA.add hρC)
    hk.isOpen_dom hcover
  -- the depth function `ν = max(τ, η)`
  set τ : B → ℝ := fun y => max 0 ((ρA y - 2 * ρC y) / (ρA y + ρC y))
  set ν : B → ℝ := fun y => max (τ y) (η y)
  have hACρ : ∀ y, y ∈ A ∪ C ↔ 0 < ρA y + ρC y := fun y => by
    rw [mem_union, hAρ, hCρ]
    constructor
    · rintro (h | h) <;> linarith [hρA0 y, hρC0 y]
    · intro h
      by_contra h'
      push Not at h'
      linarith
  have hACo : IsOpen (A ∪ C) := hA.isOpen.union hC.isOpen
  have hτc : ContinuousOn τ (A ∪ C) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk
      ((hρA.sub (continuous_const.mul hρC)).continuousOn.div
        (hρA.add hρC).continuousOn fun y hy => ((hACρ y).1 hy).ne'))
  have hνc : ContinuousOn ν (A ∪ C) :=
    continuous_max.comp_continuousOn (hτc.prodMk hηc.continuousOn)
  have hνpos : ∀ y ∈ A ∪ C, 0 < ν y := fun y hy =>
    lt_max_of_lt_right ((hηρ y).2 ((hACρ y).1 hy))
  have hτ1 : ∀ y, τ y ≤ 1 := fun y => by
    refine max_le zero_le_one ?_
    rcases (add_nonneg (hρA0 y) (hρC0 y)).lt_or_eq with h | h
    · rw [div_le_one h]; linarith [hρC0 y]
    · rw [← h, div_zero]; exact zero_le_one
  have hν1 : ∀ y, ν y ≤ 1 := fun y => max_le (hτ1 y) (hη1 y)
  have hτRA : ∀ y, 0 < τ y → y ∈ RA := fun y hy => by
    rcases (add_nonneg (hρA0 y) (hρC0 y)).lt_or_eq with h | h
    · have hy' : 0 < (ρA y - 2 * ρC y) / (ρA y + ρC y) := by
        simpa [τ, lt_max_iff, lt_irrefl] using hy
      have := (div_pos_iff_of_pos_right h).1 hy'
      show 2 * ρC y < ρA y
      linarith
    · simp [τ, ← h] at hy
  have hmaps : MapsTo (scale ν) ((A ∪ C) ×ˢ univ) D := fun p hp => by
    have hs : scale ν p ∈ spindle ν := scale_mem_spindle (hνpos _ hp.1) (hν1 _)
    rcases lt_max_iff.1 (show ((scale ν p).2 : ℝ) < max (τ p.1) (η p.1) from hs) with h | h
    · exact Or.inl (Or.inl ⟨hτRA _ (lt_of_le_of_lt (scale ν p).2.2.1 h), trivial⟩)
    · exact hηD h
  have hk0 : ∀ y ∈ A ∪ C, k (y, zeroJ) = y := by
    intro y hy
    by_cases h : y ∈ RA
    · rw [show k (y, zeroJ) = HA (y, zeroJ) from ite_eq_left h]
      exact hA.apply_zero y (hRAA h)
    · rw [show k (y, zeroJ) = HC' (y, zeroJ) from ite_eq_right h]
      refine hC'.apply_zero y ?_
      rcases hy with hy | hy
      · by_contra hyC
        exact h (show 2 * ρC y < ρA y by
          rw [hAρ] at hy; rw [hCρ, not_lt] at hyC; linarith [hρC0 y])
      · exact hy
  set H := k ∘ scale ν
  have hH : IsCollarOn (A ∪ C) H :=
    ⟨hk.comp (isOpenEmbOn_scale hACo hνc hνpos fun y _ => hν1 y) hmaps, hACo,
      fun a ha => by
        show k (scale ν (a, zeroJ)) = a
        rw [scale_zero]; exact hk0 a ha⟩
  -- `H` is `H_A` or `H_C'` along each vertical
  have hHA : ∀ p, p.1 ∈ RA → H p = HA (scale ν p) := fun p h => ite_eq_left h
  have hHC : ∀ p, p.1 ∉ RA → H p = HC' (scale ν p) := fun p h => ite_eq_right h
  have hnotRA : ∀ y ∈ A ∪ C, y ∉ RA → y ∈ C := fun y hy h => by
    rcases hy with hy | hy
    · by_contra hyC
      exact h (show 2 * ρC y < ρA y by
        rw [hAρ] at hy; rw [hCρ, not_lt] at hyC; linarith [hρC0 y])
    · exact hy
  refine ⟨H, hH, fun b => ?_, fun p hp => ?_, ?_, fun s hsA hsC p hp => ?_⟩
  · -- tameness
    by_cases hb : b ∈ A ∪ C
    · exact hH.isTameAt hb
    have hbC : b ∉ C := fun h => hb (Or.inr h)
    have tA' := tA b
    have tC' := d.isTameAt_modCollar hbC (tA b) (tC b)
    refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
    · filter_upwards [tA'.1 Q hQ, tC'.1 Q hQ] with x hxA hxC p hp hpx s hs
      have hs' := scale_mono (ℓ := ν) (y := p.1) (le_max_of_le_right (hη0 p.1)) (hν1 _) hs
      by_cases h : p.1 ∈ RA
      · rw [hHA p h] at hpx
        rw [hHA (p.1, s) h]
        exact hxA (scale ν p) ⟨hRAA h, trivial⟩ hpx _ hs'
      · rw [hHC p h] at hpx
        rw [hHC (p.1, s) h]
        exact hxC (scale ν p) ⟨hnotRA _ hp.1 h, trivial⟩ hpx _ hs'
    · obtain ⟨NA, hNA, εA, hεA, hboxA⟩ := exists_box (eventually_nhdsWithin_iff.1 (tA'.2 hQ))
      obtain ⟨NC, hNC, εC, hεC, hboxC⟩ := exists_box (eventually_nhdsWithin_iff.1 (tC'.2 hQ))
      show H ⁻¹' Q ∈ 𝓝[(A ∪ C) ×ˢ univ] (b, zeroJ)
      filter_upwards [nhdsWithin_le_nhds (box_mem_nhds (inter_mem hNA hNC) (lt_min hεA hεC)),
        self_mem_nhdsWithin] with p hp hpAC
      have hlt : ((scale ν p).2 : ℝ) ≤ p.2 :=
        scale_le (le_max_of_le_right (hη0 p.1)) (hν1 _)
      rw [mem_preimage]
      by_cases h : p.1 ∈ RA
      · rw [hHA p h]
        exact hboxA _ hp.1.1 (hlt.trans_lt (hp.2.trans_le (min_le_left _ _)))
          ⟨hRAA h, trivial⟩
      · rw [hHC p h]
        exact hboxC _ hp.1.2 (hlt.trans_lt (hp.2.trans_le (min_le_right _ _)))
          ⟨hnotRA _ hpAC.1 h, trivial⟩
  · -- over `A - C` the collar is `H_A`
    have hρC0' : ρC p.1 = 0 := le_antisymm (not_lt.1 fun h => hp.1.2 ((hCρ _).2 h)) (hρC0 _)
    have hρApos : 0 < ρA p.1 := (hAρ _).1 hp.1.1
    have hτ : τ p.1 = 1 := by
      simp only [τ, hρC0', mul_zero, sub_zero, add_zero, div_self hρApos.ne']
      exact max_eq_right zero_le_one
    have hν : ν p.1 = 1 := by
      simp only [ν, hτ]
      exact max_eq_left (hη1 _)
    have hRA : p.1 ∈ RA := show 2 * ρC p.1 < ρA p.1 by rw [hρC0']; linarith
    rw [hHA p hRA, scale_one hν]
  · -- the image
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : p.1 ∈ RA
    · rw [hHA p h]
      exact Or.inl (mem_image_of_mem HA ⟨hRAA h, trivial⟩)
    · rw [hHC p h]
      refine Or.inr ?_
      rw [← d.image_modCollar]
      exact mem_image_of_mem HC' ⟨hnotRA _ hp.1 h, trivial⟩
  · -- structure
    by_cases h : p.1 ∈ RA
    · rw [hHA p h]
      exact hsA _ ⟨hRAA h, trivial⟩
    · rw [hHC p h]
      exact d.preservesStructureOn_modCollar hsA hsC _ ⟨hnotRA _ hp.1 h, trivial⟩

end Collaring

end TopComb
