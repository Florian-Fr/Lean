import SphericalRips.RipsRightMerge

/-!
# Points of a finite subcomplex of the zero slice as non-merging laws

Manuscript, proof of Lemma `lem:compare`: *on a finite subcomplex of `Z_r` the weak topology
agrees with the Wasserstein topology, so maps and homotopies into a finite subcomplex are also
maps and homotopies into some `B_N(b)`.* This module proves the same for the non-merging law
spaces `B'_N(b)`: the points of the zero slice `Z_r ⊆ |VR(D; r)|` whose support lies in a finite
vertex set `V ⊆ D` form a space `finPart V`, and recording the support points of a point as a
labeled tuple (padded by repetitions of a support point) gives a continuous map
`liftA : finPart V → B'_L(b)` for every `L ≥ |V|` and every closed bound `b` above the diameters
`< r` of pairs in `V`. Its merged law is the law of the point (`mergeB_liftA`) and its key lists
the support points with their weights (`key_liftA_eq`). Continuity comes from the finite closed
cover of `finPart V` by the faces of `VR(D; r)` inside `V`.
-/

noncomputable section

open Finset Topology Real TopComb TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace SphericalRips.Law

open JoinDec

variable {n : ℕ} {D : Set (GeoSphere n)} {r : ℝ} {h0 : 0 < r}

/-! ## Labeled tuples on a face -/

section Face

variable (σ : Finset D) (hσ : σ.Nonempty) (L : ℕ)

/-- The `i`-th label of a face: its points in a fixed order, then repetitions of the first. -/
def facePt (i : Fin L) : D :=
  if h : (i : ℕ) < σ.card then (σ.equivFin.symm ⟨i, h⟩ : D)
  else (σ.equivFin.symm ⟨0, hσ.card_pos⟩ : D)

/-- The weights of a point on the labels of a face (zero on the repetitions). -/
def faceW (μ : D →₀ ℝ) (i : Fin L) : ℝ :=
  if h : (i : ℕ) < σ.card then μ (σ.equivFin.symm ⟨i, h⟩) else 0

variable {σ L}

theorem sum_face {M : Type*} [AddCommMonoid M] (hL : σ.card ≤ L) (G : D → ℝ → M)
    (hG : ∀ d, G d 0 = 0) (μ : D →₀ ℝ) :
    ∑ i : Fin L, G (facePt σ hσ L i) (faceW σ L μ i) = ∑ d ∈ σ, G d (μ d) := by
  have h1 : ∑ i : Fin L, G (facePt σ hσ L i) (faceW σ L μ i) =
      ∑ j : Fin σ.card, G (σ.equivFin.symm j) (μ (σ.equivFin.symm j)) := by
    symm
    refine Fintype.sum_of_injective (Fin.castLE hL) (Fin.castLE_injective hL) _ _
      (fun i hi => ?_) (fun j => ?_)
    · have hi' : ¬ (i : ℕ) < σ.card := fun h => hi ⟨⟨i, h⟩, Fin.ext rfl⟩
      simp only [faceW, hi', ↓reduceDIte, hG]
    · simp only [facePt, faceW, Fin.val_castLE, j.2, ↓reduceDIte]
  rw [h1, ← Finset.sum_coe_sort σ]
  exact Equiv.sum_comp σ.equivFin.symm (fun d : σ => G d (μ d))

theorem continuous_faceW {X : Type*} [TopologicalSpace X] {μ : X → D →₀ ℝ}
    (hμ : Continuous fun x => (μ x : D → ℝ)) : Continuous fun x => faceW σ L (μ x) := by
  refine continuous_pi fun i => ?_
  simp only [faceW]
  split_ifs
  · exact (continuous_apply _).comp hμ
  · exact continuous_const

end Face

/-! ## The finite parts of the zero slice -/

/-- The points of the zero slice with support in the finite vertex set `V`. -/
def finPart (V : Finset D) : Set (zSlice D r h0) := {z | z.1.1.support ⊆ V}

theorem face_pair_le {b : ℝ} (hb : b ≤ π) {σ : Finset D}
    (hσb : ∀ x ∈ σ, ∀ y ∈ σ, dist (x : GeoSphere n) y ≤ b) {x y : D} (hx : x ∈ σ)
    (hy : y ∈ σ) : -(-cos b) ≤ ⟪Eg (x : GeoSphere n), Eg (y : GeoSphere n)⟫ := by
  rw [neg_neg]
  have h := hσb x hx y hy
  rw [dist_eq_arccos_Eg] at h
  have hb1 : -1 ≤ ⟪Eg (x : GeoSphere n), Eg (y : GeoSphere n)⟫ := by
    have := abs_real_inner_le_norm (Eg (x : GeoSphere n)) (Eg (y : GeoSphere n))
    rw [norm_Eg, norm_Eg, mul_one] at this
    exact (abs_le.mp this).1
  have hb2 : ⟪Eg (x : GeoSphere n), Eg (y : GeoSphere n)⟫ ≤ 1 := by
    have := abs_real_inner_le_norm (Eg (x : GeoSphere n)) (Eg (y : GeoSphere n))
    rw [norm_Eg, norm_Eg, mul_one] at this
    exact (abs_le.mp this).2
  calc cos b ≤ cos (arccos ⟪Eg (x : GeoSphere n), Eg (y : GeoSphere n)⟫) :=
        cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hb h
    _ = _ := cos_arccos hb1 hb2

/-- The labeled balanced tuple of a point of the zero slice supported in a face `σ`. -/
def faceLab {b : ℝ} (hb : b ≤ π) (σ : Finset D) (hσ : σ.Nonempty)
    (hσb : ∀ x ∈ σ, ∀ y ∈ σ, dist (x : GeoSphere n) y ≤ b) (L : ℕ) (hL : σ.card ≤ L)
    (z : zSlice D r h0) (hz : z.1.1.support ⊆ σ) :
    BalLab (n + 1) L (-cos b) fun _ => True :=
  ⟨(fun i => Eg (facePt σ hσ L i : GeoSphere n), faceW σ L z.1.1), by
    refine ⟨⟨fun i => norm_Eg _, fun i j _ => ?_⟩, trivial, ?_⟩
    · refine face_pair_le hb hσb ?_ ?_ <;>
      · simp only [facePt]; split_ifs <;> exact (σ.equivFin.symm _).2
    · refine ⟨fun i => ?_, fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
      · simp only [faceW]; split_ifs
        · exact Realization.nonneg _ z.1 _
        · exact le_rfl
      · rw [sum_face hσ hL (fun _ t => t) (fun _ => rfl)]
        rw [← Finsupp.sum_of_support_subset z.1.1 hz (fun _ t => t) (fun _ _ => rfl)]
        exact Realization.sum_eq_one _ z.1
      · rw [sum_face hσ hL (fun d t => t • Eg (d : GeoSphere n)) (fun _ => zero_smul _ _)]
        rw [← Finsupp.sum_of_support_subset z.1.1 hz (fun d t => t • Eg (d : GeoSphere n))
          (fun _ _ => zero_smul _ _)]
        exact z.2⟩

theorem faceLab_sum {b : ℝ} (hb : b ≤ π) (σ : Finset D) (hσ : σ.Nonempty)
    (hσb : ∀ x ∈ σ, ∀ y ∈ σ, dist (x : GeoSphere n) y ≤ b) (L : ℕ) (hL : σ.card ≤ L)
    (z : zSlice D r h0) (hz : z.1.1.support ⊆ σ) (f : Eu (n + 1) × ℝ → ℝ) :
    ∑ i, (faceLab hb σ hσ hσb L hL z hz).1.2 i *
        f ((faceLab hb σ hσ hσb L hL z hz).1.1 i, (faceLab hb σ hσ hσb L hL z hz).1.2 i) =
      ∑ d ∈ z.1.1.support, z.1.1 d * f (Eg (d : GeoSphere n), z.1.1 d) := by
  change ∑ i, faceW σ L z.1.1 i * f (Eg (facePt σ hσ L i : GeoSphere n), faceW σ L z.1.1 i) = _
  rw [sum_face hσ hL (fun d t => t * f (Eg (d : GeoSphere n), t)) (fun _ => zero_mul _)]
  symm
  refine Finset.sum_subset hz fun d _ hd => ?_
  rw [Finsupp.notMem_support_iff.mp hd, zero_mul]

theorem faceLab_key_eq {b : ℝ} (hb : b ≤ π) {σ σ' : Finset D} (hσ : σ.Nonempty)
    (hσ' : σ'.Nonempty) (hσb : ∀ x ∈ σ, ∀ y ∈ σ, dist (x : GeoSphere n) y ≤ b)
    (hσb' : ∀ x ∈ σ', ∀ y ∈ σ', dist (x : GeoSphere n) y ≤ b) {L : ℕ} (hL : σ.card ≤ L)
    (hL' : σ'.card ≤ L) (z : zSlice D r h0) (hz : z.1.1.support ⊆ σ)
    (hz' : z.1.1.support ⊆ σ') :
    lawKey (faceLab hb σ hσ hσb L hL z hz).1 = lawKey (faceLab hb σ' hσ' hσb' L hL' z hz').1 :=
  lawKey_eq_of_lawFun_eq fun f => by rw [faceLab_sum, faceLab_sum]

/-! ## The lift -/

variable (V : Finset D) {b : ℝ} (hb : b ≤ π)
  (hV : ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b)
  (L : ℕ) (hL : V.card ≤ L)

include hV in
theorem support_face_le (z : zSlice D r h0) (hz : z.1.1.support ⊆ V) :
    ∀ x ∈ z.1.1.support, ∀ y ∈ z.1.1.support, dist (x : GeoSphere n) y ≤ b :=
  fun x hx y hy => hV x (hz hx) y (hz hy) ((support_mem _ z.1).2 x hx y hy)

/-- **The lift of a finite part of the zero slice** to the non-merging law space `B'_L(b)`. -/
def liftAFun (z : finPart (h0 := h0) V) : BLaw (n + 1) L (-cos b) fun _ => True :=
  BLaw.mk (faceLab hb z.1.1.1.support (support_mem _ z.1.1).1
    (support_face_le V hV z.1 z.2) L ((card_le_card z.2).trans hL) z.1 subset_rfl)

theorem liftAFun_eq (z : finPart (h0 := h0) V) {σ : Finset D} (hσ : σ.Nonempty)
    (hσb : ∀ x ∈ σ, ∀ y ∈ σ, dist (x : GeoSphere n) y ≤ b) (hσL : σ.card ≤ L)
    (hz : z.1.1.1.support ⊆ σ) :
    liftAFun V hb hV L hL z = BLaw.mk (faceLab hb σ hσ hσb L hσL z.1 hz) :=
  BLaw.mk_eq_mk_iff.mpr (faceLab_key_eq hb _ _ _ _ _ _ _ _ _)

theorem continuous_liftAFun : Continuous (liftAFun (h0 := h0) V hb hV L hL) := by
  classical
  set ι := V.powerset.filter fun σ => σ ∈ vrD D r h0
  let s : ι → Set (finPart (h0 := h0) V) := fun σ => {z | z.1.1.1.support ⊆ σ.1}
  have hσ : ∀ σ : ι, σ.1 ∈ vrD D r h0 := fun σ => (mem_filter.mp σ.2).2
  have hσV : ∀ σ : ι, σ.1 ⊆ V := fun σ => mem_powerset.mp (mem_filter.mp σ.2).1
  have hσb : ∀ σ : ι, ∀ x ∈ σ.1, ∀ y ∈ σ.1, dist (x : GeoSphere n) y ≤ b := fun σ x hx y hy =>
    hV x (hσV σ hx) y (hσV σ hy) ((hσ σ).2 x hx y hy)
  have hcoord : Continuous fun z : finPart (h0 := h0) V => (z.1.1.1 : D → ℝ) :=
    (continuous_realization_coe _).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  refine LocallyFinite.continuous (f := s) (locallyFinite_of_finite s) ?_ (fun σ => ?_)
    (fun σ => ?_)
  · refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    exact ⟨⟨z.1.1.1.support, mem_filter.mpr ⟨mem_powerset.mpr z.2, support_mem _ z.1.1⟩⟩,
      show z.1.1.1.support ⊆ z.1.1.1.support from subset_rfl⟩
  · have : s σ = ⋂ d : D, ⋂ (_ : d ∉ σ.1),
        {z : finPart (h0 := h0) V | (z.1.1.1 : D → ℝ) d = 0} := by
      ext z
      simp only [s, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h d hd
        exact Finsupp.notMem_support_iff.mp fun hm => hd (h hm)
      · intro h d hd
        by_contra hdσ
        exact Finsupp.mem_support_iff.mp hd (h d hdσ)
    rw [this]
    exact isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply d).comp hcoord) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have hL' : σ.1.card ≤ L := (card_le_card (hσV σ)).trans hL
    have e : (s σ).domRestrict (liftAFun (h0 := h0) V hb hV L hL) = fun z =>
        BLaw.mk (faceLab hb σ.1 (hσ σ).1 (hσb σ) L hL' z.1.1 z.2) := by
      funext z
      exact liftAFun_eq V hb hV L hL z.1 (hσ σ).1 (hσb σ) hL' z.2
    rw [e]
    refine BLaw.continuous_mk.comp (Continuous.subtype_mk (Continuous.prodMk
      continuous_const ?_) _)
    exact continuous_faceW (μ := fun z : s σ => z.1.1.1.1)
      (hcoord.comp continuous_subtype_val)

/-- **The lift** `finPart V → B'_L(b)` as a continuous map. -/
def liftA : C(finPart (h0 := h0) V, BLaw (n + 1) L (-cos b) fun _ => True) :=
  ⟨liftAFun V hb hV L hL, continuous_liftAFun V hb hV L hL⟩

theorem liftA_apply (z : finPart (h0 := h0) V) :
    liftA V hb hV L hL z = liftAFun V hb hV L hL z := rfl

/-- The merged law of the lift is the law of the point. -/
theorem mergeB_liftA (z : finPart (h0 := h0) V) : mergeB (liftA V hb hV L hL z) = lawOf z.1.1 := by
  classical
  refine FiniteProbability.ext (Finsupp.ext fun a => ?_)
  change (mergeLab (faceLab hb _ _ _ L _ z.1 subset_rfl)).weights a = _
  rw [mergeLab_weights_apply, faceLab_sum (f := fun b => if b.1 = Eg a then 1 else 0)]
  by_cases ha : ∃ d : D, (d : GeoSphere n) = a
  · obtain ⟨d, rfl⟩ := ha
    rw [lawOf_apply, Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      have : Eg (d' : GeoSphere n) ≠ Eg (d : GeoSphere n) := fun h =>
        hd' (Subtype.ext (Eg_injective h))
      simp [this]
    · intro hd
      rw [Finsupp.notMem_support_iff.mp hd, zero_mul]
  · have h1 : (lawOf z.1.1).weights a = 0 := by
      rw [← Finsupp.notMem_support_iff]
      intro hm
      obtain ⟨d, -, hd⟩ := mem_support_lawOf.mp hm
      exact ha ⟨d, hd⟩
    rw [h1]
    refine Finset.sum_eq_zero fun d _ => ?_
    have : Eg (d : GeoSphere n) ≠ Eg a := fun h => ha ⟨d, Eg_injective h⟩
    simp [this]

end SphericalRips.Law
