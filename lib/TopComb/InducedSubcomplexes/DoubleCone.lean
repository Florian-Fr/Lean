module

public import TopComb.InducedSubcomplexes.Balanced

/-!
# Unions of two cones and balanced complexes

* `TopComb.InducedSubcomplexes.isConnBelow_of_color`,
  `TopComb.InducedSubcomplexes.isAcyclicBelow_of_color`: let `W` be a set of pairwise nonadjacent
  vertices of `K`, one of which is joined to all faces outside of `W`. If the links of the other
  vertices in `W` are `(n - 1)`-connected, then `K` is `n`-connected; similarly for homology.
* `TopComb.InducedSubcomplexes.doubleCone L X`: for complexes `L ≤ X` the union of the cone over `X`
  and of the cone over `L` with a second apex.
* `TopComb.InducedSubcomplexes.isColorBalanced_doubleCone`: if `L` and `X` are balanced with the
  same nonempty set of colors, so is the union of the cones, with a new color for the two apices.
* `TopComb.InducedSubcomplexes.isConnBelow_doubleCone`: **if moreover `X` is homotopy Cohen–Macaulay
  and `L` is Cohen–Macaulay over `ℤ`, then the subcomplexes of the double cone for all nonempty sets
  `J` of colors are `(|J| - 2)`-connected.** But the link of the second apex is `L`, so the double
  cone is not homotopy Cohen–Macaulay if `L` is not
  (`TopComb.InducedSubcomplexes.not_isHomotopyCohenMacaulay_doubleCone`).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Nerve
  TopologicalSpace

namespace TopComb.InducedSubcomplexes

/-! ### A color with an apex -/

section Color

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {W : Set ι} {w₀ : ι}
  {n : ℕ}

theorem isCone_fullSub_color (hw₀ : w₀ ∈ W) (hw₀K : {w₀} ∈ K)
    (hcone : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ W) → insert w₀ σ ∈ K) :
    IsCone (fullSub K {v | v ∈ W → v = w₀}) w₀ where
  apex_mem := ⟨hw₀K, fun v hv _ => mem_singleton.1 (mem_coe.1 hv)⟩
  insert_mem := by
    intro σ hσ
    refine ⟨?_, fun v hv => ?_⟩
    · by_cases h : w₀ ∈ σ
      · rw [insert_eq_of_mem h]
        exact hσ.1
      · exact hcone σ hσ.1 fun v hv hvW => h (hσ.2 hv hvW ▸ hv)
    · rcases mem_insert.1 (mem_coe.1 hv) with rfl | hv
      · exact fun _ => rfl
      · exact hσ.2 hv

omit [DecidableEq ι] in
theorem exists_eq_singleton_of_color (hW : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, v ∈ W → w ∈ W → v = w)
    {σ : Finset ι} (hσ : σ ∈ K) (hσW : ∀ v ∈ σ, v ∉ {v | v ∈ W → v = w₀}) :
    ∃ w ∈ W, w ≠ w₀ ∧ σ = {w} := by
  have hσW' : ∀ v ∈ σ, v ∈ W ∧ v ≠ w₀ := fun v hv => by simpa using hσW v hv
  obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨w, (hσW' w hw).1, (hσW' w hw).2, eq_singleton_iff_unique_mem.2 ⟨hw, fun v hv =>
    hW σ hσ v hv w hw (hσW' v hv).1 (hσW' w hw).1⟩⟩

/-- Let `W` be a set of pairwise nonadjacent vertices of `K`, and let `w₀ ∈ W` be a vertex such that
`σ ∪ {w₀}` is a face for all faces `σ` without vertices in `W`. If the links of the other vertices
in `W` are `(n - 1)`-connected, then `K` is `n`-connected. -/
theorem isConnBelow_of_color (hw₀ : w₀ ∈ W) (hw₀K : {w₀} ∈ K)
    (hW : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, v ∈ W → w ∈ W → v = w)
    (hcone : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ W) → insert w₀ σ ∈ K)
    (hlk : ∀ w ∈ W, w ≠ w₀ → {w} ∈ K → IsConnBelow n (Poly (link K {w}))) :
    IsConnBelow (n + 1) (Poly K) := by
  have := contractibleSpace_poly_top_of_isCone (isCone_fullSub_color hw₀ hw₀K hcone)
  refine isConnBelow_of_fullSub (A := {v | v ∈ W → v = w₀}) (N := 1) (fun σ hσ hσW => ?_)
    (fun σ hσ hσW => ?_) (IsConnBelow.of_contractibleSpace _)
  · obtain ⟨w, -, -, rfl⟩ := exists_eq_singleton_of_color hW hσ hσW
    exact (card_singleton w).le
  · obtain ⟨w, hw, hne, rfl⟩ := exists_eq_singleton_of_color hW hσ hσW
    exact hlk w hw hne hσ

/-- Let `W` be a set of pairwise nonadjacent vertices of `K`, and let `w₀ ∈ W` be a vertex such that
`σ ∪ {w₀}` is a face for all faces `σ` without vertices in `W`. If the reduced homology of the links
of the other vertices in `W` vanishes in the degrees below `n - 1`, then the reduced homology of `K`
vanishes in the degrees below `n`. -/
theorem isAcyclicBelow_of_color [Small.{0} ι] {R : Type*} [CommRing R] (hw₀ : w₀ ∈ W)
    (hw₀K : {w₀} ∈ K)
    (hW : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, v ∈ W → w ∈ W → v = w)
    (hcone : ∀ σ ∈ K, (∀ v ∈ σ, v ∉ W) → insert w₀ σ ∈ K)
    (hlk : ∀ w ∈ W, w ≠ w₀ → {w} ∈ K → IsAcyclicBelow R (link K {w}) n) :
    IsAcyclicBelow R K (n + 1) := by
  have := contractibleSpace_poly_top_of_isCone (isCone_fullSub_color hw₀ hw₀K hcone)
  refine isAcyclicBelow_of_fullSub (A := {v | v ∈ W → v = w₀}) (N := 1) (fun σ hσ hσW => ?_)
    (fun σ hσ hσW => ?_) (isAcyclicBelow_of_isConnBelow (IsConnBelow.of_contractibleSpace _))
  · obtain ⟨w, -, -, rfl⟩ := exists_eq_singleton_of_color hW hσ hσW
    exact (card_singleton w).le
  · obtain ⟨w, hw, hne, rfl⟩ := exists_eq_singleton_of_color hW hσ hσW
    exact hlk w hw hne hσ

end Color

/-! ### The double cone -/

section DoubleCone

variable {V κ : Type*} [DecidableEq V] [DecidableEq κ] {L X M : PreAbstractSimplicialComplex V}
  {t : V → κ} {C : Finset κ}

/-- The union of the cone over `X` with apex `inr false` and of the cone over `L` with apex
`inr true`. -/
def doubleCone (L X : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (V ⊕ Bool) where
  faces := {σ | σ.Nonempty ∧ ∃ b : Bool, ∃ ρ ∈ augFaces (bif b then L else X),
    σ ⊆ insert (.inr b) (ρ.image .inl)}
  isRelLowerSet_faces := fun _ ⟨hne, b, ρ, hρ, hσ⟩ =>
    ⟨hne, fun _ hτ hτne => ⟨hτne, b, ρ, hρ, hτ.trans hσ⟩⟩

theorem mem_doubleCone {σ : Finset (V ⊕ Bool)} : σ ∈ doubleCone L X ↔ σ.Nonempty ∧ ∃ b : Bool,
    ∃ ρ ∈ augFaces (bif b then L else X), σ ⊆ insert (.inr b) (ρ.image .inl) := Iff.rfl

/-- The link of an apex is the complex below it. -/
theorem link_doubleCone (b : Bool) :
    link (doubleCone L X) {.inr b} = (bif b then L else X).map Sum.inl := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_map_iff, disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hb, -, b', ρ, hρ, hσ⟩
    obtain rfl : b = b' := by simpa using hσ (mem_union_right _ (mem_singleton_self _))
    have hσρ : σ ⊆ ρ.image Sum.inl := fun v hv => (mem_insert.1
      (hσ (mem_union_left _ hv))).resolve_left fun h => hb (h ▸ hv)
    obtain ⟨τ, hτ, rfl⟩ := subset_image_iff.1 hσρ
    exact ⟨τ, (mem_augFaces_of_nonempty (image_nonempty.1 hne)).1 (augFaces_down _ hρ _ hτ), rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨((bif b then L else X).isRelLowerSet_faces hρ).1.image _, by simp, by simp, b, ρ,
      .inr hρ, by rw [union_comm]; rfl⟩

/-- The faces without apex are the faces of `X`. -/
theorem mem_doubleCone_iff_of_inr_notMem (hLX : L ≤ X) {σ : Finset (V ⊕ Bool)}
    (hσ : ∀ b, .inr b ∉ σ) : σ ∈ doubleCone L X ↔ σ ∈ X.map Sum.inl := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨hne, b, ρ, hρ, hs⟩
    have hσρ : σ ⊆ ρ.image Sum.inl := fun v hv => (mem_insert.1 (hs hv)).resolve_left
      fun h => hσ b (h ▸ hv)
    obtain ⟨τ, hτ, rfl⟩ := subset_image_iff.1 hσρ
    have h := (mem_augFaces_of_nonempty (image_nonempty.1 hne)).1 (augFaces_down _ hρ _ hτ)
    refine ⟨τ, ?_, rfl⟩
    cases b
    · exact h
    · exact hLX h
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨(X.isRelLowerSet_faces hρ).1.image _, false, ρ, .inr hρ, subset_insert _ _⟩

/-- The coloring of the double cone: the two apices have a new color. -/
def coneColoring (t : V → κ) : V ⊕ Bool → Option κ := Sum.elim (some ∘ t) fun _ => none

/-- The double cone over balanced complexes is balanced. -/
theorem isColorBalanced_doubleCone (hL : IsColorBalanced L t C) (hX : IsColorBalanced X t C)
    (hLne : L ≠ ⊥) (hXne : X ≠ ⊥) :
    IsColorBalanced (doubleCone L X) (coneColoring t) (insertNone C) := by
  have hbal : ∀ b : Bool, IsColorBalanced (bif b then L else X) t C := by
    rintro (_ | _)
    · exact hX
    · exact hL
  have hne : ∀ b : Bool, (bif b then L else X) ≠ ⊥ := by
    rintro (_ | _)
    · exact hXne
    · exact hLne
  refine ⟨?_, ?_⟩
  · rintro σ ⟨-, b, ρ, hρ, hσ⟩
    refine Set.InjOn.mono (coe_subset.2 hσ) ?_
    have hinj : Set.InjOn t (ρ : Set V) := by
      rcases hρ with rfl | hρ
      · simp
      · exact (hbal b).injOn ρ hρ
    intro v hv w hw hvw
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at hv hw
    rcases hv with rfl | ⟨v, hv, rfl⟩ <;> rcases hw with rfl | ⟨w, hw, rfl⟩
    · rfl
    · simp [coneColoring] at hvw
    · simp [coneColoring] at hvw
    · exact congrArg _ (hinj hv hw (by simpa [coneColoring] using hvw))
  · rintro σ ⟨-, b, ρ, hρ, hσ⟩
    obtain ⟨τ, hτ, hρτ, hC⟩ : ∃ τ ∈ (bif b then L else X), ρ ⊆ τ ∧ τ.image t = C := by
      rcases hρ with rfl | hρ
      · obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot (hne b)
        obtain ⟨ρ, hρ, -, hC⟩ := (hbal b).exists_image_eq τ hτ
        exact ⟨ρ, hρ, empty_subset _, hC⟩
      · exact (hbal b).exists_image_eq ρ hρ
    refine ⟨insert (.inr b) (τ.image .inl), ⟨insert_nonempty _ _, b, τ, .inr hτ, Subset.rfl⟩,
      hσ.trans (insert_subset_insert _ (image_mono _ hρτ)), ?_⟩
    rw [image_insert, image_image, ← hC]
    ext (_ | c) <;> simp [coneColoring]

omit [DecidableEq κ] in
/-- The color-selected subcomplexes of the copy of `M`. -/
theorem fullSub_map_inl (J : Finset (Option κ)) :
    fullSub (M.map Sum.inl) (coneColoring t ⁻¹' J) =
      (fullSub M (t ⁻¹' (eraseNone J : Finset κ))).map Sum.inl := by
  refine SetLike.ext fun σ => ⟨?_, ?_⟩
  · rintro ⟨h, hJ⟩
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
    refine mem_map_iff.2 ⟨τ, ⟨hτ, fun v hv => ?_⟩, rfl⟩
    exact mem_coe.2 (mem_eraseNone.2 (hJ (mem_coe.2 (mem_image_of_mem Sum.inl hv))))
  · intro h
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 h
    refine ⟨mem_map_iff.2 ⟨τ, hτ.1, rfl⟩, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hv)
    exact mem_eraseNone.1 (mem_coe.1 (hτ.2 hw))

theorem not_isHomotopyCohenMacaulay_doubleCone (hL : ¬ IsHomotopyCohenMacaulay L) :
    ¬ IsHomotopyCohenMacaulay (doubleCone L X) := fun h => hL <| by
  have := h.link {.inr true}
  rw [link_doubleCone] at this
  exact (isHomotopyCohenMacaulay_map_iff Sum.inl_injective).1 this

end DoubleCone

section Connectivity

variable {V : Type} {κ : Type*} [DecidableEq V] [DecidableEq κ]
  {L X : PreAbstractSimplicialComplex V} {t : V → κ} {C : Finset κ}

/-- **The color-selected subcomplexes of a double cone.** Let `L ≤ X` be nonempty balanced complexes
with the colors `C`, let `X` be homotopy Cohen–Macaulay, and let `L` be Cohen–Macaulay over `ℤ`.
Then the subcomplex of the double cone for every nonempty set `J` of colors is
`(|J| - 2)`-connected. -/
theorem isConnBelow_doubleCone (hLX : L ≤ X) (hL : IsColorBalanced L t C)
    (hX : IsColorBalanced X t C) (hLne : L ≠ ⊥) (hXne : X ≠ ⊥) (hLCM : IsCohenMacaulay ℤ L)
    (hXCM : IsHomotopyCohenMacaulay X) {J : Finset (Option κ)} (hJ : J ⊆ insertNone C)
    (hJne : J.Nonempty) :
    IsConnBelow (J.card - 1) (Poly (fullSub (doubleCone L X) (coneColoring t ⁻¹' J))) := by
  have hJ' : eraseNone J ⊆ C := fun c hc => by
    simpa using hJ (mem_eraseNone.1 hc)
  by_cases hnone : none ∈ J
  · have hcard : J.card = (eraseNone J).card + 1 := by
      rw [card_eraseNone_of_mem hnone, Nat.sub_add_cancel hJne.card_pos]
    rw [hcard, Nat.add_sub_cancel]
    have hinr : ∀ b, (.inr b : V ⊕ Bool) ∈ coneColoring t ⁻¹' (J : Set (Option κ)) := fun _ => hnone
    have hK : ∀ b, {.inr b} ∈ fullSub (doubleCone L X) (coneColoring t ⁻¹' J) := fun b =>
      ⟨⟨singleton_nonempty _, b, ∅, .inl rfl, by simp⟩, fun v hv => by
        rw [mem_coe, mem_singleton] at hv
        exact hv ▸ hinr b⟩
    generalize hn : (eraseNone J).card = n at *
    obtain _ | n := n
    · exact (isConnBelow_zero _).2 (NerveConn.nonempty_poly_of_mem (hK true))
    -- the link of the second apex
    have hlk : link (fullSub (doubleCone L X) (coneColoring t ⁻¹' J)) {.inr true} =
        (fullSub L (t ⁻¹' (eraseNone J : Finset κ))).map Sum.inl := by
      rw [link_fullSub (fun v hv => by rw [mem_singleton.1 hv]; exact hinr true), link_doubleCone]
      exact fullSub_map_inl J
    have hlkA : IsAcyclicBelow ℤ
        (link (fullSub (doubleCone L X) (coneColoring t ⁻¹' J)) {.inr true}) (n + 1) := by
      rw [hlk, isAcyclicBelow_map_iff Sum.inl_injective, ← hn]
      exact (isCohenMacaulay_iff_colorSelected hL hLne).1 hLCM _ hJ'
    have hW : ∀ σ ∈ fullSub (doubleCone L X) (coneColoring t ⁻¹' J), ∀ v ∈ σ, ∀ w ∈ σ,
        v ∈ Set.range (Sum.inr : Bool → V ⊕ Bool) → w ∈ Set.range (Sum.inr : Bool → V ⊕ Bool) →
          v = w := by
      rintro σ ⟨⟨-, b, ρ, -, hσ⟩, -⟩ _ hv _ hw ⟨v, rfl⟩ ⟨w, rfl⟩
      have h₁ : v = b := by simpa using hσ hv
      have h₂ : w = b := by simpa using hσ hw
      rw [h₁, h₂]
    have hcone : ∀ σ ∈ fullSub (doubleCone L X) (coneColoring t ⁻¹' J),
        (∀ v ∈ σ, v ∉ Set.range (Sum.inr : Bool → V ⊕ Bool)) →
          insert (.inr false) σ ∈ fullSub (doubleCone L X) (coneColoring t ⁻¹' J) := by
      rintro σ ⟨hσ, hσJ⟩ hr
      obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 ((mem_doubleCone_iff_of_inr_notMem hLX fun b hb =>
        hr _ hb ⟨b, rfl⟩).1 hσ)
      refine ⟨⟨insert_nonempty _ _, false, ρ, .inr hρ, Subset.rfl⟩, fun v hv => ?_⟩
      rcases mem_insert.1 (mem_coe.1 hv) with rfl | hv
      · exact hinr false
      · exact hσJ hv
    have hother : ∀ w ∈ Set.range (Sum.inr : Bool → V ⊕ Bool), w ≠ .inr false →
        w = .inr true := by
      rintro _ ⟨_ | _, rfl⟩ h
      · exact absurd rfl h
      · rfl
    refine isConnBelow_poly_of_isAcyclicBelow ?_ fun h2 => ?_
    · exact isAcyclicBelow_of_color (Set.mem_range_self false) (hK false) hW hcone
        fun w hw hne _ => by
          rw [hother w hw hne]
          exact hlkA
    · refine isConnBelow_two_iff_simplyConnectedSpace.1 (isConnBelow_of_color
        (Set.mem_range_self false) (hK false) hW hcone fun w hw hne _ => ?_)
      rw [hother w hw hne]
      exact isConnBelow_one_of_isAcyclicBelow (hlkA.mono h2)
  · have hJe : (eraseNone J).card = J.card := card_eraseNone_of_notMem hnone
    have : fullSub (doubleCone L X) (coneColoring t ⁻¹' J) =
        (fullSub X (t ⁻¹' (eraseNone J : Finset κ))).map Sum.inl := by
      rw [← fullSub_map_inl]
      refine SetLike.ext fun σ => and_congr_left fun hσ =>
        mem_doubleCone_iff_of_inr_notMem hLX fun b hb => hnone (hσ hb)
    rw [this, isConnBelow_poly_map_iff Sum.inl_injective, ← hJe]
    exact isConnBelow_fullSub_colorSelected hXCM hX hXne hJ' (card_pos.1 (hJe ▸ hJne.card_pos))

end Connectivity

end TopComb.InducedSubcomplexes
