import SphericalRips.RipsAttHomBundle
import TauCeti.Topology.Homotopy.OfApplyZero
import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Excision for an attachment `Q ∪_f D`

Let `(D, S)` be a pair with `S` closed and with a deformation neighbourhood: an open `O ⊇ S` and a
deformation of `D`, fixing `S` pointwise, keeping `O` in itself and pushing `O` into `S` at time
one. Let `Y` be obtained from a closed subset `Q` by attaching `D` along `S` through a continuous
map `Φ : D → Y`: `Φ` sends `S` into `Q` and `D ∖ S` injectively onto `Y ∖ Q`, and `Y` carries the
quotient topology of `Q ⊔ D` (`SphericalRips.AttHom.IsAttachment`). The attaching map `f = Φ|_S`
need not be injective, so `D → Y` is not an embedding. Then `Φ` induces isomorphisms
`Hₙ(D, S) ≅ Hₙ(Y, Q)` in every degree (`SphericalRips.AttHom.isIso_singularHomologyMap_attach`).

This is the excision step of the manuscript for `Y_d = Q_d ∪_f D_*` (Section `sec:conn`,
"By the Thom isomorphism for the rank-two disk bundle … `H_j(Y_d, Q_d) ≅ H_j(D_*, S_*)`"), and
for the later attachments of disk bundles on the two-sphere. For the associated disk bundles of
`SphericalRips.AttHom.AttDisk` the deformation is the fibrewise radial push
(`SphericalRips.AttHom.attPush`), and the resulting statements about `(Y, Q)` are
`SphericalRips.AttHom.isZero_attach`, `SphericalRips.AttHom.attach_eq_zsmul`,
`SphericalRips.AttHom.attachTopEquivInt`, `SphericalRips.AttHom.attachTopEquivZModTwo` and the
boundary of the fibre class `SphericalRips.AttHom.singularHomologyδ_attachFibreClass`.

The proof thickens `S` to `O` and `Q` to `N = Q ∪ Φ(O)` using the deformation and its extension
to `Y`, and then excises `S` and `Q`: the pairs `(D, O)` and `(Y, N)` both receive the pair
`(D ∖ S, O ∖ S)` by maps that are isomorphisms on relative homology, by open-cover excision
(`TopPair.isIso_singularHomologyMap_of_open_cover`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology Set

namespace SphericalRips.AttHom

/-- `Y` is obtained from the closed subset `Q` by attaching `D` along `S` through `Φ`: `Φ`
sends `S` into `Q`, is injective off `S` with values off `Q`, every point off `Q` is a value, and
`Y` has the quotient topology of `Q ⊔ D`. -/
structure IsAttachment {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y] (S : Set D)
    (Q : Set Y) (Φ : D → Y) : Prop where
  isClosed_sub : IsClosed Q
  mapsTo : MapsTo Φ S Q
  not_mem : ∀ x, x ∉ S → Φ x ∉ Q
  injOn : InjOn Φ Sᶜ
  cover : ∀ y, y ∉ Q → ∃ x, Φ x = y
  isQuotientMap : IsQuotientMap (Sum.elim (Subtype.val : Q → Y) Φ)

namespace IsAttachment

variable {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y] {S : Set D} {Q : Set Y}
  {Φ : D → Y} (hA : IsAttachment S Q Φ)
include hA

theorem continuous : Continuous Φ :=
  hA.isQuotientMap.continuous.comp continuous_inr

theorem mem_sub_iff (x : D) : Φ x ∈ Q ↔ x ∈ S :=
  ⟨fun h ↦ by_contra fun hx ↦ hA.not_mem x hx h, fun h ↦ hA.mapsTo h⟩

theorem eq_of_eq {x x' : D} (hx : x ∉ S) (h : Φ x = Φ x') : x = x' := by
  have hx' : x' ∉ S := fun hs ↦ hA.not_mem x hx (h ▸ hA.mapsTo hs)
  exact hA.injOn hx hx' h

/-- A subset of `Y` is open when its preimages in `Q` and `D` are. -/
theorem isOpen_of (U : Set Y) (hQ : IsOpen ((Subtype.val : Q → Y) ⁻¹' U))
    (hD : IsOpen (Φ ⁻¹' U)) : IsOpen U := by
  rw [← hA.isQuotientMap.isOpen_preimage]
  exact isOpen_sum_iff.2 ⟨hQ, hD⟩

/-- The attaching map is an open embedding off `S`. -/
theorem isOpenEmbedding_restrict (hS : IsClosed S) :
    IsOpenEmbedding (fun x : ↥Sᶜ ↦ Φ x) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hA.continuous.comp continuous_subtype_val) (fun x x' h ↦ Subtype.ext (hA.eq_of_eq x.2 h))
    fun U hU ↦ ?_
  obtain ⟨V, hV, rfl⟩ := hU
  refine hA.isOpen_of _ ?_ ?_
  · convert isOpen_empty
    ext ⟨q, hq⟩
    simp only [mem_preimage, mem_image, Subtype.exists, mem_compl_iff, mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro x hx _ h
    exact hA.not_mem x hx (h ▸ hq)
  · convert hV.inter hS.isOpen_compl using 1
    ext x
    simp only [mem_preimage, mem_image, Subtype.exists, mem_compl_iff, mem_inter_iff]
    constructor
    · rintro ⟨x', hx', hV', h⟩
      have := hA.eq_of_eq hx' h
      subst this
      exact ⟨hV', hx'⟩
    · rintro ⟨hV', hx⟩
      exact ⟨x, hx, hV', rfl⟩

/-- The thickening `Q ∪ Φ(O)` of `Q` by an open neighbourhood `O ⊇ S`. -/
theorem mem_thicken_iff {O : Set D} (hSO : S ⊆ O) (x : D) : Φ x ∈ Q ∪ Φ '' O ↔ x ∈ O := by
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact hSO ((hA.mem_sub_iff x).1 h)
    · by_cases hx : x ∈ S
      · exact hSO hx
      · rw [hA.eq_of_eq hx h.symm]; exact ho
  · exact fun h ↦ Or.inr ⟨x, h, rfl⟩

theorem isOpen_thicken {O : Set D} (hO : IsOpen O) (hSO : S ⊆ O) : IsOpen (Q ∪ Φ '' O) := by
  refine hA.isOpen_of _ ?_ ?_
  · convert isOpen_univ
    ext q
    simp only [mem_preimage, mem_univ, iff_true]
    exact Or.inl q.2
  · convert hO using 1
    ext x
    exact hA.mem_thicken_iff hSO x

end IsAttachment

variable {D Y : _root_.TopCat.{0}} {S : Set D} {Q : Set Y} {Φ : D ⟶ Y}

open scoped Classical in
/-- The homotopy of `Y` extending a deformation of `D` that fixes `S` pointwise. -/
def attachHomotopyFun (hA : IsAttachment S Q Φ) (Hd : C(unitInterval × D, D)) :
    unitInterval × Y → Y := fun p ↦
  if h : p.2 ∈ Q then p.2 else Φ (Hd (p.1, (hA.cover p.2 h).choose))

theorem attachHomotopyFun_inr (hA : IsAttachment S Q Φ) (Hd : C(unitInterval × D, D))
    (hHS : ∀ t, ∀ s ∈ S, Hd (t, s) = s) (t : unitInterval) (x : D) :
    attachHomotopyFun hA Hd (t, Φ x) = Φ (Hd (t, x)) := by
  unfold attachHomotopyFun
  split_ifs with h
  · rw [hHS t x ((hA.mem_sub_iff x).1 h)]
  · have hx : x ∉ S := fun hs ↦ h (hA.mapsTo hs)
    have hc := hA.eq_of_eq hx (hA.cover (Φ x) h).choose_spec.symm
    exact congrArg (fun z ↦ Φ (Hd (t, z))) hc.symm

theorem continuous_attachHomotopyFun (hA : IsAttachment S Q Φ) (Hd : C(unitInterval × D, D))
    (hHS : ∀ t, ∀ s ∈ S, Hd (t, s) = s) : Continuous (attachHomotopyFun hA Hd) := by
  refine hA.isQuotientMap.continuous_lift_prod_right ?_
  have : Continuous fun p : (unitInterval × Q) ⊕ (unitInterval × D) ↦
      Sum.elim (fun q : unitInterval × Q ↦ (q.2 : Y)) (fun q ↦ Φ (Hd q)) p := by
    refine continuous_sum_dom.2 ⟨continuous_subtype_val.comp continuous_snd, ?_⟩
    exact Φ.hom.continuous.comp Hd.continuous
  convert this.comp (Homeomorph.prodSumDistrib (X := unitInterval)).continuous using 1
  ext ⟨t, q | x⟩
  · simp only [Function.comp_apply]
    rw [show Homeomorph.prodSumDistrib (X := unitInterval) (t, Sum.inl q) = Sum.inl (t, q) from rfl]
    simp [attachHomotopyFun, q.2]
  · simp only [Function.comp_apply]
    rw [show Homeomorph.prodSumDistrib (X := unitInterval) (t, Sum.inr x) = Sum.inr (t, x) from rfl]
    exact attachHomotopyFun_inr hA Hd hHS t x

/-- **Excision for an attachment.** If `Y` is obtained from the closed subset `Q` by attaching
`D` along `S`, and `S` has a deformation neighbourhood in `D`, then `Φ` induces isomorphisms
`Hₙ(D, S) ≅ Hₙ(Y, Q)` on relative singular homology. -/
theorem isIso_singularHomologyMap_attach (hA : IsAttachment S Q Φ) (hS : IsClosed S) {O : Set D}
    (hO : IsOpen O) (hSO : S ⊆ O) (Hd : C(unitInterval × D, D)) (h0 : ∀ x, Hd (0, x) = x)
    (hHS : ∀ t, ∀ s ∈ S, Hd (t, s) = s) (hHO : ∀ t, ∀ x ∈ O, Hd (t, x) ∈ O)
    (h1 : ∀ x ∈ O, Hd (1, x) ∈ S) (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hA.mapsTo) R n) := by
  set N : Set Y := Q ∪ Φ '' O
  -- Step 1: `(D, S) → (D, O)`.
  obtain ⟨ρD, HD, hD₁, hD₂, hD₃⟩ := ContinuousMap.exists_homotopy_id_of_deformation Hd h0
    (fun t s hs ↦ (hHS t s hs).symm ▸ hs) hHO h1
  have hSO' : MapsTo (𝟙 D) S O := fun x hx ↦ hSO hx
  have i1 := TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy
    (ρ := _root_.TopCat.ofHom ρD) hSO' HD hD₁ hD₂ hD₃ R n
  -- Step 2: `(Y, Q) → (Y, N)`.
  let HY : C(unitInterval × Y, Y) :=
    ⟨attachHomotopyFun hA Hd, continuous_attachHomotopyFun hA Hd hHS⟩
  have hY0 : ∀ y, HY (0, y) = y := by
    intro y
    change attachHomotopyFun hA Hd (0, y) = y
    unfold attachHomotopyFun
    split_ifs with h
    · rfl
    · rw [h0]; exact (hA.cover y h).choose_spec
  have hYQ : ∀ (t : unitInterval), ∀ y ∈ Q, HY (t, y) ∈ Q := by
    intro t y hy
    change attachHomotopyFun hA Hd (t, y) ∈ Q
    simp [attachHomotopyFun, hy]
  have hYN : ∀ (t : unitInterval), ∀ y ∈ N, HY (t, y) ∈ N := by
    rintro t y (hy | ⟨o, ho, rfl⟩)
    · exact Or.inl (hYQ t y hy)
    · change attachHomotopyFun hA Hd (t, Φ o) ∈ N
      rw [attachHomotopyFun_inr hA Hd hHS]
      exact Or.inr ⟨_, hHO t o ho, rfl⟩
  have hY1 : ∀ y ∈ N, HY (1, y) ∈ Q := by
    rintro y (hy | ⟨o, ho, rfl⟩)
    · exact hYQ 1 y hy
    · change attachHomotopyFun hA Hd (1, Φ o) ∈ Q
      rw [attachHomotopyFun_inr hA Hd hHS]
      exact hA.mapsTo (h1 o ho)
  obtain ⟨ρY, HY', hY₁, hY₂, hY₃⟩ := ContinuousMap.exists_homotopy_id_of_deformation HY hY0 hYQ
    hYN hY1
  have hQN : MapsTo (𝟙 Y) Q N := fun x hx ↦ Or.inl hx
  have i2 := TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy
    (ρ := _root_.TopCat.ofHom ρY) hQN HY' hY₁ hY₂ hY₃ R n
  -- Step 3: excision of `S` and `Q`.
  have hΦO : MapsTo Φ O N := fun x hx ↦ Or.inr ⟨x, hx, rfl⟩
  let E : _root_.TopCat.{0} := _root_.TopCat.of ↥Sᶜ
  let jD : TopPair.ofSubset (X := E) {x | x.1 ∈ O} ⟶ TopPair.ofSubset O :=
    TopPair.ofSubsetMap (_root_.TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) fun _ hx ↦ hx
  let jY : TopPair.ofSubset (X := E) {x | x.1 ∈ O} ⟶ TopPair.ofSubset N :=
    TopPair.ofSubsetMap (_root_.TopCat.ofHom (Φ.hom.comp ⟨Subtype.val, continuous_subtype_val⟩))
      fun x hx ↦ hΦO hx
  have iD : IsIso (TopPair.singularHomologyMap jD R n) := by
    refine TopPair.isIso_singularHomologyMap_of_open_cover R jD IsEmbedding.subtypeVal ?_
      (fun b : Bool ↦ if b then O else Sᶜ) (fun b ↦ ?_) ?_ (fun b ↦ ?_) n
    · rintro x ⟨o, ho⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      change (x : ↥Sᶜ).1 ∈ O
      have h' : (o : ↥O).1 = (x : ↥Sᶜ).1 := ho
      rw [← h']; exact o.2
    · cases b
      · exact hS.isOpen_compl
      · exact hO
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ S
      · exact ⟨true, hSO hx⟩
      · exact ⟨false, hx⟩
    · cases b
      · right
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · left
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
  have iY : IsIso (TopPair.singularHomologyMap jY R n) := by
    refine TopPair.isIso_singularHomologyMap_of_open_cover R jY
      (hA.isOpenEmbedding_restrict hS).isEmbedding ?_
      (fun b : Bool ↦ if b then N else Qᶜ) (fun b ↦ ?_) ?_ (fun b ↦ ?_) n
    · rintro x ⟨y, hy⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      change (x : ↥Sᶜ).1 ∈ O
      rw [← hA.mem_thicken_iff hSO]
      have h' : (y : ↥N).1 = Φ (x : ↥Sᶜ).1 := hy
      rw [← h']; exact y.2
    · cases b
      · exact hA.isClosed_sub.isOpen_compl
      · exact hA.isOpen_thicken hO hSO
    · ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hy : y ∈ Q
      · exact ⟨true, Or.inl hy⟩
      · exact ⟨false, hy⟩
    · cases b
      · right
        intro y hy
        obtain ⟨x, rfl⟩ := hA.cover y hy
        have hx : x ∉ S := fun hs ↦ hy (hA.mapsTo hs)
        exact ⟨⟨x, hx⟩, rfl⟩
      · left
        intro y hy
        exact ⟨⟨y, hy⟩, rfl⟩
  have hjj : jD ≫ TopPair.ofSubsetMap Φ hΦO = jY := TopPair.hom_ext_of_fst _ (by ext; rfl)
  have i3 : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hΦO) R n) := by
    have : IsIso (TopPair.singularHomologyMap jD R n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hΦO) R n) := by
      rw [← TopPair.singularHomologyMap_comp, hjj]; exact iY
    exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap jD R n) _
  -- Step 4: the square.
  have hsq : TopPair.ofSubsetMap (𝟙 D) hSO' ≫ TopPair.ofSubsetMap Φ hΦO =
      TopPair.ofSubsetMap Φ hA.mapsTo ≫ TopPair.ofSubsetMap (𝟙 Y) hQN :=
    TopPair.hom_ext_of_fst _ (by ext; rfl)
  have : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hA.mapsTo) R n ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 Y) hQN) R n) := by
    rw [← TopPair.singularHomologyMap_comp, ← hsq, TopPair.singularHomologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 Y) hQN) R n)

end SphericalRips.AttHom
