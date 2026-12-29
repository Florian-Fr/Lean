module

public import TopComb.TolerantTverberg.Marked.Obstruction
public import TopComb.Index.CarrierExtension
public import TopComb.Connectivity.ArrangementComplement

@[expose] public section

/-!
# Extension of equivariant maps on the join over the faces of one dimension

* `exists_extension_face`: a map on the boundary of a face with `n + 2` vertices, with values in a
  set `Z` in which every map `Sⁿ → Z` is null-homotopic, extends over the face with values in `Z`
  (`CarrierExtension.exists_extension_face`, for faces as subsets of `ℝ^V`).
* `nullhomotopic_compl_diagonal`: every map from `Sⁿ` to the complement of `L` in `(ℝ^b)^G` is
  null-homotopic if `n + 2 ≤ (|G| - 1) b`.
* `exists_equivariant_step`: an equivariant map on the points of `G^{*W}` with at most `k` nonzero
  coordinates and an extension over each face with `k + 1` vertices give an equivariant map on the
  points with at most `k + 1` nonzero coordinates.
-/

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

/-! ### Faces and boundaries -/

section Faces

variable {V Y : Type*} [Fintype V] {s t : Finset V} {x : V → ℝ}

/-- The boundary of the face spanned by the finite set `s`. -/
def faceBoundary (s : Finset V) : Set (V → ℝ) := {x ∈ face (s : Set V) | ∃ v ∈ s, x v = 0}

theorem faceBoundary_subset (s : Finset V) : faceBoundary s ⊆ face (s : Set V) := fun _ hx => hx.1

theorem mem_face_iff_supp : x ∈ face (s : Set V) ↔ x ∈ simplex V ∧ TopComb.supp x ⊆ s := by
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · by_contra hvs
    exact TopComb.mem_supp.1 hv (h v hvs)
  · by_contra hvx
    exact hv (h (TopComb.mem_supp.2 hvx))

theorem mem_faceBoundary_iff_supp :
    x ∈ faceBoundary s ↔ x ∈ simplex V ∧ TopComb.supp x ⊂ s := by
  rw [faceBoundary, Set.mem_ofPred_eq, mem_face_iff_supp, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  simp only [not_subset, TopComb.notMem_supp]

theorem supp_nonempty (hx : x ∈ simplex V) : (TopComb.supp x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ v, x v = 0 := fun v => TopComb.notMem_supp.1 (by simp [h])
  simpa [h0] using hx.2

theorem mem_face_supp (hx : x ∈ simplex V) : x ∈ face (TopComb.supp x : Set V) :=
  mem_face_iff_supp.2 ⟨hx, subset_rfl⟩

variable [TopologicalSpace Y]

open AbstractSimplicialComplex TopComb.CarrierExtension in
/-- **Extension over a face.** A map on the boundary of a face with `n + 2` vertices, with values in
a set `Z` in which every map `Sⁿ → Z` is null-homotopic, extends to the face with values in `Z`. -/
theorem exists_extension_face {n : ℕ} (hs : #s = n + 2) {Z : Set Y}
    (hZ : ∀ g : C(TopComb.Examples.Sphere n, Z), g.Nullhomotopic) {h : (V → ℝ) → Y}
    (hc : ContinuousOn h (faceBoundary s)) (hm : Set.MapsTo h (faceBoundary s) Z) :
    ∃ F : (V → ℝ) → Y, ContinuousOn F (face (s : Set V)) ∧ Set.MapsTo F (face (s : Set V)) Z ∧
      Set.EqOn F h (faceBoundary s) := by
  classical
  let K : AbstractSimplicialComplex V := ⊤
  have hne : s.Nonempty := card_pos.1 (by omega)
  have hsK : s ∈ K := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne
  let c : K.Realization → V → ℝ := fun p => p.1
  have hcc : Topology.IsClosedEmbedding c :=
    K.isClosedEmbedding_realization_coe (Set.toFinite _)
  have hcs : ∀ p, c p ∈ simplex V := fun p => ⟨Realization.nonneg K p, by
    rw [← Realization.sum_eq_one K p, Finsupp.sum_fintype _ _ fun _ => rfl]⟩
  have hsupp : ∀ p, TopComb.supp (c p) = p.1.support := fun p => by
    ext v
    rw [TopComb.mem_supp, Finsupp.mem_support_iff]
  have hsurj : ∀ x ∈ simplex V, ∃ p, c p = x := by
    intro x hx
    have : x ∈ Set.range c := by
      rw [range_realization_coe_top]
      refine ⟨⟨Finsupp.equivFunOnFinite.symm x, fun v => hx.1 v, ?_⟩, rfl⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hx.2
    exact this
  have : Nonempty K.Realization := ⟨AbstractSimplicialComplex.vertex K hne.choose⟩
  choose! R hR using hsurj
  have hRc : ContinuousOn R (simplex V) := by
    rw [hcc.isInducing.continuousOn_iff]
    exact continuousOn_id.congr fun x hx => hR x hx
  obtain ⟨F, hF, hFZ, hFh⟩ := TopComb.CarrierExtension.exists_extension_face hsK hs hZ
    (h := h ∘ c)
    (hc.comp hcc.continuous.continuousOn fun p hp =>
      mem_faceBoundary_iff_supp.2 ⟨hcs p, (hsupp p).symm ▸ hp⟩)
    (fun p hp => hm (mem_faceBoundary_iff_supp.2 ⟨hcs p, (hsupp p).symm ▸ hp⟩))
  have hmem : ∀ x ∈ face (s : Set V), R x ∈ closedFace K s := fun x hx => by
    change (R x).1.support ⊆ s
    rw [← hsupp, hR x hx.1]
    exact (mem_face_iff_supp.1 hx).2
  refine ⟨F ∘ R, hF.comp (hRc.mono fun x hx => hx.1) hmem, fun x hx => hFZ _ (hmem x hx),
    fun x hx => ?_⟩
  have h1 := mem_faceBoundary_iff_supp.1 hx
  change F (R x) = h x
  rw [hFh _ (by rw [← hsupp, hR x h1.1]; exact h1.2), Function.comp_apply, hR x h1.1]

end Faces

/-! ### The complement of `L` -/

/-- Every map from `Sⁿ` to the complement of `L` in `(ℝ^b)^G` is null-homotopic if
`n + 2 ≤ (|G| - 1) b`. -/
theorem nullhomotopic_compl_diagonal {G : Type*} [Fintype G] {b n : ℕ}
    (h : n + 2 ≤ (Fintype.card G - 1) * b)
    (g : C(TopComb.Examples.Sphere n, ((diagonal G (Fin b → ℝ))ᶜ : Set _))) :
    g.Nullhomotopic := by
  let c : (Fin b → ℝ) →ₗ[ℝ] G → Fin b → ℝ := LinearMap.pi fun _ => LinearMap.id
  have hG : Nonempty G := by
    by_contra hG
    rw [not_nonempty_iff] at hG
    simp at h
  have hL : diagonal G (Fin b → ℝ) =
      TopComb.Arrangement.arr (fun _ : Unit => 0) fun _ => LinearMap.range c := by
    ext y
    simp only [TopComb.Arrangement.mem_arr, sub_zero, LinearMap.mem_range, exists_const]
    refine ⟨fun hy => ⟨y hG.some, funext fun a => hy _ _⟩, ?_⟩
    rintro ⟨z, rfl⟩ a a'
    rfl
  revert g
  rw [hL]
  intro g
  refine TopComb.Arrangement.nullhomotopic_of_arrangement _ _ (fun _ => ?_) g
  have h1 := LinearMap.finrank_range_le c
  have h2 : (Fintype.card G - 1) * b + b = Fintype.card G * b := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel Fintype.card_pos]
  simp only [finrank_euclideanSpace_fin, Module.finrank_pi_fintype, Module.finrank_self,
    sum_const, card_univ, smul_eq_mul, Fintype.card_fin, mul_one] at h1 ⊢
  omega

/-! ### Faces of the join -/

variable {G U E : Type*} {s : Finset (U × G)}

/-- The finite set `s` spans a face of the join `G^{*U}`: it contains at most one of the vertices
`(u, g)`, `g ∈ G`, for every `u`. -/
def IsJoinFace (s : Finset (U × G)) : Prop := ∀ u a a', (u, a) ∈ s → (u, a') ∈ s → a = a'

theorem IsJoinFace.mono {t : Finset (U × G)} (hs : IsJoinFace s) (h : t ⊆ s) : IsJoinFace t :=
  fun u a a' h1 h2 => hs u a a' (h h1) (h h2)

section Supports

variable [Fintype G] [Fintype U] {W : Finset U} {x : U × G → ℝ}

theorem isJoinFace_supp (hx : x ∈ joinSpace G U) : IsJoinFace (TopComb.supp x) :=
  fun u a a' h h' => hx.2 u a a' (TopComb.mem_supp.1 h) (TopComb.mem_supp.1 h')

theorem mem_joinOver_of_face (hs : IsJoinFace s) (hsW : ∀ v ∈ s, v.1 ∈ W)
    (hx : x ∈ face (s : Set (U × G))) : x ∈ joinOver G W := by
  have h := (mem_face_iff_supp.1 hx).2
  exact ⟨⟨hx.1, fun u a a' h1 h2 => hs u a a' (h (TopComb.mem_supp.2 h1))
    (h (TopComb.mem_supp.2 h2))⟩, fun u a h1 => hsW _ (h (TopComb.mem_supp.2 h1))⟩

/-- The points of `G^{*W}` with at most `k` nonzero coordinates. -/
def joinSkel (G : Type*) {U : Type*} [Fintype G] [Fintype U] (W : Finset U) (k : ℕ) :
    Set (U × G → ℝ) := {x ∈ joinOver G W | #(TopComb.supp x) ≤ k}

theorem face_subset_joinSkel {k : ℕ} (hs : IsJoinFace s) (hsW : ∀ v ∈ s, v.1 ∈ W) (hk : #s ≤ k) :
    face (s : Set (U × G)) ⊆ joinSkel G W k := fun _ hx =>
  ⟨mem_joinOver_of_face hs hsW hx, (card_le_card (mem_face_iff_supp.1 hx).2).trans hk⟩

theorem faceBoundary_subset_joinSkel {k : ℕ} (hs : IsJoinFace s) (hsW : ∀ v ∈ s, v.1 ∈ W)
    (hk : #s ≤ k + 1) : faceBoundary s ⊆ joinSkel G W k := fun _ hx =>
  ⟨mem_joinOver_of_face hs hsW hx.1,
    Nat.lt_succ_iff.1 ((card_lt_card (mem_faceBoundary_iff_supp.1 hx).2).trans_le hk)⟩

theorem joinSkel_zero : joinSkel G W 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  exact (supp_nonempty hx.1.1.1).card_pos.ne' (Nat.le_zero.1 hx.2)

/-- `G^{*W}` has dimension at most `|W| - 1`. -/
theorem joinSkel_eq_joinOver {k : ℕ} (hk : #W ≤ k) : joinSkel G W k = joinOver G W := by
  refine Set.Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, le_trans ?_ hk⟩
  refine card_le_card_of_injOn Prod.fst (fun v hv => hx.2 v.1 v.2 (TopComb.mem_supp.1 hv)) ?_
  rintro ⟨u, a⟩ h ⟨u', a'⟩ h' (rfl : u = u')
  rw [isJoinFace_supp hx.1 u a a' h h']

/-- Continuity on a skeleton can be tested on the faces. -/
theorem continuousOn_joinSkel [TopologicalSpace E] {k : ℕ} {h : (U × G → ℝ) → E}
    (hh : ∀ s : Finset (U × G), IsJoinFace s → (∀ v ∈ s, v.1 ∈ W) → #s ≤ k →
      ContinuousOn h (face (s : Set (U × G)))) : ContinuousOn h (joinSkel G W k) := by
  have heq : joinSkel G W k = ⋃ s : {s : Finset (U × G) //
      IsJoinFace s ∧ (∀ v ∈ s, v.1 ∈ W) ∧ #s ≤ k}, face (s.1 : Set (U × G)) := by
    refine Set.Subset.antisymm (fun x hx => Set.mem_iUnion.2 ⟨⟨TopComb.supp x,
      isJoinFace_supp hx.1.1, fun v hv => hx.1.2 v.1 v.2 (TopComb.mem_supp.1 hv), hx.2⟩,
      mem_face_supp hx.1.1.1⟩) (Set.iUnion_subset fun s =>
        face_subset_joinSkel s.2.1 s.2.2.1 s.2.2.2)
  rw [heq]
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun s => isClosed_face _)
    fun s => hh s.1 s.2.1 s.2.2.1 s.2.2.2

end Supports

/-! ### The action on faces -/

section Action

variable [Group G]

open Classical in
/-- The action of `G` on finite sets of vertices. -/
def shiftSet (g : G) (s : Finset (U × G)) : Finset (U × G) := s.image fun v => (v.1, g * v.2)

theorem mem_shiftSet {g : G} {u : U} {a : G} : (u, a) ∈ shiftSet g s ↔ (u, g⁻¹ * a) ∈ s := by
  classical
  simp only [shiftSet, mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨u', a', h, rfl, rfl⟩
    simpa using h
  · exact fun h => ⟨u, _, h, rfl, by simp⟩

theorem shiftSet_shiftSet (g h : G) (s : Finset (U × G)) :
    shiftSet g (shiftSet h s) = shiftSet (g * h) s := by
  ext ⟨u, a⟩
  simp [mem_shiftSet, mul_assoc]

@[simp] theorem shiftSet_one (s : Finset (U × G)) : shiftSet 1 s = s := by
  ext ⟨u, a⟩
  simp [mem_shiftSet]

theorem card_shiftSet (g : G) (s : Finset (U × G)) : #(shiftSet g s) = #s := by
  classical
  refine card_image_of_injective _ fun v w h => ?_
  simpa [Prod.ext_iff] using h

theorem shiftSet_mono {t : Finset (U × G)} (g : G) (h : s ⊆ t) : shiftSet g s ⊆ shiftSet g t := by
  classical
  exact image_subset_image h

theorem IsJoinFace.shiftSet (hs : IsJoinFace s) (g : G) : IsJoinFace (shiftSet g s) :=
  fun u _ _ h h' => mul_left_cancel (hs u _ _ (mem_shiftSet.1 h) (mem_shiftSet.1 h'))

theorem fst_mem_of_mem_shiftSet {W : Finset U} (hs : ∀ v ∈ s, v.1 ∈ W) (g : G) :
    ∀ v ∈ shiftSet g s, v.1 ∈ W := fun v hv => hs (v.1, g⁻¹ * v.2) (mem_shiftSet.1 hv)

/-- A choice of a label for every face that is equivariant. -/
theorem exists_faceLabel (G U : Type*) [Group G] : ∃ l : Finset (U × G) → G,
    ∀ s, IsJoinFace s → s.Nonempty → ∀ g, l (shiftSet g s) = g * l s := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ⟨fun _ => 1, fun s _ ⟨v, _⟩ => hU.elim v.1⟩
  have hc : ∀ T : Finset U, ∃ u, T.Nonempty → u ∈ T := fun T => by
    by_cases hT : T.Nonempty
    · exact ⟨hT.choose, fun _ => hT.choose_spec⟩
    · exact ⟨hU.some, fun h => absurd h hT⟩
  choose c hc using hc
  have hl : ∀ s : Finset (U × G), ∃ a, s.Nonempty → (c (s.image Prod.fst), a) ∈ s := fun s => by
    by_cases hs : s.Nonempty
    · obtain ⟨⟨u, a⟩, hv, hu⟩ := mem_image.1 (hc _ (hs.image Prod.fst))
      exact ⟨a, fun _ => by rwa [← hu]⟩
    · exact ⟨1, fun h => absurd h hs⟩
  choose l hl using hl
  refine ⟨l, fun s hs hne g => ?_⟩
  have h1 : (shiftSet g s).image Prod.fst = s.image Prod.fst := by
    rw [shiftSet, image_image]
    rfl
  have h2 := hl (shiftSet g s) (hne.image _)
  rw [h1, mem_shiftSet] at h2
  rw [← hs _ _ _ h2 (hl s hne), mul_inv_cancel_left]

variable [Fintype G] [Fintype U] {x : U × G → ℝ}

theorem supp_shift (g : G) (x : U × G → ℝ) :
    TopComb.supp (shift g x) = shiftSet g (TopComb.supp x) := by
  ext ⟨u, a⟩
  rw [mem_shiftSet, TopComb.mem_supp, TopComb.mem_supp]
  rfl

theorem shift_mem_face (g : G) (hx : x ∈ face (s : Set (U × G))) :
    shift g x ∈ face (shiftSet g s : Set (U × G)) := by
  rw [mem_face_iff_supp] at hx ⊢
  exact ⟨shift_mem_simplex hx.1, supp_shift g x ▸ shiftSet_mono g hx.2⟩

theorem shift_mem_faceBoundary (g : G) (hx : x ∈ faceBoundary s) :
    shift g x ∈ faceBoundary (shiftSet g s) := by
  obtain ⟨hx, ⟨u, a⟩, hv, h0⟩ := hx
  refine ⟨shift_mem_face g hx, (u, g * a), mem_shiftSet.2 (by simpa using hv), ?_⟩
  simpa [shift] using h0

theorem shift_mem_joinSkel {W : Finset U} {k : ℕ} (g : G) (hx : x ∈ joinSkel G W k) :
    shift g x ∈ joinSkel G W k :=
  ⟨shift_mem_joinOver hx.1, by rw [supp_shift, card_shiftSet]; exact hx.2⟩

/-! ### Extension over the faces of one dimension -/

/-- **One step of the equivariant extension.** Let `h` be an equivariant map with values in the
invariant set `Z` on the points of `G^{*W}` with at most `k` nonzero coordinates, and let `F s` be
an extension of `h` over the face `s`, for every face `s` of `G^{*W}` with `k + 1` vertices. Then
`h` extends to an equivariant map `h'` with values in `Z` on the points with at most `k + 1` nonzero
coordinates, and on each face `s` with `k + 1` vertices `h'` is a translate of some `F (g⁻¹ s)`. -/
theorem exists_equivariant_step [TopologicalSpace E] {Z : Set (G → E)}
    (hZG : ∀ (g : G), ∀ y ∈ Z, translate g y ∈ Z) {W : Finset U} {k : ℕ}
    {h : (U × G → ℝ) → G → E} (hc : ContinuousOn h (joinSkel G W k))
    (hZ : Set.MapsTo h (joinSkel G W k) Z)
    (hG : ∀ g, ∀ x ∈ joinSkel G W k, h (shift g x) = translate g (h x))
    {F : Finset (U × G) → (U × G → ℝ) → G → E}
    (hF : ∀ s, IsJoinFace s → (∀ v ∈ s, v.1 ∈ W) → #s = k + 1 →
      ContinuousOn (F s) (face (s : Set (U × G))) ∧ Set.MapsTo (F s) (face (s : Set (U × G))) Z ∧
        Set.EqOn (F s) h (faceBoundary s)) :
    ∃ h' : (U × G → ℝ) → G → E, ContinuousOn h' (joinSkel G W (k + 1)) ∧
      Set.MapsTo h' (joinSkel G W (k + 1)) Z ∧
      (∀ g, ∀ x ∈ joinSkel G W (k + 1), h' (shift g x) = translate g (h' x)) ∧
      Set.EqOn h' h (joinSkel G W k) ∧
      ∀ s, IsJoinFace s → (∀ v ∈ s, v.1 ∈ W) → #s = k + 1 → ∃ g : G,
        ∀ x ∈ face (s : Set (U × G)), h' x = translate g (F (shiftSet g⁻¹ s) (shift g⁻¹ x)) := by
  classical
  obtain ⟨l, hl⟩ := exists_faceLabel G U
  let F' : Finset (U × G) → (U × G → ℝ) → G → E := fun s x =>
    translate (l s) (F (shiftSet (l s)⁻¹ s) (shift (l s)⁻¹ x))
  have hF' : ∀ s, IsJoinFace s → (∀ v ∈ s, v.1 ∈ W) → #s = k + 1 →
      ContinuousOn (F' s) (face (s : Set (U × G))) ∧
        Set.MapsTo (F' s) (face (s : Set (U × G))) Z ∧ Set.EqOn (F' s) h (faceBoundary s) := by
    intro s hs hsW hk
    obtain ⟨h1, h2, h3⟩ := hF (shiftSet (l s)⁻¹ s) (hs.shiftSet _)
      (fst_mem_of_mem_shiftSet hsW _) (by rw [card_shiftSet, hk])
    refine ⟨(continuous_translate _).comp_continuousOn (h1.comp (continuous_shift _).continuousOn
      fun x hx => shift_mem_face _ hx), fun x hx => hZG _ _ (h2 (shift_mem_face _ hx)),
      fun x hx => ?_⟩
    have hx' := faceBoundary_subset_joinSkel hs hsW hk.le hx
    change translate _ (F _ _) = _
    rw [h3 (shift_mem_faceBoundary _ hx), hG _ x hx', translate_translate, mul_inv_cancel,
      translate_one]
  let h' : (U × G → ℝ) → G → E := fun x =>
    if #(TopComb.supp x) = k + 1 then F' (TopComb.supp x) x else h x
  have hlow : Set.EqOn h' h (joinSkel G W k) := fun x hx => by
    have := hx.2
    exact ite_eq_right (by omega)
  have htop : ∀ s, IsJoinFace s → (∀ v ∈ s, v.1 ∈ W) → #s = k + 1 →
      Set.EqOn h' (F' s) (face (s : Set (U × G))) := by
    intro s hs hsW hk x hx
    by_cases hxs : TopComb.supp x = s
    · change ite _ _ _ = _
      rw [hxs, ite_eq_left hk]
    · have hx' : x ∈ faceBoundary s := mem_faceBoundary_iff_supp.2 ⟨hx.1,
        (mem_face_iff_supp.1 hx).2.ssubset_of_ne hxs⟩
      rw [hlow (faceBoundary_subset_joinSkel hs hsW hk.le hx'), (hF' s hs hsW hk).2.2 hx']
  have hcase : ∀ x ∈ joinSkel G W (k + 1), x ∈ joinSkel G W k ∨
      (IsJoinFace (TopComb.supp x) ∧ (∀ v ∈ TopComb.supp x, v.1 ∈ W) ∧
        #(TopComb.supp x) = k + 1) := by
    intro x hx
    rcases Nat.lt_or_ge #(TopComb.supp x) (k + 1) with hk | hk
    · exact Or.inl ⟨hx.1, Nat.lt_succ_iff.1 hk⟩
    · exact Or.inr ⟨isJoinFace_supp hx.1.1, fun v hv => hx.1.2 v.1 v.2 (TopComb.mem_supp.1 hv),
        le_antisymm hx.2 hk⟩
  refine ⟨h', continuousOn_joinSkel fun s hs hsW hk => ?_, fun x hx => ?_, fun g x hx => ?_, hlow,
    fun s hs hsW hk => ⟨l s, htop s hs hsW hk⟩⟩
  · rcases Nat.lt_or_ge #s (k + 1) with hk' | hk'
    · have hsub := face_subset_joinSkel hs hsW (Nat.lt_succ_iff.1 hk')
      exact (hc.mono hsub).congr fun x hx => hlow (hsub hx)
    · have hk'' := le_antisymm hk hk'
      exact (hF' s hs hsW hk'').1.congr (htop s hs hsW hk'')
  · rcases hcase x hx with hk | ⟨hs, hsW, hk⟩
    · rw [hlow hk]
      exact hZ hk
    · have hx' := mem_face_supp hx.1.1.1
      rw [htop _ hs hsW hk hx']
      exact (hF' _ hs hsW hk).2.1 hx'
  · rcases hcase x hx with hk | ⟨hs, hsW, hk⟩
    · rw [hlow hk, hlow (shift_mem_joinSkel g hk), hG g x hk]
    · have hx' := mem_face_supp hx.1.1.1
      have hgs := shift_mem_face g hx'
      rw [htop _ hs hsW hk hx', htop _ (hs.shiftSet g) (fst_mem_of_mem_shiftSet hsW g)
        (by rw [card_shiftSet, hk]) hgs]
      change translate _ (F _ _) = translate g (translate _ (F _ _))
      rw [hl _ hs (supp_nonempty hx.1.1.1), shiftSet_shiftSet, shift_shift, translate_translate,
        mul_inv_rev, inv_mul_cancel_right]

end Action

end TopComb.TolerantTverberg
