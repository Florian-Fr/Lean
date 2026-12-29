module

public import TopComb.TolerantTverberg.Marked.Extension

@[expose] public section

/-!
# Marked simplices: the properties (P1) and (P2)

Let `m = (|G| - 1) b`, let `φ : G^{*U} → (ℝ^b)^G` be equivariant, and let `ψ` be an equivariant map
from the points of `G^{*U}` with at most `m` nonzero coordinates to the complement of `L` that
agrees with `φ` on every face `F` with `φ(F) ∩ L = ∅` (`exists_equivariant_avoiding`). A face with
`m + 1` vertices is marked if `ψ` on its boundary does not extend over the face with values in the
complement of `L` (`IsMarked`).

* `IsMarked.exists_mem_diagonal`: `φ(C)` meets `L` for a marked face `C`;
* `exists_isMarked` (**(P1)**): every `G^{*W}` with `|W| = m + 1` has a marked face;
* `IsMarked.exists_erase` (**(P2)**): a face with `m + 2` vertices that has a marked facet has a
  second one.
-/

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

/-! ### Marked faces -/

section Marked

variable {V Y : Type*} [Fintype V] [TopologicalSpace Y]

/-- The face spanned by `s` is **marked** for the map `ψ` on its boundary and the set `Z` of values:
no continuous map from the face to `Z` agrees with `ψ` on the boundary. -/
def IsMarked (ψ : (V → ℝ) → Y) (Z : Set Y) (s : Finset V) : Prop :=
  ¬ ∃ F : (V → ℝ) → Y, ContinuousOn F (face (s : Set V)) ∧ Set.MapsTo F (face (s : Set V)) Z ∧
    Set.EqOn F ψ (faceBoundary s)

/-- The retraction of the face spanned by `s` onto the union of its facets that contain `w ∈ s`,
restricted to the facet opposite to `w`: with the smallest coordinate `μ` of `x` on `s \ {w}` it
is `x - μ ∑ e_v + |s \ {w}| μ e_w`, where the sum is over `v ∈ s \ {w}`. -/
def facetPush [DecidableEq V] (s : Finset V) (w : V) (hs : (s.erase w).Nonempty) (x : V → ℝ) :
    V → ℝ := fun v =>
  if v = w then #(s.erase w) * (s.erase w).inf' hs x
  else if v ∈ s then x v - (s.erase w).inf' hs x else x v

variable [DecidableEq V] {s : Finset V} {w : V}

omit [Fintype V] in
theorem continuous_facetPush (hs : (s.erase w).Nonempty) : Continuous (facetPush s w hs) := by
  have hμ : Continuous fun x : V → ℝ => (s.erase w).inf' hs x :=
    Continuous.finset_inf'_apply hs fun v _ => continuous_apply v
  refine continuous_pi fun v => ?_
  unfold facetPush
  split_ifs
  · exact continuous_const.mul hμ
  · exact (continuous_apply v).sub hμ
  · exact continuous_apply v

/-- The image of the facet opposite to `w` lies in the union of the other facets. -/
theorem facetPush_mem (hw : w ∈ s) (hs : (s.erase w).Nonempty) {x : V → ℝ}
    (hx : x ∈ face (s.erase w : Set V)) :
    ∃ v ∈ s, v ≠ w ∧ facetPush s w hs x ∈ face (s.erase v : Set V) := by
  obtain ⟨v, hv, hμ⟩ := exists_mem_eq_inf' hs x
  obtain ⟨hvw, hvs⟩ := mem_erase.1 hv
  have hle : ∀ u ∈ s.erase w, (s.erase w).inf' hs x ≤ x u := fun u hu => inf'_le _ hu
  have h0 : 0 ≤ (s.erase w).inf' hs x := hμ ▸ hx.1.1 v
  have hxw : x w = 0 := hx.2 w (by simp)
  have hout : ∀ u ∉ s, x u = 0 := fun u hu => hx.2 u fun h => hu (mem_of_mem_erase h)
  refine ⟨v, hvs, hvw, ⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
  · unfold facetPush
    split_ifs with h1 h2
    · positivity
    · exact sub_nonneg.2 (hle u (mem_erase.2 ⟨h1, h2⟩))
    · exact hx.1.1 u
  · have h1 : ∑ u, facetPush s w hs x u = ∑ u ∈ s, facetPush s w hs x u :=
      (sum_subset (subset_univ s) fun u _ hu => by
        rw [facetPush, ite_eq_right (ne_of_mem_of_not_mem hw hu).symm, ite_eq_right hu,
          hout u hu]).symm
    have h2 : ∑ u ∈ s.erase w, facetPush s w hs x u =
        ∑ u ∈ s.erase w, (x u - (s.erase w).inf' hs x) :=
      sum_congr rfl fun u hu => by
        rw [facetPush, ite_eq_right (ne_of_mem_erase hu), ite_eq_left (mem_of_mem_erase hu)]
    have h3 : ∑ u ∈ s.erase w, x u = 1 := by
      rw [← hx.1.2]
      exact sum_subset (subset_univ _) fun u _ hu => hx.2 u hu
    rw [h1, ← add_sum_erase _ _ hw, h2, sum_sub_distrib, h3, facetPush, ite_eq_left rfl, sum_const,
      nsmul_eq_mul]
    ring
  · by_cases huv : u = v
    · subst huv
      rw [facetPush, ite_eq_right hvw, ite_eq_left hvs, hμ, sub_self]
    · have hus : u ∉ s := fun h => hu (mem_erase.2 ⟨huv, h⟩)
      rw [facetPush, ite_eq_right (ne_of_mem_of_not_mem hw hus).symm, ite_eq_right hus, hout u hus]

/-- The map `facetPush` is the identity on the boundary of the facet. -/
theorem facetPush_eq_self (hs : (s.erase w).Nonempty) {x : V → ℝ}
    (hx : x ∈ faceBoundary (s.erase w)) : facetPush s w hs x = x := by
  obtain ⟨hx, v, hv, h0⟩ := hx
  have hμ : (s.erase w).inf' hs x = 0 :=
    le_antisymm ((inf'_le _ hv).trans_eq h0) (le_inf' _ _ fun u _ => hx.1.1 u)
  funext u
  unfold facetPush
  split_ifs with h1 h2
  · rw [hμ, mul_zero, h1, hx.2 w (by simp)]
  · rw [hμ, sub_zero]
  · rfl

/-- **(P2)** A face that has a marked facet has a second marked facet: if the facet of `s` opposite
to `w` is marked, there is a vertex `v ≠ w` of `s` such that the facet opposite to `v` is marked. -/
theorem IsMarked.exists_erase {ψ : (V → ℝ) → Y} {Z : Set Y} (hw : w ∈ s) (hs : 2 ≤ #s)
    (h : IsMarked ψ Z (s.erase w)) : ∃ v ∈ s, v ≠ w ∧ IsMarked ψ Z (s.erase v) := by
  classical
  by_contra hcon
  push Not at hcon
  have hF : ∀ v, ∃ F : (V → ℝ) → Y, v ∈ s → v ≠ w →
      ContinuousOn F (face (s.erase v : Set V)) ∧ Set.MapsTo F (face (s.erase v : Set V)) Z ∧
        Set.EqOn F ψ (faceBoundary (s.erase v)) := by
    intro v
    by_cases hv : v ∈ s ∧ v ≠ w
    · obtain ⟨F, hF⟩ := not_not.1 (hcon v hv.1 hv.2)
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨ψ, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose F hF using hF
  have hne : (s.erase w).Nonempty := card_pos.1 (by rw [card_erase_of_mem hw]; omega)
  have hchoice : ∀ x : V → ℝ, ∃ v, (∃ u ∈ s, u ≠ w ∧ x ∈ face (s.erase u : Set V)) →
      v ∈ s ∧ v ≠ w ∧ x ∈ face (s.erase v : Set V) := fun x => by
    by_cases hx : ∃ u ∈ s, u ≠ w ∧ x ∈ face (s.erase u : Set V)
    · exact ⟨hx.choose, fun _ => hx.choose_spec⟩
    · exact ⟨w, fun h => absurd h hx⟩
  choose c hc using hchoice
  -- the glued map
  let f : (V → ℝ) → Y := fun x => F (c x) x
  have hf : ∀ v ∈ s, v ≠ w → Set.EqOn f (F v) (face (s.erase v : Set V)) := by
    intro v hv hvw x hx
    obtain ⟨h1, h2, h3⟩ := hc x ⟨v, hv, hvw, hx⟩
    by_cases hcv : c x = v
    · change F (c x) x = _
      rw [hcv]
    · have hb1 : x ∈ faceBoundary (s.erase v) :=
        ⟨hx, c x, mem_erase.2 ⟨hcv, h1⟩, h3.2 _ (by simp)⟩
      have hb2 : x ∈ faceBoundary (s.erase (c x)) :=
        ⟨h3, v, mem_erase.2 ⟨fun h => hcv h.symm, hv⟩, hx.2 _ (by simp)⟩
      exact ((hF _ h1 h2).2.2 hb2).trans ((hF v hv hvw).2.2 hb1).symm
  let D : Set (V → ℝ) := ⋃ v : {v // v ∈ s ∧ v ≠ w}, face (s.erase v.1 : Set V)
  have hfD : ContinuousOn f D :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_face _) fun v =>
      (hF v.1 v.2.1 v.2.2).1.congr (hf v.1 v.2.1 v.2.2)
  refine h ⟨f ∘ facetPush s w hne, hfD.comp (continuous_facetPush hne).continuousOn fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨v, hv, hvw, hx'⟩ := facetPush_mem hw hne hx
    exact Set.mem_iUnion.2 ⟨⟨v, hv, hvw⟩, hx'⟩
  · obtain ⟨v, hv, hvw, hx'⟩ := facetPush_mem hw hne hx
    change f _ ∈ Z
    rw [hf v hv hvw hx']
    exact (hF v hv hvw).2.1 hx'
  · have hx' := facetPush_eq_self hne hx
    obtain ⟨v, hv, h0⟩ := hx.2
    obtain ⟨hvw, hvs⟩ := mem_erase.1 hv
    have hxw : x w = 0 := hx.1.2 w (by simp)
    have hxv : x ∈ face (s.erase v : Set V) := by
      refine ⟨hx.1.1, fun u hu => ?_⟩
      by_cases huv : u = v
      · rwa [huv]
      · exact hx.1.2 u fun h => hu (mem_erase.2 ⟨huv, mem_of_mem_erase h⟩)
    change f _ = _
    rw [hx', hf v hvs hvw hxv]
    exact (hF v hvs hvw).2.2 ⟨hxv, w, mem_erase.2 ⟨hvw.symm, hw⟩, hxw⟩

end Marked

/-! ### The equivariant map on the lower skeleton -/

variable {G U : Type*} [Fintype G] [Fintype U]

/-- Let `φ` be an equivariant map from `G^{*U}` to `(ℝ^b)^G` and `k ≤ (|G| - 1) b`. There is an
equivariant map `ψ` from the points with at most `k` nonzero coordinates to the complement of `L`
that agrees with `φ` on every face `F` with at most `k` vertices and `φ(F) ∩ L = ∅`. -/
theorem exists_equivariant_avoiding [Group G] {b : ℕ} {φ : (U × G → ℝ) → G → Fin b → ℝ}
    (hφ : ContinuousOn φ (joinSpace G U))
    (hφG : ∀ g, ∀ x ∈ joinSpace G U, φ (shift g x) = translate g (φ x)) {k : ℕ}
    (hk : k ≤ (Fintype.card G - 1) * b) :
    ∃ ψ : (U × G → ℝ) → G → Fin b → ℝ, ContinuousOn ψ (joinSkel G univ k) ∧
      Set.MapsTo ψ (joinSkel G univ k) (diagonal G (Fin b → ℝ))ᶜ ∧
      (∀ g, ∀ x ∈ joinSkel G univ k, ψ (shift g x) = translate g (ψ x)) ∧
      ∀ s : Finset (U × G), IsJoinFace s → #s ≤ k →
        Set.MapsTo φ (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ →
        Set.EqOn ψ φ (face (s : Set (U × G))) := by
  classical
  induction k with
  | zero =>
    rw [joinSkel_zero]
    exact ⟨φ, continuousOn_empty _, Set.mapsTo_empty _ _, fun _ _ h => h.elim,
      fun _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
  obtain ⟨ψ, hc, hZ, hG, hgood⟩ := ih (by omega)
  have hsub : ∀ {s : Finset (U × G)}, IsJoinFace s → face (s : Set (U × G)) ⊆ joinSpace G U :=
    fun hs _ hx => (mem_joinOver_of_face (W := univ) hs (fun _ _ => mem_univ _) hx).1
  -- the extension over one face
  have hF : ∀ s : Finset (U × G), ∃ F : (U × G → ℝ) → G → Fin b → ℝ, IsJoinFace s → #s = k + 1 →
      (ContinuousOn F (face (s : Set (U × G))) ∧
        Set.MapsTo F (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ ∧
        Set.EqOn F ψ (faceBoundary s)) ∧
      (Set.MapsTo φ (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ → F = φ) := by
    intro s
    by_cases hs : IsJoinFace s ∧ #s = k + 1
    swap
    · exact ⟨φ, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    obtain ⟨hs, hsk⟩ := hs
    have hb := faceBoundary_subset_joinSkel (W := univ) hs (fun _ _ => mem_univ _) hsk.le
    by_cases hφs : Set.MapsTo φ (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ
    · refine ⟨φ, fun _ _ => ⟨⟨hφ.mono (hsub hs), hφs, fun x hx => ?_⟩, fun _ => rfl⟩⟩
      have hx' := (mem_faceBoundary_iff_supp.1 hx).2
      exact (hgood (TopComb.supp x) (hs.mono hx'.1) (hb hx).2
        (hφs.mono_left (face_mono (by exact_mod_cast hx'.1))) (mem_face_supp hx.1.1)).symm
    · rcases k with _ | n
      · obtain ⟨y, hy⟩ : ((diagonal G (Fin b → ℝ))ᶜ).Nonempty := by
          have h1 : 1 < Fintype.card G := by
            by_contra h
            have : Fintype.card G - 1 = 0 := by omega
            simp [this] at hk
          have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
          obtain ⟨a, a', ha⟩ := Fintype.one_lt_card_iff.1 h1
          refine ⟨fun c _ => if c = a then 1 else 0, fun h => ?_⟩
          simpa [ha.symm] using congrFun (h a a') ⟨0, hb⟩
        refine ⟨fun _ => y, fun _ _ => ⟨⟨continuousOn_const, fun _ _ => hy, fun x hx => ?_⟩,
          fun h => absurd h hφs⟩⟩
        have := hb hx
        rw [joinSkel_zero] at this
        exact this.elim
      · obtain ⟨F, hF⟩ := exists_extension_face hsk (nullhomotopic_compl_diagonal hk)
          (hc.mono hb) (hZ.mono_left hb)
        exact ⟨F, fun _ _ => ⟨hF, fun h => absurd h hφs⟩⟩
  choose F hF using hF
  obtain ⟨ψ', hc', hZ', hG', hψ', hface⟩ := exists_equivariant_step (W := univ)
    (Z := (diagonal G (Fin b → ℝ))ᶜ) (fun g y hy h => hy (translate_mem_diagonal.1 h)) hc hZ hG
    (F := F) fun s hs _ hsk => (hF s hs hsk).1
  refine ⟨ψ', hc', hZ', hG', fun s hs hsk hφs x hx => ?_⟩
  rcases Nat.lt_or_ge #s (k + 1) with hsk' | hsk'
  · have hsk' := Nat.lt_succ_iff.1 hsk'
    rw [hψ' (face_subset_joinSkel hs (fun _ _ => mem_univ _) hsk' hx), hgood s hs hsk' hφs hx]
  · have hsk' := le_antisymm hsk hsk'
    obtain ⟨g, hg⟩ := hface s hs (fun _ _ => mem_univ _) hsk'
    rw [hg x hx, (hF _ (hs.shiftSet g⁻¹) (by rw [card_shiftSet, hsk'])).2 fun y hy => ?_,
      hφG _ x (hsub hs hx), translate_translate, mul_inv_cancel, translate_one]
    have hy' : shift g y ∈ face (s : Set (U × G)) := by
      simpa [shiftSet_shiftSet] using shift_mem_face g hy
    have h1 := hφs hy'
    rw [hφG g y (hsub (hs.shiftSet _) hy)] at h1
    exact fun h => h1 (translate_mem_diagonal.2 h)

/-- The image of a marked face with `(|G| - 1) b + 1` vertices under `φ` meets `L`. -/
theorem IsMarked.exists_mem_diagonal {b k : ℕ} {φ ψ : (U × G → ℝ) → G → Fin b → ℝ}
    (hφ : ContinuousOn φ (joinSpace G U))
    (hψ : ∀ s : Finset (U × G), IsJoinFace s → #s ≤ k →
      Set.MapsTo φ (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ →
        Set.EqOn ψ φ (face (s : Set (U × G))))
    {s : Finset (U × G)} (hs : IsJoinFace s) (hk : #s = k + 1)
    (h : IsMarked ψ (diagonal G (Fin b → ℝ))ᶜ s) :
    ∃ x ∈ face (s : Set (U × G)), φ x ∈ diagonal G (Fin b → ℝ) := by
  by_contra hcon
  push Not at hcon
  refine h ⟨φ, hφ.mono fun x hx =>
    (mem_joinOver_of_face (W := univ) hs (fun _ _ => mem_univ _) hx).1, hcon, fun x hx => ?_⟩
  have hx' := (mem_faceBoundary_iff_supp.1 hx).2
  refine (hψ (TopComb.supp x) (hs.mono hx'.1) ?_ (fun y hy => hcon y ?_)
    (mem_face_supp hx.1.1)).symm
  · have := card_lt_card hx'
    omega
  · exact face_mono (by exact_mod_cast hx'.1) hy

/-- **(P1)** Let `m = (|G| - 1) b > 0` and let `ψ` be an equivariant map from the points of `G^{*U}`
with at most `m` nonzero coordinates to the complement of `L`. Every subcomplex `G^{*W}` with
`|W| = m + 1` contains a marked face with `m + 1` vertices. -/
theorem exists_isMarked {p : ℕ} (hp : p.Prime) [CommGroup G] (hG : ∀ g : G, g ^ p = 1) {b : ℕ}
    (hb : 0 < (Fintype.card G - 1) * b) {ψ : (U × G → ℝ) → G → Fin b → ℝ}
    (hψ : ContinuousOn ψ (joinSkel G univ ((Fintype.card G - 1) * b)))
    (hψZ : Set.MapsTo ψ (joinSkel G univ ((Fintype.card G - 1) * b)) (diagonal G (Fin b → ℝ))ᶜ)
    (hψG : ∀ g, ∀ x ∈ joinSkel G univ ((Fintype.card G - 1) * b),
      ψ (shift g x) = translate g (ψ x))
    {W : Finset U} (hW : #W = (Fintype.card G - 1) * b + 1) :
    ∃ s : Finset (U × G), IsJoinFace s ∧ (∀ v ∈ s, v.1 ∈ W) ∧
      #s = (Fintype.card G - 1) * b + 1 ∧ IsMarked ψ (diagonal G (Fin b → ℝ))ᶜ s := by
  classical
  by_contra hcon
  push Not at hcon
  have hF : ∀ s : Finset (U × G), ∃ F : (U × G → ℝ) → G → Fin b → ℝ, IsJoinFace s →
      (∀ v ∈ s, v.1 ∈ W) → #s = (Fintype.card G - 1) * b + 1 →
      ContinuousOn F (face (s : Set (U × G))) ∧
        Set.MapsTo F (face (s : Set (U × G))) (diagonal G (Fin b → ℝ))ᶜ ∧
        Set.EqOn F ψ (faceBoundary s) := by
    intro s
    by_cases hs : IsJoinFace s ∧ (∀ v ∈ s, v.1 ∈ W) ∧ #s = (Fintype.card G - 1) * b + 1
    · obtain ⟨F, hF⟩ := not_not.1 (hcon s hs.1 hs.2.1 hs.2.2)
      exact ⟨F, fun _ _ _ => hF⟩
    · exact ⟨ψ, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hs⟩
  choose F hF using hF
  have hsub : joinSkel G W ((Fintype.card G - 1) * b) ⊆
      joinSkel G univ ((Fintype.card G - 1) * b) :=
    fun x hx => ⟨by rw [joinOver_univ]; exact hx.1.1, hx.2⟩
  obtain ⟨ψ', hc', hZ', hG', -⟩ := exists_equivariant_step
    (Z := (diagonal G (Fin b → ℝ))ᶜ) (fun g y hy h => hy (translate_mem_diagonal.1 h))
    (hψ.mono hsub) (hψZ.mono_left hsub) (fun g x hx => hψG g x (hsub hx)) hF
  rw [joinSkel_eq_joinOver hW.le] at hc' hZ' hG'
  obtain ⟨x, hx, hxL⟩ := not_equivariant_join hp hG hb hW hc' hG'
  exact hZ' hx hxL

end TopComb.TolerantTverberg
