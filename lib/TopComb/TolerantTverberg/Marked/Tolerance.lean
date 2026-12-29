module

public import TopComb.TolerantTverberg.Marked.Facets
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# The equivariant gluing lemma (Lemma 2.1)

* `exists_tolerant_labeling`: the combinatorial part, an induction on `t`. Let the marked faces with
  `m + 1` vertices of the join `G^{*U}` have the properties (P1) and (P2), and call a face good if
  its image meets `L`. If `|G| t ≤ m`, then every `W ⊆ U` with `(t + 1) m + 1` elements has a
  labeling `h : U → G` such that for every set `Y` of at most `t` elements the face with the
  vertices `(u, h u)`, `u ∈ W \ Y`, is good.
* `exists_facet_meets_diagonal` (**Lemma 2.1**): for an equivariant map `φ : G^{*U} → (ℝ^b)^G` with
  `|U| = (t + 1) (|G| - 1) b + 1` and `|G| t ≤ (|G| - 1) b` there is a facet `σ` of `G^{*U}` such
  that `φ (σ \ Y)` meets `L` for every set `Y` of at most `t` vertices.

The numbering is that of arXiv:2612.30206.
-/

noncomputable section

open Finset

namespace TopComb.TolerantTverberg

variable {G U : Type*}

/-! ### Labelings and faces of the join -/

open Classical in
/-- The face of the join with the vertices `(u, h u)`, `u ∈ W`. -/
def labelFace (W : Finset U) (h : U → G) : Finset (U × G) := W.image fun u => (u, h u)

theorem mem_labelFace {W : Finset U} {h : U → G} {v : U × G} :
    v ∈ labelFace W h ↔ v.1 ∈ W ∧ v.2 = h v.1 := by
  classical
  obtain ⟨u, a⟩ := v
  simp only [labelFace, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, rfl, rfl⟩
    exact ⟨hu, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl, rfl⟩

theorem isJoinFace_labelFace (W : Finset U) (h : U → G) : IsJoinFace (labelFace W h) :=
  fun _ _ _ h1 h2 => (mem_labelFace.1 h1).2.trans (mem_labelFace.1 h2).2.symm

/-- A face of `G^{*W}` with `|W|` vertices is given by a labeling. -/
theorem IsJoinFace.exists_labelFace [Nonempty G] {s : Finset (U × G)} (hs : IsJoinFace s)
    {W : Finset U} (hsW : ∀ v ∈ s, v.1 ∈ W) (hc : #W ≤ #s) : ∃ h, s = labelFace W h := by
  classical
  have hinj : Set.InjOn Prod.fst (s : Set (U × G)) := by
    rintro ⟨u, a⟩ h1 ⟨u', a'⟩ h2 (rfl : u = u')
    rw [hs u a a' h1 h2]
  have himg : s.image Prod.fst = W :=
    eq_of_subset_of_card_le (image_subset_iff.2 hsW) (by rwa [card_image_of_injOn hinj])
  have : ∀ u, ∃ a, u ∈ W → (u, a) ∈ s := fun u => by
    by_cases hu : u ∈ W
    · rw [← himg] at hu
      obtain ⟨⟨u', a⟩, hv, rfl⟩ := mem_image.1 hu
      exact ⟨a, fun _ => hv⟩
    · exact ⟨Classical.arbitrary G, fun h => absurd h hu⟩
  choose h hh using this
  refine ⟨h, ?_⟩
  ext ⟨u, a⟩
  rw [mem_labelFace]
  exact ⟨fun hv => ⟨hsW _ hv, hs u _ _ hv (hh u (hsW _ hv))⟩,
    by rintro ⟨hu, ha⟩; exact (show a = h u from ha) ▸ hh u hu⟩

/-! ### The induction on the tolerance -/

/-- **The combinatorial part of the proof of Lemma 2.1.** Let `Marked` be a property of the faces
with `m + 1` vertices that satisfies (P1) and (P2), and let `Good` be a property of faces that is
inherited by larger faces, invariant under `G`, and satisfied by marked faces. If `|G| t ≤ m` and
`W` has `(t + 1) m + 1` elements, then some labeling of `W` stays good after the deletion of any `t`
elements. -/
theorem exists_tolerant_labeling [Group G] [Fintype G] {m : ℕ}
    {Good Marked : Finset (U × G) → Prop}
    (hmono : ∀ s s', Good s → s ⊆ s' → IsJoinFace s' → Good s')
    (hshift : ∀ s, Good s → IsJoinFace s → ∀ g, Good (shiftSet g s))
    (hgood : ∀ s, IsJoinFace s → #s = m + 1 → Marked s → Good s)
    (hP1 : ∀ W : Finset U, #W = m + 1 →
      ∃ s, IsJoinFace s ∧ (∀ v ∈ s, v.1 ∈ W) ∧ #s = m + 1 ∧ Marked s)
    (hP2 : ∀ s s', IsJoinFace s → #s = m + 2 → s' ⊆ s → #s' = m + 1 → Marked s' →
      ∃ s'' ⊆ s, #s'' = m + 1 ∧ s'' ≠ s' ∧ Marked s'')
    {t : ℕ} (ht : Fintype.card G * t ≤ m) {W : Finset U} (hW : #W = (t + 1) * m + 1) :
    ∃ h : U → G, ∀ Y : Finset U, #Y ≤ t → ∀ s, IsJoinFace s →
      (∀ u ∈ W, u ∉ Y → (u, h u) ∈ s) → Good s := by
  classical
  induction t generalizing W with
  | zero =>
    have hW' : #W = m + 1 := by simpa using hW
    obtain ⟨s, hs, hsW, hsk, hM⟩ := hP1 W hW'
    obtain ⟨h, rfl⟩ := hs.exists_labelFace hsW (by omega)
    refine ⟨h, fun Y hY s' hs' hsub => hmono _ _ (hgood _ hs hsk hM) (fun v hv => ?_) hs'⟩
    obtain rfl : Y = ∅ := by simpa using hY
    obtain ⟨h1, h2⟩ := mem_labelFace.1 hv
    have := hsub v.1 h1 (by simp)
    rwa [← h2] at this
  | succ t ih =>
    set r := Fintype.card G with hr
    have hr0 : 0 < r := Fintype.card_pos
    have hWc : #W = (t + 1) * m + m + 1 := by rw [hW]; ring
    -- a marked face over a subset of `W`
    obtain ⟨W₀, hW₀, hW₀c⟩ := exists_subset_card_eq (s := W) (n := m + 1) (by omega)
    obtain ⟨τ, hτ, hτW, hτc, hτM⟩ := hP1 W₀ hW₀c
    obtain ⟨h₀, rfl⟩ := hτ.exists_labelFace hτW (by omega)
    set τ := labelFace W₀ h₀ with hτdef
    -- the marked face obtained by an exchange with the vertex `v`
    have hex : ∀ v : U × G, ∃ w, v ∈ (W \ W₀) ×ˢ univ →
        w ∈ τ ∧ Marked (insert v (τ.erase w)) := by
      intro v
      by_cases hv : v ∈ (W \ W₀) ×ˢ (univ : Finset G)
      swap
      · exact ⟨v, fun h => absurd h hv⟩
      have hvW : v.1 ∉ W₀ := (mem_sdiff.1 (mem_product.1 hv).1).2
      have hvτ : v ∉ τ := fun h => hvW (hτW v h)
      have hins : IsJoinFace (insert v τ) := by
        intro u a a' h1 h2
        rcases mem_insert.1 h1 with h1 | h1 <;> rcases mem_insert.1 h2 with h2 | h2
        · exact congrArg Prod.snd (h1.trans h2.symm)
        · exact absurd (hτW _ h2) (by rw [← h1] at hvW; exact hvW)
        · exact absurd (hτW _ h1) (by rw [← h2] at hvW; exact hvW)
        · exact hτ u a a' h1 h2
      have hinsc : #(insert v τ) = m + 2 := by rw [card_insert_of_notMem hvτ, hτc]
      obtain ⟨s, hs, hsc, hne, hM⟩ := hP2 _ τ hins hinsc (subset_insert _ _) hτc hτM
      -- the face `s` omits one vertex `w` of `insert v τ`
      obtain ⟨w, hw⟩ : ∃ w, insert v τ \ s = {w} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hs, hinsc, hsc]; omega)
      have hw' : w ∈ insert v τ \ s := by rw [hw]; exact mem_singleton_self w
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw'
      have hse : s = (insert v τ).erase w := by
        rw [erase_eq, ← hw, Finset.sdiff_sdiff_eq_self hs]
      have hwv : w ≠ v := by
        rintro rfl
        exact hne (by rw [hse, erase_insert hvτ])
      refine ⟨w, fun _ => ⟨(mem_insert.1 hw1).resolve_left hwv, ?_⟩⟩
      rwa [← erase_insert_of_ne hwv.symm, ← hse]
    choose c hc using hex
    -- many exchanges remove the same vertex `w`
    have hcard : #((W \ W₀) ×ˢ (univ : Finset G)) = r * (t + 1) * m := by
      rw [card_product, card_sdiff_of_subset hW₀, hWc, hW₀c, card_univ, ← hr,
        show (t + 1) * m + m + 1 - (m + 1) = (t + 1) * m by omega]
      ring
    obtain ⟨w, hwτ, hwc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := (W \ W₀) ×ˢ (univ : Finset G)) (t := τ) (f := c) (n := r * (t + 1) - 1)
      (fun v hv => (hc v hv).1) (by
        have h1 : 0 < r * (t + 1) := Nat.mul_pos hr0 (Nat.succ_pos t)
        obtain ⟨q, hq⟩ : ∃ q, r * (t + 1) = q + 1 := ⟨r * (t + 1) - 1, by omega⟩
        rw [hcard, hτc, hq, Nat.add_sub_cancel]
        rw [hq] at ht
        nlinarith)
    set S := ((W \ W₀) ×ˢ (univ : Finset G)).filter fun v => c v = w with hS
    obtain ⟨hwW₀, hwh⟩ := mem_labelFace.1 hwτ
    have hwS : w ∉ S := fun h =>
      (mem_sdiff.1 (mem_product.1 (mem_filter.1 h).1).1).2 hwW₀
    have hE : ∀ v ∈ insert w S, v.1 ∈ W \ W₀.erase w.1 ∧ Marked (insert v (τ.erase w)) := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact ⟨mem_sdiff.2 ⟨hW₀ hwW₀, by simp⟩, by rwa [insert_erase hwτ]⟩
      · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        have h1 := mem_sdiff.1 (mem_product.1 hv1).1
        exact ⟨mem_sdiff.2 ⟨h1.1, fun h => h1.2 (mem_of_mem_erase h)⟩, hv2 ▸ (hc v hv1).2⟩
    -- the labeling of the remaining elements, from the induction hypothesis
    have hW₁ : #(W \ W₀.erase w.1) = (t + 1) * m + 1 := by
      rw [card_sdiff_of_subset ((erase_subset _ _).trans hW₀), hWc, card_erase_of_mem hwW₀, hW₀c]
      omega
    obtain ⟨h₁, hh₁⟩ := ih ((Nat.mul_le_mul_left _ (Nat.le_succ t)).trans ht) hW₁
    -- a translate of this labeling agrees with `t + 2` exchanges
    obtain ⟨g, -, hg⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := insert w S) (t := (univ : Finset G)) (f := fun v => v.2 * (h₁ v.1)⁻¹) (n := t + 1)
      (fun _ _ => mem_univ _) (by rw [card_univ, ← hr, card_insert_of_notMem hwS]; omega)
    refine ⟨fun u => if u ∈ W₀.erase w.1 then h₀ u else g * h₁ u, fun Y hY s hs hsub => ?_⟩
    by_cases hYW : ∃ y ∈ Y, y ∈ W₀.erase w.1
    · -- a vertex of `W₀ \ {w}` is deleted
      obtain ⟨y, hyY, hyW⟩ := hYW
      have hY1 : #(Y \ W₀.erase w.1) ≤ t := by
        have : #(Y \ W₀.erase w.1) < #Y :=
          card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun h => by
            rw [← h] at hyY
            exact (mem_sdiff.1 hyY).2 hyW⟩)
        omega
      have h1 := hh₁ _ hY1 (shiftSet g⁻¹ s) (hs.shiftSet _) fun u hu huY => by
        obtain ⟨huW, huW₀⟩ := mem_sdiff.1 hu
        rw [mem_shiftSet, inv_inv]
        have := hsub u huW fun h => huY (mem_sdiff.2 ⟨h, huW₀⟩)
        beta_reduce at this
        rwa [ite_eq_right huW₀] at this
      simpa [shiftSet_shiftSet] using hshift _ h1 (hs.shiftSet _) g
    · -- one of the exchanges survives
      push Not at hYW
      obtain ⟨v, hv, hvY⟩ : ∃ v ∈ (insert w S).filter fun v => v.2 * (h₁ v.1)⁻¹ = g,
          v.1 ∉ Y := by
        by_contra hcon
        push Not at hcon
        have := card_le_card_of_injOn Prod.fst hcon (by
          rintro ⟨u, a⟩ h1 ⟨u', a'⟩ h2 (rfl : u = u')
          have h1' := (mem_filter.1 h1).2
          have h2' := (mem_filter.1 h2).2
          exact Prod.ext rfl (mul_right_cancel (h1'.trans h2'.symm)))
        omega
      obtain ⟨hvE, hvg⟩ := mem_filter.1 hv
      obtain ⟨hvW, hvM⟩ := hE v hvE
      obtain ⟨hvW1, hvW2⟩ := mem_sdiff.1 hvW
      have hvs : v ∈ s := by
        have := hsub v.1 hvW1 hvY
        beta_reduce at this
        rwa [ite_eq_right hvW2, ← hvg, inv_mul_cancel_right] at this
      have hsub' : insert v (τ.erase w) ⊆ s := by
        refine insert_subset hvs fun x hx => ?_
        obtain ⟨hxw, hxτ⟩ := mem_erase.1 hx
        obtain ⟨hx1, hx2⟩ := mem_labelFace.1 hxτ
        have hx3 : x.1 ∈ W₀.erase w.1 := mem_erase.2 ⟨fun h => hxw (Prod.ext h (by
          rw [hx2, hwh, h])), hx1⟩
        have := hsub x.1 (hW₀ hx1) fun h => hYW _ h hx3
        beta_reduce at this
        rwa [ite_eq_left hx3, ← hx2] at this
      have hvn : v ∉ τ.erase w := by
        intro h
        obtain ⟨hxw, hxτ⟩ := mem_erase.1 h
        obtain ⟨hx1, hx2⟩ := mem_labelFace.1 hxτ
        exact hvW2 (mem_erase.2 ⟨fun h => hxw (Prod.ext h (by rw [hx2, hwh, h])), hx1⟩)
      refine hmono _ _ (hgood _ (hs.mono hsub') ?_ hvM) hsub' hs
      rw [card_insert_of_notMem hvn, card_erase_of_mem hwτ, hτc]
      omega

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1 of arXiv:2612.30206** (the equivariant gluing lemma), for a finite commutative group
`G ≠ 1` with `g ^ p = 1` for all `g`, where `p` is a prime. Let `|G| t ≤ (|G| - 1) b` and
`|U| = (t + 1) (|G| - 1) b + 1`, and let `φ : G^{*U} → (ℝ^b)^G` be continuous and equivariant. There
is a labeling `s : U → G`, that is, a facet `{(u, s u) | u ∈ U}` of `G^{*U}`, such that for every
set `Y` of at most `t` elements of `U` some point `x` of the face `{(u, s u) | u ∉ Y}` has
`φ x ∈ L`. -/
theorem exists_facet_meets_diagonal {p : ℕ} (hp : p.Prime) {G U : Type*} [CommGroup G] [Fintype G]
    [Nontrivial G]
    (hG : ∀ g : G, g ^ p = 1) [Fintype U] {b t : ℕ}
    (h : Fintype.card G * t ≤ (Fintype.card G - 1) * b)
    (hU : Fintype.card U = (t + 1) * (Fintype.card G - 1) * b + 1)
    (φ : (U × G → ℝ) → G → Fin b → ℝ) (hφ : ContinuousOn φ (joinSpace G U))
    (hφG : ∀ g, ∀ x ∈ joinSpace G U, ∀ a, φ (fun y => x (y.1, g⁻¹ * y.2)) a = φ x (g⁻¹ * a)) :
    ∃ s : U → G, ∀ Y : Finset U, #Y ≤ t → ∃ x ∈ joinSpace G U,
      (∀ u a, x (u, a) ≠ 0 → u ∉ Y ∧ a = s u) ∧ ∀ a a', φ x a = φ x a' := by
  classical
  have hφG' : ∀ g, ∀ x ∈ joinSpace G U, φ (shift g x) = translate g (φ x) :=
    fun g x hx => funext fun a => hφG g x hx a
  have hr : 1 < Fintype.card G := Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- all values of `φ` lie in `L`
    have ht : t = 0 := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · exact ht
      · have := Nat.mul_pos (by omega : 0 < Fintype.card G) ht
        omega
    subst ht
    obtain ⟨u₀⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
    refine ⟨fun _ => 1, fun Y hY => ?_⟩
    obtain rfl : Y = ∅ := by simpa using hY
    have h1 := single_mem_face (A := (({(u₀, 1)} : Finset (U × G)) : Set (U × G)))
      (v := (u₀, (1 : G))) (by simp)
    have h2 : ∀ u a, (Pi.single (u₀, (1 : G)) (1 : ℝ) : U × G → ℝ) (u, a) ≠ 0 →
        a = 1 := fun u a hne => by
      by_contra ha
      exact hne (Pi.single_eq_of_ne (fun h => ha (congrArg Prod.snd h)) _)
    exact ⟨_, ⟨h1.1, fun u a a' ha ha' => (h2 u a ha).trans (h2 u a' ha').symm⟩,
      fun u a hne => ⟨by simp, h2 u a hne⟩, fun _ _ => Subsingleton.elim _ _⟩
  set m := (Fintype.card G - 1) * b with hm
  have hm0 : 0 < m := Nat.mul_pos (by omega) hb
  obtain ⟨ψ, hψ, hψZ, hψG, hψφ⟩ := exists_equivariant_avoiding hφ hφG' hm.le
  obtain ⟨l, hl⟩ := exists_tolerant_labeling (U := U) (m := m)
    (Good := fun s => ∃ x ∈ face (s : Set (U × G)), φ x ∈ diagonal G (Fin b → ℝ))
    (Marked := IsMarked ψ (diagonal G (Fin b → ℝ))ᶜ)
    (fun s s' ⟨x, hx, hxL⟩ hss _ => ⟨x, face_mono (by exact_mod_cast hss) hx, hxL⟩)
    (fun s ⟨x, hx, hxL⟩ hs g => ⟨shift g x, shift_mem_face g hx, by
      rw [hφG' g x (mem_joinOver_of_face (W := univ) hs (fun _ _ => mem_univ _) hx).1]
      exact translate_mem_diagonal.2 hxL⟩)
    (fun s hs hsk hM => hM.exists_mem_diagonal hφ hψφ hs hsk)
    (fun W hW => exists_isMarked hp hG hm0 hψ hψZ hψG hW)
    (fun s s' _ hsk hss hsk' hM => by
      obtain ⟨w, hw⟩ : ∃ w, s \ s' = {w} := card_eq_one.1 (by
        rw [card_sdiff_of_subset hss, hsk, hsk']; omega)
      have hws : w ∈ s \ s' := by rw [hw]; exact mem_singleton_self w
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hws
      have hse : s' = s.erase w := by rw [erase_eq, ← hw, Finset.sdiff_sdiff_eq_self hss]
      rw [hse] at hM ⊢
      obtain ⟨v, hv, hvw, hvM⟩ := hM.exists_erase hw1 (by omega)
      refine ⟨s.erase v, erase_subset _ _, by rw [card_erase_of_mem hv]; omega, fun he => ?_, hvM⟩
      have : w ∈ s.erase w := he ▸ mem_erase.2 ⟨hvw.symm, hw1⟩
      simp at this)
    h (W := univ) (by rw [card_univ, hU, hm, mul_assoc])
  refine ⟨l, fun Y hY => ?_⟩
  obtain ⟨x, hx, hxL⟩ := hl Y hY (labelFace (univ \ Y) l) (isJoinFace_labelFace _ _)
    fun u _ hu => mem_labelFace.2 ⟨by simpa using hu, rfl⟩
  have hx' := (mem_face_iff_supp.1 hx).2
  refine ⟨x, (mem_joinOver_of_face (W := univ) (isJoinFace_labelFace _ _)
    (fun _ _ => mem_univ _) hx).1, fun u a hne => ?_, hxL⟩
  have := mem_labelFace.1 (hx' (TopComb.mem_supp.2 hne))
  exact ⟨by simpa using this.1, this.2⟩

end TopComb.TolerantTverberg
