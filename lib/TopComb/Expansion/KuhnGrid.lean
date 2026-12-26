module

public import TopComb.Expansion.OverlapChain
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The triangulation of `ℝ^d` with vertex set `ℤ^d`

The Freudenthal–Kuhn triangulation of `ℝ^d` cuts each unit cube of the grid into `d!` simplices, one
for each order of the coordinates. Its simplices are the finite sets of points of `ℤ^d` of the form
`v₀ < v₁ < ⋯ < v_k ≤ v₀ + (1, …, 1)`; equivalently, any two of the points `u`, `v` satisfy
`u ≤ v ≤ u + 1` or `v ≤ u ≤ v + 1`. Here this is the definition of the abstract complex
`kuhnGrid d`, and only three combinatorial properties are used:

* `card_cofaces_kuhnGrid_le`: a nonempty face lies in at most `3^d` faces with one vertex more;
* `exists_cobdTwo_eq_indicator`: the indicator function of a `d`-face is a coboundary on the
  `d`-faces of any finite part of the grid. In a `d`-face the heights `∑ᵢ vᵢ` of the vertices are
  consecutive integers. Removing the lowest vertex `v₀` and adding `v₁ + (1, …, 1)` gives a
  neighbouring `d`-face, the common facet lies in no further `d`-face, and iterating this one leaves
  every finite part;
* `mem_kuhnGrid_of_shift`: the points `⌊x + t⌋`, `0 ≤ t ≤ 1`, are the vertices of a face.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {d : ℕ}

/-- The Freudenthal–Kuhn triangulation of `ℝ^d` with vertex set `ℤ^d`, as an abstract simplicial
complex: any two vertices `u`, `v` of a face satisfy `u ≤ v ≤ u + 1` or `v ≤ u ≤ v + 1`. -/
def kuhnGrid (d : ℕ) : Set (Finset (Fin d → ℤ)) :=
  {t | ∀ u ∈ t, ∀ v ∈ t, (u ≤ v ∧ v ≤ u + 1) ∨ (v ≤ u ∧ u ≤ v + 1)}

theorem kuhnGrid_down : ∀ s ∈ kuhnGrid d, ∀ t ⊆ s, t ∈ kuhnGrid d :=
  fun _ hs _ hts u hu v hv => hs u (hts hu) v (hts hv)

/-- The height `∑ᵢ vᵢ` of a grid point. -/
def height (v : Fin d → ℤ) : ℤ := ∑ i, v i

theorem height_mono {u v : Fin d → ℤ} (h : u ≤ v) : height u ≤ height v :=
  Finset.sum_le_sum fun i _ => h i

theorem eq_of_height_eq {u v : Fin d → ℤ} (h : u ≤ v) (h' : height u = height v) : u = v := by
  funext i
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 h' i (Finset.mem_univ i)

theorem height_add_one (v : Fin d → ℤ) : height (v + 1) = height v + d := by
  simp [height, Finset.sum_add_distrib]

/-- In a face, vertices are ordered by their height. -/
theorem le_of_height_le {t : Finset (Fin d → ℤ)} (ht : t ∈ kuhnGrid d) {u v : Fin d → ℤ}
    (hu : u ∈ t) (hv : v ∈ t) (h : height u ≤ height v) : u ≤ v ∧ v ≤ u + 1 := by
  rcases ht u hu v hv with h1 | ⟨h1, -⟩
  · exact h1
  · obtain rfl := eq_of_height_eq h1 (le_antisymm (height_mono h1) h)
    exact ⟨le_rfl, fun i => by simp⟩

/-- The heights of the vertices of a `d`-face are consecutive. -/
theorem exists_image_height {t : Finset (Fin d → ℤ)} (ht : t ∈ kuhnGrid d) (hc : #t = d + 1) :
    ∃ m : ℤ, t.image height = Finset.Icc m (m + d) := by
  obtain ⟨v, hv, hmin⟩ := t.exists_min_image height (Finset.card_pos.1 (by omega))
  refine ⟨height v, Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    have h := le_of_height_le ht hv hu (hmin u hu)
    exact Finset.mem_Icc.2 ⟨hmin u hu, (height_mono h.2).trans_eq (height_add_one v)⟩
  · rw [Finset.card_image_of_injOn, hc]
    · simp; omega
    · intro a ha b hb hab
      exact eq_of_height_eq (le_of_height_le ht ha hb (le_of_eq hab)).1 hab

/-- **Two `d`-faces share each facet of this type**: for a `d`-face `t` there are a facet `f` of `t`
and a `d`-face `t'`, higher by one than `t`, such that `t` and `t'` are the only `d`-faces
containing `f`. -/
theorem exists_next_face (hd : 0 < d) {t : Finset (Fin d → ℤ)} (ht : t ∈ kuhnGrid d)
    (hc : #t = d + 1) {m : ℤ} (hm : t.image height = Finset.Icc m (m + d)) :
    ∃ f t' : Finset (Fin d → ℤ), t' ∈ kuhnGrid d ∧ #t' = d + 1 ∧ #f = d ∧ t ≠ t' ∧
      t'.image height = Finset.Icc (m + 1) (m + 1 + d) ∧
      ∀ u ∈ kuhnGrid d, #u = d + 1 → (f ⊆ u ↔ u = t ∨ u = t') := by
  have hex : ∀ a ∈ Finset.Icc m (m + d), ∃ v ∈ t, height v = a := fun a ha => by
    rw [← hm] at ha; exact Finset.mem_image.1 ha
  have hrange : ∀ v ∈ t, m ≤ height v ∧ height v ≤ m + d := fun v hv =>
    Finset.mem_Icc.1 (hm ▸ Finset.mem_image_of_mem _ hv)
  obtain ⟨v₀, hv₀, h0⟩ := hex m (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  obtain ⟨v₁, hv₁, h1⟩ := hex (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨w, hw, h2⟩ := hex (m + d) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  have hinj : ∀ a ∈ t, ∀ b ∈ t, height a = height b → a = b := fun a ha b hb hab =>
    eq_of_height_eq (le_of_height_le ht ha hb hab.le).1 hab
  -- the lowest and the highest vertex differ by `(1, …, 1)`
  have hw0 : w = v₀ + 1 := eq_of_height_eq (le_of_height_le ht hv₀ hw (by omega)).2 (by
    rw [height_add_one]; omega)
  have hne : ∀ x ∈ t.erase v₀, x ∈ t ∧ m + 1 ≤ height x := fun x hx => by
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hx
    refine ⟨h4, ?_⟩
    rcases (hrange x h4).1.eq_or_lt with h | h
    · exact absurd (hinj x h4 v₀ hv₀ (by omega)) h3
    · omega
  have hv₁f : v₁ ∈ t.erase v₀ := Finset.mem_erase.2 ⟨fun h => by rw [h] at h1; omega, hv₁⟩
  have hwf : w ∈ t.erase v₀ := Finset.mem_erase.2 ⟨fun h => by rw [h] at h2; omega, hw⟩
  have hnot : v₁ + 1 ∉ t := fun h => by
    have := (hrange _ h).2
    rw [height_add_one] at this
    omega
  have hnotf : v₁ + 1 ∉ t.erase v₀ := fun h => hnot (Finset.mem_of_mem_erase h)
  have hfc : #(t.erase v₀) = d := by rw [Finset.card_erase_of_mem hv₀]; omega
  have ht' : insert (v₁ + 1) (t.erase v₀) ∈ kuhnGrid d := by
    have key : ∀ x ∈ t.erase v₀, x ≤ v₁ + 1 ∧ v₁ + 1 ≤ x + 1 := fun x hx => by
      have h3 := le_of_height_le ht hv₁ (hne x hx).1 (h1.trans_le (hne x hx).2)
      exact ⟨h3.2, add_le_add_left h3.1 1⟩
    intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Or.inl ⟨le_rfl, fun i => by simp⟩
    · exact Or.inr (key b hb)
    · exact Or.inl (key a ha)
    · exact ht a (hne a ha).1 b (hne b hb).1
  have hc' : #(insert (v₁ + 1) (t.erase v₀)) = d + 1 := by
    rw [Finset.card_insert_of_notMem hnotf, hfc]
  -- the heights of a `d`-face that contains the facet
  have hheight : ∀ u ∈ kuhnGrid d, #u = d + 1 → t.erase v₀ ⊆ u →
      ∃ x, x ∉ t.erase v₀ ∧ u = insert x (t.erase v₀) ∧
        (height x = m ∨ height x = m + 1 + d) := by
    intro u hu huc hfu
    obtain ⟨x, hx, hxu⟩ := Finset.exists_eq_insert_iff.2 ⟨hfu, by omega⟩
    refine ⟨x, hx, hxu.symm, ?_⟩
    have hxu' : x ∈ u := hxu ▸ Finset.mem_insert_self _ _
    obtain ⟨m', hm'⟩ := exists_image_height hu huc
    have hr : ∀ y ∈ u, m' ≤ height y ∧ height y ≤ m' + d := fun y hy =>
      Finset.mem_Icc.1 (hm' ▸ Finset.mem_image_of_mem _ hy)
    have h3 := hr v₁ (hfu hv₁f)
    have h4 := hr w (hfu hwf)
    have h5 := hr x hxu'
    -- the height of `x` is not one of the heights of the facet
    by_contra! hcon
    have h6 : m + 1 ≤ height x ∧ height x ≤ m + d := by omega
    obtain ⟨y, hy, hyx⟩ := hex (height x) (Finset.mem_Icc.2 ⟨by omega, h6.2⟩)
    have hyf : y ∈ t.erase v₀ := Finset.mem_erase.2 ⟨fun h => by rw [h] at hyx; omega, hy⟩
    exact hx (eq_of_height_eq (le_of_height_le hu (hfu hyf) hxu' hyx.le).1 hyx ▸ hyf)
  refine ⟨t.erase v₀, insert (v₁ + 1) (t.erase v₀), ht', hc', hfc,
    fun h => hnot (h ▸ Finset.mem_insert_self _ _), ?_, fun u hu huc => ⟨fun hfu => ?_, ?_⟩⟩
  · obtain ⟨m', hm'⟩ := exists_image_height ht' hc'
    have hr : ∀ y ∈ insert (v₁ + 1) (t.erase v₀), m' ≤ height y ∧ height y ≤ m' + d := fun y hy =>
      Finset.mem_Icc.1 (hm' ▸ Finset.mem_image_of_mem _ hy)
    have h3 := hr v₁ (Finset.mem_insert_of_mem hv₁f)
    have h4 := hr (v₁ + 1) (Finset.mem_insert_self _ _)
    rw [height_add_one] at h4
    rw [hm', show m' = m + 1 by omega]
  · obtain ⟨x, hx, rfl, hxh⟩ := hheight u hu huc hfu
    have hxu := Finset.mem_insert_self x (t.erase v₀)
    rcases hxh with hxh | hxh
    · left
      have h3 : w ≤ x + 1 :=
        (le_of_height_le hu hxu (Finset.mem_insert_of_mem hwf) (by omega)).2
      have h4 : w = x + 1 := eq_of_height_eq h3 (by rw [height_add_one]; omega)
      have h5 : x = v₀ := add_right_cancel (h4.symm.trans hw0)
      rw [h5, Finset.insert_erase hv₀]
    · right
      have h3 : x ≤ v₁ + 1 :=
        (le_of_height_le hu (Finset.mem_insert_of_mem hv₁f) hxu (by omega)).2
      rw [eq_of_height_eq h3 (by rw [height_add_one]; omega)]
  · rintro (rfl | rfl)
    · exact Finset.erase_subset _ _
    · exact Finset.subset_insert _ _

/-- **Every `d`-face of the grid is a coboundary** on the `d`-faces of bounded height. -/
theorem exists_cobdTwo_eq_indicator (hd : 0 < d) (M : ℤ) {t : Finset (Fin d → ℤ)}
    (ht : t ∈ kuhnGrid d) (hc : #t = d + 1) :
    ∃ y : Finset (Fin d → ℤ) → ZMod 2, ∀ u ∈ kuhnGrid d, #u = d + 1 → (∀ x ∈ u, height x ≤ M) →
      cobdTwo y u = if u = t then 1 else 0 := by
  have key : ∀ (n : ℕ) (m : ℤ) (t : Finset (Fin d → ℤ)), t ∈ kuhnGrid d → #t = d + 1 →
      t.image height = Finset.Icc m (m + d) → M ≤ m + n →
      ∃ y : Finset (Fin d → ℤ) → ZMod 2, ∀ u ∈ kuhnGrid d, #u = d + 1 → (∀ x ∈ u, height x ≤ M) →
        cobdTwo y u = if u = t then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro m t ht hc hm hM
      refine ⟨0, fun u _ _ huM => ?_⟩
      rw [map_zero, Pi.zero_apply, ite_eq_right]
      rintro rfl
      obtain ⟨v, hv, hvh⟩ := Finset.mem_image.1
        (hm ▸ Finset.mem_Icc.2 ⟨by omega, le_rfl⟩ : m + d ∈ u.image height)
      have := huM v hv
      push_cast at hM
      omega
    | succ n ih =>
      intro m t ht hc hm hM
      obtain ⟨f, t', ht', hc', hf, hne, hm', huniq⟩ := exists_next_face hd ht hc hm
      obtain ⟨y, hy⟩ := ih (m + 1) t' ht' hc' hm' (by push_cast at hM; omega)
      refine ⟨(fun s => if s ∈ ({f} : Finset (Finset (Fin d → ℤ))) then 1 else 0) + y,
        fun u hu huc huM => ?_⟩
      rw [map_add, Pi.add_apply, hy u hu huc huM, cobdTwo_indicator (by omega)]
      simp only [huniq u hu huc]
      by_cases h1 : u = t
      · subst h1
        simp [hne]
      · by_cases h2 : u = t'
        · subst h2
          simp only [h1, false_or, ite_true, ite_false]
          exact CharTwo.add_self_eq_zero _
        · simp [h1, h2]
  obtain ⟨m, hm⟩ := exists_image_height ht hc
  exact key (M - m).toNat m t ht hc hm (by omega)

/-- **The triangulation of the grid is locally finite**: a nonempty face lies in at most `3^d` faces
with one vertex more. -/
theorem card_cofaces_kuhnGrid_le {T : Finset (Finset (Fin d → ℤ))} (hT : ∀ t ∈ T, t ∈ kuhnGrid d)
    {t : Finset (Fin d → ℤ)} (ht : t.Nonempty) : #(cofaces T t) ≤ 3 ^ d := by
  obtain ⟨v, hv⟩ := ht
  have hsub : cofaces T t ⊆ (Fintype.piFinset fun i => Finset.Icc (v i - 1) (v i + 1)).image
      fun x => insert x t := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := mem_cofaces.1 hu
    obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h2, h3.symm⟩
    refine Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    rcases hT _ h1 v (h2 hv) x (Finset.mem_insert_self _ _) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have := h4 i
      have := h5 i
      simp only [Pi.add_apply, Pi.one_apply] at *
      omega
    · have := h4 i
      have := h5 i
      simp only [Pi.add_apply, Pi.one_apply] at *
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod (g := fun _ => 3) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  omega

/-- Points of the form `⌊x + t⌋` with `0 ≤ t ≤ 1` are the vertices of a face of the grid. -/
theorem mem_kuhnGrid_of_shift (x : Fin d → ℝ) {t : Finset (Fin d → ℤ)}
    (h : ∀ u ∈ t, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, u i = ⌊x i + s⌋) : t ∈ kuhnGrid d := by
  have key : ∀ (u v : Fin d → ℤ) (r s : ℝ), 0 ≤ r → s ≤ 1 → r ≤ s → (∀ i, u i = ⌊x i + r⌋) →
      (∀ i, v i = ⌊x i + s⌋) → u ≤ v ∧ v ≤ u + 1 := by
    intro u v r s hr hs hrs hu hv
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hu, hv]; exact Int.floor_mono (by linarith)
    · rw [Pi.add_apply, Pi.one_apply, hu, hv, ← Int.floor_add_one]
      exact Int.floor_mono (by linarith)
  intro u hu v hv
  obtain ⟨r, hr0, hr1, hur⟩ := h u hu
  obtain ⟨s, hs0, hs1, hvs⟩ := h v hv
  rcases le_total r s with hrs | hrs
  · exact Or.inl (key u v r s hr0 hs1 hrs hur hvs)
  · exact Or.inr (key v u s r hs0 hr1 hrs hvs hur)

end TopComb.Expansion
