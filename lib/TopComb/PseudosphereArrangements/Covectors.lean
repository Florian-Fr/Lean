module

public import TopComb.PseudosphereArrangements.Cells
public import TopComb.PseudosphereArrangements.Dimension
public import TopComb.OrientedMatroid.UnderlyingMatroid

/-!
# The oriented matroid of an arrangement of pseudospheres

Let the signs `σ x e` describe an arrangement of pseudospheres in a sphere `Z` of dimension `n`, and
let `E` be finite. The sign vectors `σ x` of the points of `Z` together with the zero vector are the
covectors of an oriented matroid.

## Main results

* `IsArrangement.exists_neg`: the sign vectors are symmetric.
* `IsArrangement.toOrientedMatroid`: the oriented matroid.
* `IsArrangement.flat_eq_empty_or`: the flat of `A` is a sphere of dimension `n - rk A`, and it is
  empty if `rk A = n + 1`; here `rk A` is the rank of `A` in the oriented matroid.
* `IsArrangement.rank_eq`: if no point lies on all pseudospheres, then the rank is `n + 1`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector

variable {X E : Type*} [TopologicalSpace X] {Z : Set X} {σ : X → E → SignType}
  {A : Set E} {F : Finset E} {Y : E → SignType} {x y : X} {e : E} {s : SignType}

private theorem trichotomy : ∀ a b : SignType, b ≠ 0 → a ≠ -b → a = 0 ∨ a = b := by decide

private theorem neg_ne : ∀ a : SignType, a ≠ 0 → a ≠ -a := by decide

private theorem comp_aux : ∀ a b : SignType, a = 0 ∨ a = b → (if -a = 0 then -b else -a) = -b := by
  decide

namespace IsArrangement

variable (h : IsArrangement Z σ)

include h

/-- A cell that lies on one side of `e`, for which the opposite cell exists and lies on the same
side of `e`, is this side. -/
private theorem cell_eq_side [DecidableEq E]
    (ih : ∀ (A : Set E) (G : Finset E), G.card ≤ F.card → ∀ x ∈ flat Z σ A,
      ∃ y ∈ flat Z σ A, ∀ f ∈ G, σ y f = -σ x f) (hY : ∀ f ∈ F, Y f ≠ 0) (hs : s ≠ 0)
    (h1 : ∀ z ∈ cell Z σ A F Y, σ z e = s) (hne : (cell Z σ A F Y).Nonempty)
    (h2 : ∀ z ∈ cell Z σ A F (-Y), σ z e = s) (hne' : (cell Z σ A F (-Y)).Nonempty) :
    {z ∈ flat Z σ A | σ z e = s} ⊆ cell Z σ A F Y := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hw⟩ := hne'
  have hH : IsPreconnected {z ∈ flat Z σ A | σ z e = s} := by
    rcases h.cut A e ⟨x, hx.1⟩ with h3 | ⟨j, h3⟩
    · exact absurd ((h1 x hx).symm.trans (h3 x hx.1)) hs
    · exact h3.isPreconnected_side hs
  let k : X → Bool := fun z => decide (z ∈ cell Z σ A F Y)
  have hk : ContinuousOn k {z ∈ flat Z σ A | σ z e = s} := by
    intro z hz
    refine tendsto_nhds_of_eventually_eq ?_
    refine Eventually.filter_mono (nhdsWithin_mono z (sep_subset (flat Z σ A) _)) ?_
    by_cases hzc : z ∈ cell Z σ A F Y
    · filter_upwards [h.cell_mem_nhdsWithin hY hzc] with z' hz'
      simp [k, hz', hzc]
    · by_contra hcon
      -- then `z` is in the closure of the cell, but not in the cell
      have hcl : z ∈ closure (cell Z σ A F Y) := by
        refine mem_closure_iff_frequently.2
          (((not_eventually.1 hcon).filter_mono nhdsWithin_le_nhds).mono fun z' hz' => ?_)
        simpa [k, hzc] using hz'
      have h01 : ∀ f ∈ F, σ z f = 0 ∨ σ z f = Y f := fun f hf =>
        h.eq_zero_or_eq_of_mem_closure hz.1 hcl hf
      obtain ⟨f, hf, hfz⟩ : ∃ f ∈ F, σ z f ≠ Y f := by
        by_contra! h3
        exact hzc ⟨hz.1, h3⟩
      have hf0 : σ z f = 0 := (h01 f hf).resolve_right hfz
      -- the opposite point in the flat of `f`, for the elements of `F` and `e`
      have hze : e ≠ f := by
        rintro rfl
        exact hs (hz.2.symm.trans hf0)
      by_cases heF : e ∈ F
      · have h3 := h1 x hx
        have h4 := h2 w hw
        rw [hx.2 e heF] at h3
        rw [hw.2 e heF, Pi.neg_apply, h3] at h4
        exact neg_ne s hs h4.symm
      obtain ⟨z', hz', hz'e⟩ := ih (insert f A) (insert e (F.erase f)) (by
        rw [Finset.card_insert_of_notMem (fun h => heF (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hf]) z (by rw [flat_insert]; exact ⟨hz.1, hf0⟩)
      rw [flat_insert] at hz'
      obtain ⟨u, hu, hue⟩ := h.exists_comp hz'.1 hw.1 (insert e F)
      have hu2 : u ∈ cell Z σ A F (-Y) := by
        refine ⟨hu, fun g hg => ?_⟩
        rw [hue g (Finset.mem_insert_of_mem hg), comp_apply, hw.2 g hg, Pi.neg_apply]
        by_cases hgf : g = f
        · rw [hgf, hz'.2, ite_eq_left rfl]
        · rw [hz'e g (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hgf, hg⟩))]
          exact comp_aux _ _ (h01 g hg)
      have h5 := h2 u hu2
      have h6 : σ z' e = -s := (hz'e e (Finset.mem_insert_self _ _)).trans (by rw [hz.2])
      have h7 : -s ≠ 0 := fun h0 => hs (SignType.neg_eq_zero_iff.1 h0)
      rw [hue e (Finset.mem_insert_self _ _), comp_of_ne_zero (h6 ▸ h7), h6] at h5
      exact neg_ne s hs h5.symm
  intro z hz
  have h3 := hH.constant hk hz (y := x) ⟨hx.1, h1 x hx⟩
  simpa [k, hx] using h3

private theorem exists_neg_aux [DecidableEq E] (n : ℕ) : ∀ (A : Set E) (F : Finset E), F.card = n →
    ∀ x ∈ flat Z σ A, ∃ y ∈ flat Z σ A, ∀ f ∈ F, σ y f = -σ x f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A F hn x hx
    by_cases h0 : ∃ e ∈ F, σ x e = 0
    · obtain ⟨e, he, he0⟩ := h0
      obtain ⟨y, hy, hyF⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem he) (insert e A) (F.erase e) rfl
        x (by rw [flat_insert]; exact ⟨hx, he0⟩)
      rw [flat_insert] at hy
      refine ⟨y, hy.1, fun f hf => ?_⟩
      by_cases hfe : f = e
      · rw [hfe, hy.2, he0, neg_zero]
      · exact hyF f (Finset.mem_erase.2 ⟨hfe, hf⟩)
    push Not at h0
    rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨x, hx, by simp⟩
    have hs : -σ x e ≠ 0 := fun h' => h0 e he (SignType.neg_eq_zero_iff.1 h')
    have hsplit : ∀ {z Y}, z ∈ cell Z σ A (F.erase e) Y → σ z e = Y e → ∀ f ∈ F, σ z f = Y f := by
      intro z Y hz hze f hf
      by_cases hfe : f = e
      · rw [hfe, hze]
      · exact hz.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
    rcases (F.erase e).eq_empty_or_nonempty with hF | ⟨g, hg⟩
    · rcases h.cut A e ⟨x, hx⟩ with h3 | ⟨j, h3⟩
      · exact absurd (h3 x hx) (h0 e he)
      · obtain ⟨y, hy, hye⟩ := h3.exists_eq hs
        exact ⟨y, hy, hsplit (Y := -σ x) ⟨hy, by simp [hF]⟩ hye⟩
    by_contra hcon
    push Not at hcon
    have hlt : (F.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem he
    have ih' : ∀ (A : Set E) (G : Finset E), G.card ≤ (F.erase e).card → ∀ x ∈ flat Z σ A,
        ∃ y ∈ flat Z σ A, ∀ f ∈ G, σ y f = -σ x f := fun A G hG => ih _ (hG.trans_lt hlt) A G rfl
    have hY : ∀ f ∈ F.erase e, σ x f ≠ 0 := fun f hf => h0 f (Finset.mem_of_mem_erase hf)
    have hY' : ∀ f ∈ F.erase e, (-σ x) f ≠ 0 := fun f hf h' =>
      hY f hf (SignType.neg_eq_zero_iff.1 h')
    -- the opposite cell for the other elements is on the same side of `e`
    obtain ⟨w, hw, hwF⟩ := ih' A _ le_rfl x hx
    have h2 : ∀ z ∈ cell Z σ A (F.erase e) (-σ x), σ z e = σ x e := by
      intro z hz
      have hne : ∀ z ∈ cell Z σ A (F.erase e) (-σ x), σ z e ≠ -σ x e := fun z hz hze => by
        obtain ⟨f, hf, hf'⟩ := hcon z hz.1
        exact hf' (hsplit hz hze f hf)
      refine (trichotomy _ _ (h0 e he) (hne z hz)).resolve_left fun hz0 => ?_
      obtain ⟨z', hz', hz'c⟩ := ((h.frequently_eq hz.1 hz0 hx (h0 e he) hs).and_eventually
        (h.cell_mem_nhdsWithin hY' hz)).exists
      exact hne z' hz'c hz'
    have hx1 : x ∈ cell Z σ A (F.erase e) (σ x) := ⟨hx, fun _ _ => rfl⟩
    have h1 : ∀ z ∈ cell Z σ A (F.erase e) (σ x), σ z e = σ x e := by
      refine fun z hz => h.eq_of_forall_ne_zero ⟨g, hg, hY g hg⟩ hz hx1 fun z hz hz0 => ?_
      obtain ⟨y, hy, hyF⟩ := ih' (insert e A) (F.erase e) le_rfl z
        (by rw [flat_insert]; exact ⟨hz.1, hz0⟩)
      rw [flat_insert] at hy
      refine h0 e he ((h2 y ⟨hy.1, fun f hf => ?_⟩).symm.trans hy.2)
      rw [hyF f hf, hz.2 f hf, Pi.neg_apply]
    have h3 := h.cell_eq_side ih' hY (h0 e he) h1 ⟨x, hx1⟩ h2 ⟨w, hw, hwF⟩
    have h4 := h3 ⟨hw, h2 w ⟨hw, hwF⟩⟩
    exact neg_ne _ (hY g hg) ((h4.2 g hg).symm.trans (hwF g hg))

/-- **Symmetry.** For every point of a flat there is a point of the flat with the opposite signs on
`F`. -/
theorem exists_neg (hx : x ∈ flat Z σ A) (F : Finset E) :
    ∃ y ∈ flat Z σ A, ∀ f ∈ F, σ y f = -σ x f := by
  classical
  exact h.exists_neg_aux _ A F rfl x hx

variable [Finite E]

/-- **The oriented matroid of an arrangement of pseudospheres.** Its covectors are the sign vectors
of the points and the zero vector. -/
def toOrientedMatroid : OrientedMatroid E where
  covectors := insert 0 (σ '' Z)
  zero_mem := mem_insert _ _
  neg_mem := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · simp
    · have := Fintype.ofFinite E
      obtain ⟨y, hy, hyx⟩ := h.exists_neg (A := ∅) (by rwa [flat_empty]) Finset.univ
      rw [flat_empty] at hy
      exact Or.inr ⟨y, hy, funext fun f => hyx f (Finset.mem_univ f)⟩
  comp_mem := by
    rintro _ _ (rfl | ⟨x, hx, rfl⟩) (rfl | ⟨y, hy, rfl⟩)
    · simp
    · exact Or.inr ⟨y, hy, by simp⟩
    · exact Or.inr ⟨x, hx, by simp⟩
    · have := Fintype.ofFinite E
      obtain ⟨z, hz, hzx⟩ := h.exists_comp (A := ∅) (x := x) (y := y) (by rwa [flat_empty])
        (by rwa [flat_empty]) Finset.univ
      rw [flat_empty] at hz
      exact Or.inr ⟨z, hz, funext fun f => hzx f (Finset.mem_univ f)⟩
  elim := by
    rintro _ _ (rfl | ⟨x, hx, rfl⟩) (rfl | ⟨y, hy, rfl⟩) e he
    · exact absurd rfl he.1
    · exact absurd rfl he.1
    · exact absurd (by rw [he.2]; simp) he.1
    · classical
      have := Fintype.ofFinite E
      by_cases h0 : ∃ f ∉ sep (σ x) (σ y), (σ x ∘ₛ σ y) f ≠ 0
      · obtain ⟨f, hf, hf0⟩ := h0
        obtain ⟨z, hz, hze, hzF⟩ := h.exists_elim (F := Finset.univ.filter (· ∉ sep (σ x) (σ y)))
          hx hy he (by simp) ⟨f, by simpa using hf, hf0⟩
        exact ⟨_, Or.inr ⟨z, hz, rfl⟩, hze, fun f hf => hzF f (by simpa using hf)⟩
      · push Not at h0
        exact ⟨0, mem_insert _ _, rfl, fun f hf => (h0 f hf).symm⟩

theorem mem_covectors_toOrientedMatroid {W : E → SignType} :
    W ∈ h.toOrientedMatroid.covectors ↔ W = 0 ∨ ∃ x ∈ Z, σ x = W := Iff.rfl

theorem apply_mem_covectors (hx : x ∈ Z) : σ x ∈ h.toOrientedMatroid.covectors :=
  Or.inr ⟨x, hx, rfl⟩

/-- An element is in the closure of `A` if and only if its sign is zero on the flat of `A`. -/
theorem mem_closure_iff : e ∈ h.toOrientedMatroid.toMatroid.closure A ↔
    ∀ x ∈ flat Z σ A, σ x e = 0 := by
  rw [OrientedMatroid.mem_closure_toMatroid]
  constructor
  · exact fun h1 x hx => h1 _ (h.apply_mem_covectors hx.1) hx.2
  · rintro h1 _ (rfl | ⟨x, hx, rfl⟩) h2
    · rfl
    · exact h1 x ⟨hx, h2⟩

/-- **Dimension and rank.** In a sphere of dimension `n` the flat of `A` is a sphere of dimension
`n - rk A`, or it is empty and `rk A = n + 1`. -/
theorem flat_eq_empty_or {n : ℕ} (hZ : IsTopSphere n Z) (A : Set E) :
    (flat Z σ A = ∅ ∧ h.toOrientedMatroid.rk A = n + 1) ∨
      ∃ j, IsTopSphere j (flat Z σ A) ∧ h.toOrientedMatroid.rk A + j = n := by
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty =>
    refine Or.inr ⟨n, by rwa [flat_empty], ?_⟩
    have h1 := h.toOrientedMatroid.coe_rk ∅
    rw [Matroid.eRk_empty] at h1
    rw [show h.toOrientedMatroid.rk ∅ = 0 by exact_mod_cast h1, zero_add]
  | @insert e A he _ ih =>
    by_cases hcl : e ∈ h.toOrientedMatroid.toMatroid.closure A
    · have h1 : flat Z σ (insert e A) = flat Z σ A := by
        rw [flat_insert]
        exact Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, h.mem_closure_iff.1 hcl x hx⟩
      have h2 : h.toOrientedMatroid.rk (insert e A) = h.toOrientedMatroid.rk A := by
        rw [← OrientedMatroid.rk_closure, Matroid.closure_insert_eq_of_mem_closure hcl,
          OrientedMatroid.rk_closure]
      rwa [h1, h2]
    · have h2 : h.toOrientedMatroid.rk (insert e A) = h.toOrientedMatroid.rk A + 1 := by
        have h1 := h.toOrientedMatroid.toMatroid.eRk_insert_eq_add_one (e := e) (X := A)
          ⟨mem_univ e, hcl⟩
        rw [← OrientedMatroid.coe_rk, ← OrientedMatroid.coe_rk] at h1
        exact_mod_cast h1
      rw [h.mem_closure_iff] at hcl
      push Not at hcl
      obtain ⟨x, hx, hxe⟩ := hcl
      obtain ⟨j, hj, hjn⟩ := ih.resolve_left fun h1 => (h1.1.subset hx : x ∈ (∅ : Set X))
      obtain ⟨i, hi⟩ := (h.cut A e ⟨x, hx⟩).resolve_left fun h1 => hxe (h1 x hx)
      obtain rfl := hi.isTopSphere.dim_eq hj
      rw [flat_insert, h2]
      rcases i with _ | i
      · exact Or.inl ⟨hi.zeros_eq_empty, by omega⟩
      · exact Or.inr ⟨i, hi.isTopSphere_zeros, by omega⟩

/-- **The rank.** If no point of the sphere `Z` of dimension `n` is a zero of all elements, then the
rank of the oriented matroid is `n + 1`. -/
theorem rank_eq {n : ℕ} (hZ : IsTopSphere n Z) (he : flat Z σ univ = ∅) :
    h.toOrientedMatroid.rank = n + 1 := by
  rcases h.flat_eq_empty_or hZ univ with h1 | ⟨j, h1, -⟩
  · rw [← OrientedMatroid.rk_univ, h1.2]
  · exact absurd he h1.nonempty.ne_empty

/-- The rank is at most `n + 1`. -/
theorem rank_le {n : ℕ} (hZ : IsTopSphere n Z) : h.toOrientedMatroid.rank ≤ n + 1 := by
  rw [← OrientedMatroid.rk_univ]
  rcases h.flat_eq_empty_or hZ univ with h1 | ⟨j, -, h1⟩ <;> omega

end IsArrangement

end TopComb.PseudosphereArrangements
