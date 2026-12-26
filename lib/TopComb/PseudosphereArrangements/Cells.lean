module

public import TopComb.PseudosphereArrangements.Cuts
public import TopComb.OrientedMatroid.SignVector

/-!
# Cells of arrangements of pseudospheres

Let `Z` be a subset of a space and let `σ x e` be the sign of the point `x` with respect to the
element `e` of a set `E`. The *flat* of a set `A ⊆ E` is the set `Z_A` of the points of `Z` with
`σ x e = 0` for `e ∈ A`. The signs describe an *arrangement of pseudospheres* in `Z`
(`IsArrangement`) if every nonempty flat is a sphere, and for every nonempty flat `Z_A` and every
`e ∈ E` either `σ x e = 0` for all `x ∈ Z_A`, or `Z_A` is cut by `e` as the standard sphere is cut
by its equator (`IsCut`). Elements with `σ x e = 0` for all `x ∈ Z` and elements with the same zeros
are allowed. So the restriction to a flat and to a subset of `E` is again an arrangement.

The set `E` need not be finite here; the results are on finite sets `F ⊆ E` of elements.

## Main results

* `IsArrangement.isPreconnected_cell`: the points of a flat with given signs on `F`, which are not
  all zero, form a connected set.
* `IsArrangement.mem_closure_cell`: if `x` and `y` are points of a flat, then `x` is in the closure
  of the set of the points with the signs `σ x ∘ₛ σ y` on `F`.
* `IsArrangement.exists_elim`: elimination.

The existence of points with opposite signs is `IsArrangement.exists_neg` in
`TopComb.PseudosphereArrangements.Covectors`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector

variable {X E : Type*} [TopologicalSpace X] {Z : Set X} {σ : X → E → SignType}

/-- The points of `Z` whose signs are zero on `A`. -/
def flat (Z : Set X) (σ : X → E → SignType) (A : Set E) : Set X := {x ∈ Z | ∀ e ∈ A, σ x e = 0}

/-- The signs `σ x e` describe an arrangement of pseudospheres in `Z`. -/
structure IsArrangement (Z : Set X) (σ : X → E → SignType) : Prop where
  /-- Every nonempty flat is a sphere. -/
  sphere : ∀ A : Set E, (flat Z σ A).Nonempty → ∃ j, IsTopSphere j (flat Z σ A)
  /-- Every nonempty flat is contained in the zeros of `e` or cut by `e`. -/
  cut : ∀ (A : Set E) (e : E), (flat Z σ A).Nonempty →
    (∀ x ∈ flat Z σ A, σ x e = 0) ∨ ∃ j, IsCut j (flat Z σ A) fun x => σ x e

variable {A : Set E} {F : Finset E} {Y : E → SignType} {x y : X} {e : E} {s : SignType}

omit [TopologicalSpace X] in
theorem mem_flat : x ∈ flat Z σ A ↔ x ∈ Z ∧ ∀ e ∈ A, σ x e = 0 := Iff.rfl

omit [TopologicalSpace X] in
@[simp]
theorem flat_empty : flat Z σ ∅ = Z := by
  ext x
  simp [mem_flat]

omit [TopologicalSpace X] in
theorem flat_flat (A B : Set E) : flat (flat Z σ A) σ B = flat Z σ (A ∪ B) := by
  ext x
  simp only [mem_flat, mem_union, and_assoc, or_imp, forall_and]

omit [TopologicalSpace X] in
theorem flat_insert (A : Set E) (e : E) : flat Z σ (insert e A) = {x ∈ flat Z σ A | σ x e = 0} := by
  ext x
  simp only [mem_flat, forall_mem_insert, mem_ofPred_eq]
  tauto

omit [TopologicalSpace X] in
theorem flat_mono {B : Set E} (h : A ⊆ B) : flat Z σ B ⊆ flat Z σ A :=
  fun _ hx => ⟨hx.1, fun e he => hx.2 e (h he)⟩

/-- The points of the flat of `A` with the signs `Y` on `F`. -/
def cell (Z : Set X) (σ : X → E → SignType) (A : Set E) (F : Finset E) (Y : E → SignType) : Set X :=
  {x ∈ flat Z σ A | ∀ f ∈ F, σ x f = Y f}

omit [TopologicalSpace X] in
theorem mem_cell : x ∈ cell Z σ A F Y ↔ x ∈ flat Z σ A ∧ ∀ f ∈ F, σ x f = Y f := Iff.rfl

/-! ### Cutting a connected set -/

/-- Let `C` be a connected open subset of a sphere that is cut by `g`. If the zeros of `g` in `C`
form a connected set, then so do the points of `C` with `g = s`. -/
theorem IsCut.isPreconnected_inter {j : ℕ} {S C : Set X} {g : X → SignType} (h : IsCut j S g)
    (hCS : C ⊆ S) (hopen : ∀ x ∈ C, C ∈ 𝓝[S] x) (hC : IsPreconnected C)
    (hD : IsPreconnected {x ∈ C | g x = 0}) (hs : s ≠ 0) : IsPreconnected {x ∈ C | g x = s} := by
  classical
  have hev : ∀ x ∈ C, g x ≠ 0 → ∀ᶠ y in 𝓝[C] x, g y = g x := fun x hx h0 =>
    (h.eventually_eq (hCS hx) h0).filter_mono (nhdsWithin_mono x hCS)
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  rcases Set.eq_empty_or_nonempty {x ∈ C | g x = 0} with hD0 | ⟨w₀, hw₀⟩
  · -- then `g` is constant on `C`
    have hg : ContinuousOn g C := fun z hz => by
      have h0 : g z ≠ 0 := fun h0 => (hD0.subset ⟨hz, h0⟩ : z ∈ (∅ : Set X))
      exact tendsto_nhds_of_eventually_eq (hev z hz h0)
    have hall : {x ∈ C | g x = s} = C := by
      refine Subset.antisymm (fun _ h => h.1) fun z hz => ⟨hz, ?_⟩
      exact (hC.constant hg hz hx.1).trans hx.2
    rw [hall] at hf
    exact hC.constant hf hx.1 hy.1
  · -- the value of `f` near a point of the equator
    have hval : ∀ w ∈ {x ∈ C | g x = 0}, ∃ b, ∀ᶠ y in 𝓝[S] w, g y = s → f y = b := by
      intro w hw
      obtain ⟨K, hKC, hK, hKs, hKN⟩ := h.exists_isPreconnected (hCS hw.1) hs (hopen w hw.1)
      have hKf : ContinuousOn f K := hf.mono fun z hz => ⟨hKC hz, (hKs z hz).2⟩
      rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · exact ⟨true, hKN.mono fun z hz h => absurd (hz h) (notMem_empty z)⟩
      · exact ⟨f z₀, hKN.mono fun z hz h => hK.constant hKf (hz h) hz₀⟩
    choose! b hb using hval
    have hbc : ContinuousOn b {x ∈ C | g x = 0} := by
      intro w hw
      refine tendsto_nhds_of_eventually_eq ?_
      have h1 := (eventually_eventually_nhdsWithin.2 (hb w hw)).filter_mono
        (nhdsWithin_mono w ((sep_subset C fun x => g x = 0).trans hCS))
      filter_upwards [h1, self_mem_nhdsWithin] with w' h2 hw'
      obtain ⟨z, hz, hz1, hz2⟩ := ((h.frequently_eq (hCS hw'.1) hw'.2 hs).and_eventually
        (h2.and (hb w' hw'))).exists
      exact (hz2 hz).symm.trans (hz1 hz)
    have hbD : ∀ w ∈ {x ∈ C | g x = 0}, b w = b w₀ := fun w hw => hD.constant hbc hw hw₀
    let k : X → Bool := fun x => if g x = s then f x else b w₀
    have hk : ContinuousOn k C := by
      intro z hz
      by_cases h0 : g z = 0
      · refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [(hb z ⟨hz, h0⟩).filter_mono (nhdsWithin_mono z hCS)] with z' hz'
        simp only [k, h0, hs.symm, ite_false]
        split_ifs with h1
        · rw [hz' h1, hbD z ⟨hz, h0⟩]
        · rfl
      · by_cases h1 : g z = s
        · have h2 : ContinuousWithinAt f C z := by
            refine (hf z ⟨hz, h1⟩).mono_of_mem_nhdsWithin ?_
            filter_upwards [hev z hz h0, self_mem_nhdsWithin] with z' hz' hz2
            exact ⟨hz2, hz'.trans h1⟩
          refine h2.congr_of_eventuallyEq ?_ (by simp [k, h1])
          filter_upwards [hev z hz h0] with z' hz'
          simp [k, hz', h1]
        · refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [hev z hz h0] with z' hz'
          simp [k, hz', h1]
    have hkf : ∀ z ∈ {x ∈ C | g x = s}, f z = b w₀ := fun z hz => by
      have h1 := hC.constant hk hz.1 hw₀.1
      simpa [k, hz.2, hw₀.2, hs.symm] using h1
    rw [hkf x hx, hkf y hy]

namespace IsArrangement

variable (h : IsArrangement Z σ)

include h

/-- The restriction to a flat. -/
theorem restrict (A : Set E) : IsArrangement (flat Z σ A) σ where
  sphere B hB := by
    rw [flat_flat] at hB ⊢
    exact h.sphere _ hB
  cut B e hB := by
    rw [flat_flat] at hB ⊢
    exact h.cut _ e hB

/-- The restriction to a subset of the elements, or more generally along a map. -/
theorem comp {E' : Type*} (φ : E' → E) : IsArrangement Z fun x e => σ x (φ e) := by
  have h1 : ∀ B : Set E', flat Z (fun x e => σ x (φ e)) B = flat Z σ (φ '' B) := fun B => by
    ext x
    simp [mem_flat]
  constructor
  · intro B hB
    rw [h1] at hB ⊢
    exact h.sphere _ hB
  · intro B e hB
    rw [h1] at hB ⊢
    exact h.cut _ (φ e) hB

/-- A sign that is not zero is locally constant on a flat. -/
theorem eventually_eq (hx : x ∈ flat Z σ A) (he : σ x e ≠ 0) :
    ∀ᶠ y in 𝓝[flat Z σ A] x, σ y e = σ x e := by
  rcases h.cut A e ⟨x, hx⟩ with h1 | ⟨j, h1⟩
  · exact absurd (h1 x hx) he
  · exact h1.eventually_eq hx he

/-- If a flat has points where the sign of `e` is not zero, then every zero is a limit of points
with a given sign. -/
theorem frequently_eq (hx : x ∈ flat Z σ A) (he : σ x e = 0)
    (hy : y ∈ flat Z σ A) (hye : σ y e ≠ 0) (hs : s ≠ 0) :
    ∃ᶠ z in 𝓝[flat Z σ A] x, σ z e = s := by
  rcases h.cut A e ⟨x, hx⟩ with h1 | ⟨j, h1⟩
  · exact absurd (h1 y hy) hye
  · exact h1.frequently_eq hx he hs

theorem eventually_forall_eq (hx : x ∈ flat Z σ A) (F : Finset E) (hF : ∀ f ∈ F, σ x f ≠ 0) :
    ∀ᶠ y in 𝓝[flat Z σ A] x, ∀ f ∈ F, σ y f = σ x f :=
  (Finset.eventually_all F).2 fun f hf => h.eventually_eq hx (hF f hf)

/-- If all signs of `Y` on `F` are nonzero, then the cell is open in the flat. -/
theorem cell_mem_nhdsWithin (hY : ∀ f ∈ F, Y f ≠ 0) (hx : x ∈ cell Z σ A F Y) :
    cell Z σ A F Y ∈ 𝓝[flat Z σ A] x := by
  filter_upwards [h.eventually_forall_eq hx.1 F fun f hf => hx.2 f hf ▸ hY f hf,
    self_mem_nhdsWithin] with y hy hyA
  exact ⟨hyA, fun f hf => (hy f hf).trans (hx.2 f hf)⟩

omit [TopologicalSpace X] h in
/-- An element with the sign zero can be moved from `F` to `A`. -/
theorem cell_eq_of_eq_zero [DecidableEq E] (he : e ∈ F) (hY : Y e = 0) :
    cell Z σ A F Y = cell Z σ (insert e A) (F.erase e) Y := by
  ext x
  simp only [mem_cell, flat_insert, mem_ofPred_eq, Finset.mem_erase, and_imp]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨⟨h1, (h2 e he).trans hY⟩, fun f _ hf => h2 f hf⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun f hf => ?_⟩
    by_cases hfe : f = e
    · rw [hfe, h2, hY]
    · exact h3 f hfe hf

/-- **Cells are connected.** The points of a flat with given signs on `F`, not all of them zero,
form a connected set. -/
theorem isPreconnected_cell (hY : ∃ f ∈ F, Y f ≠ 0) : IsPreconnected (cell Z σ A F Y) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F A with
  | _ n ih =>
    obtain ⟨f, hf, hf0⟩ := hY
    by_cases h0 : ∃ e ∈ F, Y e = 0
    · obtain ⟨e, he, he0⟩ := h0
      rw [cell_eq_of_eq_zero he he0]
      refine ih _ ?_ ⟨f, Finset.mem_erase.2 ⟨fun h => hf0 (h ▸ he0), hf⟩, hf0⟩ rfl
      rw [← hn]
      exact Finset.card_erase_lt_of_mem he
    push Not at h0
    rcases (flat Z σ A).eq_empty_or_nonempty with hA | hA
    · exact Subsingleton.isPreconnected fun x hx => absurd hx.1 (hA ▸ notMem_empty x)
    by_cases h1 : ∃ e ∈ F, e ≠ f
    · obtain ⟨e, he, hef⟩ := h1
      have hlt : (F.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem he
      have hF : ∃ f ∈ F.erase e, Y f ≠ 0 := ⟨f, Finset.mem_erase.2 ⟨hef.symm, hf⟩, hf0⟩
      have hC := ih _ hlt (A := A) hF rfl
      have hD := ih _ hlt (A := insert e A) hF rfl
      have hcell : cell Z σ A F Y = {x ∈ cell Z σ A (F.erase e) Y | σ x e = Y e} := by
        ext x
        simp only [mem_cell, mem_ofPred_eq, Finset.mem_erase, and_imp]
        constructor
        · exact fun ⟨h1, h2⟩ => ⟨⟨h1, fun f _ hf => h2 f hf⟩, h2 e he⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun f hf => ?_⟩
          by_cases hfe : f = e
          · rw [hfe, h3]
          · exact h2 f hfe hf
      have hcell0 : cell Z σ (insert e A) (F.erase e) Y =
          {x ∈ cell Z σ A (F.erase e) Y | σ x e = 0} := by
        ext x
        simp only [mem_cell, flat_insert, mem_ofPred_eq]
        tauto
      rw [hcell]
      rcases h.cut A e hA with h2 | ⟨j, h2⟩
      · refine Subsingleton.isPreconnected fun x hx => absurd ?_ (h0 e he)
        rw [← hx.2, h2 x hx.1.1]
      · refine h2.isPreconnected_inter (fun x hx => hx.1) (fun x hx => ?_) hC (hcell0 ▸ hD)
          (h0 e he)
        exact h.cell_mem_nhdsWithin (fun f hf => h0 f (Finset.mem_of_mem_erase hf)) hx
    · push Not at h1
      have hcell : cell Z σ A F Y = {x ∈ flat Z σ A | σ x f = Y f} := by
        ext x
        simp only [mem_cell, mem_ofPred_eq]
        exact and_congr_right fun _ => ⟨fun h => h f hf, fun h e he => by rw [h1 e he, h]⟩
      rw [hcell]
      rcases h.cut A f hA with h2 | ⟨j, h2⟩
      · refine Subsingleton.isPreconnected fun x hx => absurd ?_ hf0
        rw [← hx.2, h2 x hx.1]
      · exact h2.isPreconnected_side hf0

/-- If `e` has no zeros in a cell whose signs are not all zero, then its sign is constant there. -/
theorem eq_of_forall_ne_zero (hY : ∃ f ∈ F, Y f ≠ 0) (hx : x ∈ cell Z σ A F Y)
    (hy : y ∈ cell Z σ A F Y) (h0 : ∀ z ∈ cell Z σ A F Y, σ z e ≠ 0) : σ x e = σ y e := by
  refine (h.isPreconnected_cell hY).constant (f := fun z => σ z e) (fun z hz => ?_) hx hy
  exact tendsto_nhds_of_eventually_eq ((h.eventually_eq hz.1 (h0 z hz)).filter_mono
    (nhdsWithin_mono z fun _ hw => (mem_cell.1 hw).1))

private theorem mem_closure_cell_aux (hx : x ∈ flat Z σ A) (hxF : ∀ f ∈ F, σ x f = 0)
    (hy : y ∈ flat Z σ A) : x ∈ closure (cell Z σ A F (σ y)) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F A y with
  | _ n ih =>
    by_cases h0 : ∃ e ∈ F, σ y e = 0
    · obtain ⟨e, he, he0⟩ := h0
      rw [cell_eq_of_eq_zero he he0]
      refine ih _ (hn ▸ Finset.card_erase_lt_of_mem he) ?_
        (fun f hf => hxF f (Finset.mem_of_mem_erase hf)) ?_ rfl
      · rw [flat_insert]
        exact ⟨hx, hxF e he⟩
      · rw [flat_insert]
        exact ⟨hy, he0⟩
    push Not at h0
    rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact subset_closure ⟨hx, by simp⟩
    have hlt : (F.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem he
    have hF : ∀ f ∈ F.erase e, σ x f = 0 := fun f hf => hxF f (Finset.mem_of_mem_erase hf)
    have hsplit : ∀ z ∈ cell Z σ A (F.erase e) (σ y), σ z e = σ y e → z ∈ cell Z σ A F (σ y) := by
      refine fun z hz hze => ⟨hz.1, fun f hf => ?_⟩
      by_cases hfe : f = e
      · rw [hfe, hze]
      · exact hz.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
    by_cases h1 : ∃ w ∈ cell Z σ A (F.erase e) (σ y), σ w e = 0
    · -- approximate by zeros of `e` in the larger cell
      obtain ⟨w, hw, hwe⟩ := h1
      have hcell : cell Z σ (insert e A) (F.erase e) (σ w) =
          {z ∈ cell Z σ A (F.erase e) (σ y) | σ z e = 0} := by
        ext z
        simp only [mem_cell, flat_insert, mem_ofPred_eq]
        constructor
        · exact fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun f hf => (h3 f hf).trans (hw.2 f hf)⟩, h2⟩
        · exact fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, fun f hf => (h3 f hf).trans (hw.2 f hf).symm⟩
      have h2 := ih _ hlt (A := insert e A) (F := F.erase e) (y := w)
        (by rw [flat_insert]; exact ⟨hx, hxF e he⟩) hF
        (by rw [flat_insert]; exact ⟨hw.1, hwe⟩) rfl
      rw [hcell] at h2
      refine closure_minimal ?_ isClosed_closure h2
      rintro z ⟨hz, hze⟩
      have h3 := h.frequently_eq hz.1 hze hy (h0 e he) (h0 e he)
      have h4 := h.cell_mem_nhdsWithin (fun f hf => h0 f (Finset.mem_of_mem_erase hf)) hz
      rw [mem_closure_iff_frequently]
      refine ((h3.and_eventually h4).filter_mono nhdsWithin_le_nhds).mono ?_
      exact fun z' hz' => hsplit z' hz'.2 hz'.1
    · push Not at h1
      by_cases h2 : (F.erase e).Nonempty
      · obtain ⟨f, hf⟩ := h2
        have hy' : y ∈ cell Z σ A (F.erase e) (σ y) := ⟨hy, fun _ _ => rfl⟩
        have h3 := ih _ hlt (F := F.erase e) hx hF hy rfl
        refine closure_mono (fun z hz => hsplit z hz ?_) h3
        exact h.eq_of_forall_ne_zero ⟨f, hf, h0 f (Finset.mem_of_mem_erase hf)⟩ hz hy' h1
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        have h3 := h.frequently_eq hx (hxF e he) hy (h0 e he) (h0 e he)
        rw [mem_closure_iff_frequently]
        refine ((h3.and_eventually self_mem_nhdsWithin).filter_mono nhdsWithin_le_nhds).mono ?_
        exact fun z hz => hsplit z ⟨hz.2, by simp [h2]⟩ hz.1

/-- **Composition.** If `x` and `y` are points of a flat, then `x` is a limit of points of the flat
with the signs `σ x ∘ₛ σ y` on `F`. -/
theorem mem_closure_cell (hx : x ∈ flat Z σ A) (hy : y ∈ flat Z σ A) (F : Finset E) :
    x ∈ closure (cell Z σ A F (σ x ∘ₛ σ y)) := by
  classical
  have h1 := h.mem_closure_cell_aux (F := F.filter fun f => σ x f = 0) hx (by simp) hy
  have h2 := h.eventually_forall_eq hx (F.filter fun f => σ x f ≠ 0) (by simp)
  have h3 := h2.filter_mono (nhdsWithin_mono x
    (fun z hz => (mem_cell.1 hz).1 : cell Z σ A (F.filter fun f => σ x f = 0) (σ y) ⊆ _))
  rw [mem_closure_iff_nhdsWithin_neBot] at h1
  have h4 : ∀ᶠ z in 𝓝[cell Z σ A (F.filter fun f => σ x f = 0) (σ y)] x,
      z ∈ cell Z σ A F (σ x ∘ₛ σ y) := by
    filter_upwards [h3, self_mem_nhdsWithin] with z hz hz'
    refine ⟨hz'.1, fun f hf => ?_⟩
    by_cases h0 : σ x f = 0
    · rw [comp_of_eq_zero h0]
      exact hz'.2 f (Finset.mem_filter.2 ⟨hf, h0⟩)
    · rw [comp_of_ne_zero h0]
      exact hz f (Finset.mem_filter.2 ⟨hf, h0⟩)
  exact mem_closure_iff_frequently.2 (h4.frequently.filter_mono nhdsWithin_le_nhds)

theorem exists_comp (hx : x ∈ flat Z σ A) (hy : y ∈ flat Z σ A) (F : Finset E) :
    ∃ z ∈ flat Z σ A, ∀ f ∈ F, σ z f = (σ x ∘ₛ σ y) f := by
  obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨x, h.mem_closure_cell hx hy F⟩
  exact ⟨z, hz.1, hz.2⟩

/-- A sign on the closure of a cell is zero or the sign of the cell. -/
theorem eq_zero_or_eq_of_mem_closure (hx : x ∈ flat Z σ A) (hx' : x ∈ closure (cell Z σ A F Y))
    (he : e ∈ F) : σ x e = 0 ∨ σ x e = Y e := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  have h1 : ∃ᶠ z in 𝓝[flat Z σ A] x, z ∈ cell Z σ A F Y := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.1 hx').mono fun z hz => ⟨hz, hz.1⟩
  obtain ⟨z, hz, hz'⟩ := (h1.and_eventually (h.eventually_eq hx h0)).exists
  exact hz'.symm.trans (hz.2 e he)

/-- **Elimination.** If `x` and `y` have opposite signs at `e` and the composition of their signs is
not zero on `F`, where `F` contains no element of the separation set, then there is a zero of `e`
with the signs of this composition on `F`. -/
theorem exists_elim (hx : x ∈ Z) (hy : y ∈ Z) (he : e ∈ sep (σ x) (σ y))
    (hF : ∀ f ∈ F, f ∉ sep (σ x) (σ y)) (h0 : ∃ f ∈ F, (σ x ∘ₛ σ y) f ≠ 0) :
    ∃ z ∈ Z, σ z e = 0 ∧ ∀ f ∈ F, σ z f = (σ x ∘ₛ σ y) f := by
  classical
  rw [← flat_empty (Z := Z) (σ := σ)] at hx hy
  obtain ⟨x', hx', h1⟩ := h.exists_comp hx hy (insert e F)
  obtain ⟨y', hy', h2⟩ := h.exists_comp hy hx (insert e F)
  have hxe : σ x' e = σ x e := (h1 e (by simp)).trans (comp_of_ne_zero he.1)
  have hye0 : σ y e ≠ 0 := fun h => he.1 (by rw [he.2, h, neg_zero])
  have hye : σ y' e = σ y e := (h2 e (by simp)).trans (comp_of_ne_zero hye0)
  by_contra hcon
  push Not at hcon
  have hxc : x' ∈ cell Z σ ∅ F (σ x ∘ₛ σ y) := ⟨hx', fun f hf => h1 f (by simp [hf])⟩
  have hyc : y' ∈ cell Z σ ∅ F (σ x ∘ₛ σ y) := ⟨hy', fun f hf => (h2 f (by simp [hf])).trans
    (comp_eq_comp_of_notMem_sep (hF f hf)).symm⟩
  have h3 := h.eq_of_forall_ne_zero h0 hxc hyc fun z hz hze => by
    obtain ⟨f, hf, hf'⟩ := hcon z hz.1.1 hze
    exact hf' (hz.2 f hf)
  rw [hxe, hye, he.2] at h3
  exact hye0 (SignType.neg_eq_self_iff.1 h3)

end IsArrangement

end TopComb.PseudosphereArrangements
