module

public import TopComb.PseudosphereArrangements.CellGluing
public import TopComb.PseudosphereArrangements.Representation
import TopComb.PseudosphereArrangements.Quadrant

/-!
# The cells of an arrangement of pseudospheres are balls

The closed cells of an arrangement `(Z, σ)` are balls whose boundary consists of the points with a
further zero (`IsArrangement.isBallPair_closedCell`), and the same holds for the complements of the
open cells (`IsArrangement.isBallPair_coCell`). Two arrangements in spheres of the same dimension
with the same sign vectors are related by a sign preserving homeomorphism
(`IsArrangement.exists_isSignHomeomorph`).

The proof is by induction on the number of pseudospheres that bound the cell. If the pseudosphere
`S` of `e` meets the cell `R` of the other elements, then the assumptions of the quadrant theorem
`nonempty_homeomorph_inter_of_isBallPair` for the spheres `∂R` and `S` hold by induction: the
pieces of `∂R` are compared with the corresponding pieces of an arrangement in the unit sphere that
comes from a polyhedral sphere.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector

variable {X E : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X} {σ : X → E → SignType}

omit [T2Space X] in
/-- Every arrangement in a sphere has the same sign vectors as an arrangement in the unit sphere
whose closed cells are balls. -/
theorem IsArrangement.exists_model [Finite E] {n : ℕ} (h : IsArrangement Z σ)
    (hZ : IsTopSphere n Z) :
    ∃ σ₀ : UnitSphere n → E → SignType, IsArrangement univ σ₀ ∧ HasBallCells univ σ₀ ∧
      ∀ W, (∃ x ∈ univ, σ₀ x = W) ↔ ∃ x ∈ Z, σ x = W := by
  obtain ⟨σ₀, h1, h2, h3⟩ := exists_isArrangement h.toOrientedMatroid (h.rank_le hZ)
  refine ⟨σ₀, h1, h2, fun W => ?_⟩
  simp only [mem_univ, true_and]
  rw [h3, h.mem_covectors_toOrientedMatroid]
  have hz : (∃ x ∈ Z, σ x = 0) ↔ (flat Z σ univ).Nonempty :=
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, fun e _ => congrFun h e⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, funext fun e => h e trivial⟩⟩
  have hr := h.flat_eq_empty_or hZ univ
  rw [OrientedMatroid.rk_univ] at hr
  constructor
  · rintro ⟨rfl | h4, h5⟩
    · rw [hz]
      rcases hr with ⟨-, h6⟩ | ⟨j, h6, -⟩
      · exact absurd rfl (h5 h6)
      · exact h6.nonempty
    · exact h4
  · refine fun h4 => ⟨Or.inr h4, fun h5 h6 => ?_⟩
    rw [h6, hz] at h4
    rcases hr with ⟨h7, -⟩ | ⟨j, -, h7⟩
    · exact h4.ne_empty h7
    · omega

omit [T2Space X] in
/-- The closed cells of sign vectors are balls if all closed cells are balls. -/
theorem HasBallCells.isBallPair [Finite E] (h : HasBallCells Z σ) {W : E → SignType} {j : ℕ}
    (hW : W ≠ 0) (hx : ∃ x ∈ Z, σ x = W) (hj : IsTopSphere j (flat Z σ {e | W e = 0})) :
    IsBallPair j {x ∈ Z | σ x ≤ₛ W} {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} := by
  have := Fintype.ofFinite E
  obtain ⟨x, hx, rfl⟩ := hx
  rw [← closedCell_support_eq, ← cellBoundary_support_eq]
  refine h.closedCell hj ?_ (fun f hf => by simpa using hf)
    ⟨x, ⟨hx, fun e he => he⟩, fun _ _ => rfl⟩
  obtain ⟨e, he⟩ := Function.ne_iff.1 hW
  exact ⟨e, by simpa using he⟩

/-- The induction hypothesis: closed cells that are bounded by fewer than `m` pseudospheres are
balls. -/
private def BallsBelow (Z : Set X) (σ : X → E → SignType) (m : ℕ) : Prop :=
  ∀ (A : Set E) (F : Finset E) (Y : E → SignType) (j : ℕ), F.card < m → IsTopSphere j (flat Z σ A) →
    F.Nonempty → (∀ f ∈ F, Y f ≠ 0) → (cell Z σ A F Y).Nonempty →
      IsBallPair j (closedCell Z σ A F Y) (cellBoundary Z σ A F Y)

omit [T2Space X] in
/-- The closed cells of sign vectors on a finite set `G` with small support. -/
private theorem BallsBelow.isBallPair {m : ℕ} (hm : BallsBelow Z σ m) (A : Set E) (G : Finset E)
    {W : G → SignType} {j : ℕ} (hWm : (Finset.univ.filter fun e => W e ≠ 0).card < m) (hW : W ≠ 0)
    (hx : ∃ x ∈ flat Z σ A, (fun e : G => σ x e) = W)
    (hj : IsTopSphere j (flat (flat Z σ A) (fun x (e : G) => σ x e) {e | W e = 0})) :
    IsBallPair j {x ∈ flat Z σ A | (fun e : G => σ x e) ≤ₛ W}
      {x ∈ flat Z σ A | (fun e : G => σ x e) ≤ₛ W ∧ (fun e : G => σ x e) ≠ W} := by
  classical
  let ψ : G ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let Y : E → SignType := Function.extend ψ W 0
  have hY : ∀ e : G, Y e = W e := fun e => ψ.injective.extend_apply W 0 e
  set B : Set E := A ∪ ψ '' {e | W e = 0}
  have hflat : flat (flat Z σ A) (fun x (e : G) => σ x e) {e | W e = 0} = flat Z σ B := by
    rw [← flat_flat]
    ext x
    simp [mem_flat, ψ]
  set F : Finset G := Finset.univ.filter fun e => W e ≠ 0
  have hcl : closedCell (flat Z σ A) (fun x (e : G) => σ x e) {e | W e = 0} F W =
      closedCell Z σ B (F.map ψ) Y := by
    ext x
    unfold closedCell
    rw [hflat]
    refine and_congr_right fun _ => ⟨fun h f hf => ?_, fun h f hf => ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hf
      exact (hY e).symm ▸ h e he
    · have := h f (Finset.mem_map_of_mem ψ hf)
      rwa [show Y (f : E) = W f from hY f] at this
  have hbd : cellBoundary (flat Z σ A) (fun x (e : G) => σ x e) {e | W e = 0} F W =
      cellBoundary Z σ B (F.map ψ) Y := by
    unfold cellBoundary
    rw [hcl]
    ext x
    refine and_congr_right fun _ => ⟨fun ⟨f, hf, h⟩ => ⟨_, Finset.mem_map_of_mem ψ hf, h⟩, ?_⟩
    rintro ⟨f, hf, h⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hf
    exact ⟨e, he, h⟩
  have h1 := closedCell_support_eq (Z := flat Z σ A) (σ := fun x (e : G) => σ x e) W
  have h2 := cellBoundary_support_eq (Z := flat Z σ A) (σ := fun x (e : G) => σ x e) W
  rw [← h1, ← h2, hcl, hbd]
  refine hm B (F.map ψ) Y j (by rwa [Finset.card_map]) (hflat ▸ hj) ?_ ?_ ?_
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hW
    exact Finset.Nonempty.map ⟨e, by simpa [F] using he⟩
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hf
    rw [show Y (ψ e) = W e from hY e]
    simpa [F] using he
  · obtain ⟨x, hx, hxW⟩ := hx
    refine ⟨x, ?_, fun f hf => ?_⟩
    · rw [← hflat]
      exact ⟨hx, fun e he => (congrFun hxW e).trans he⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hf
      rw [show Y (ψ e) = W e from hY e]
      exact congrFun hxW e

/-- Under the induction hypothesis the complements of the cells are balls. -/
private theorem BallsBelow.coCell {m : ℕ} (hm : BallsBelow Z σ m) (h : IsArrangement Z σ)
    {A : Set E} {F : Finset E} {Y : E → SignType} {j : ℕ} (hFm : F.card < m)
    (hj : IsTopSphere j (flat Z σ A))
    (hF : F.Nonempty) (hY : ∀ f ∈ F, Y f ≠ 0) (hne : (cell Z σ A F Y).Nonempty) :
    IsBallPair j (coCell Z σ A F Y) (cellBoundary Z σ A F Y) := by
  have h1 : IsArrangement (flat Z σ A) fun x (e : F) => σ x e := (h.restrict A).comp Subtype.val
  obtain ⟨σ₀, k1, k2, k3⟩ := h1.exists_model hj
  obtain ⟨f, hf⟩ := exists_isSignHomeomorph_of_isBallPair k1 h1
    ⟨(Homeomorph.Set.univ _).symm⟩ hj k3 (L := univ) (fun _ _ _ _ => trivial)
    (fun W _ i hW hx hi => k2.isBallPair hW hx hi)
    (fun W _ i hW hx hi => hm.isBallPair A F ((Finset.card_le_univ _).trans_lt (by simpa using hFm))
      hW hx hi)
  simp only [mem_univ, and_true] at hf
  have h2 : HasBallCells (flat Z σ A) fun x (e : F) => σ x e := hf.hasBallCells isCompact_univ k2
  have h3 : flat (flat Z σ A) (fun x (e : F) => σ x e) ∅ = flat Z σ A := flat_empty
  obtain ⟨x, hx, hxY⟩ := hne
  have h4 := h2.coCell (A := ∅) (F := Finset.univ) (Y := fun e => Y e) (j := j) (h3.symm ▸ hj)
    (by obtain ⟨f, hf⟩ := hF; exact ⟨⟨f, hf⟩, Finset.mem_univ _⟩) (fun f _ => hY f f.2)
    ⟨x, h3.symm ▸ hx, fun f _ => hxY f f.2⟩
  convert h4 using 1
  · ext z
    unfold PseudosphereArrangements.coCell
    rw [h3]
    exact and_congr_right fun _ => ⟨fun ⟨f, hf, hz⟩ => ⟨⟨f, hf⟩, Finset.mem_univ _, hz⟩,
      fun ⟨f, _, hz⟩ => ⟨f, f.2, hz⟩⟩
  · ext z
    unfold cellBoundary closedCell
    rw [h3]
    constructor
    · rintro ⟨⟨z1, z2⟩, f, hf, hz⟩
      exact ⟨⟨z1, fun f _ => z2 f f.2⟩, ⟨f, hf⟩, Finset.mem_univ _, hz⟩
    · rintro ⟨⟨z1, z2⟩, f, -, hz⟩
      exact ⟨⟨z1, fun f hf => z2 ⟨f, hf⟩ (Finset.mem_univ _)⟩, f, f.2, hz⟩

/-- Under the induction hypothesis a pseudosphere that meets a cell cuts its boundary into two
balls. -/
private theorem BallsBelow.side [DecidableEq E] {F : Finset E} (hm : BallsBelow Z σ F.card)
    (h : IsArrangement Z σ) {A : Set E} {Y : E → SignType} {k : ℕ} {e : E} (he : e ∈ F)
    {s : SignType} (hs : s ≠ 0) (hj : IsTopSphere (k + 1) (flat Z σ A)) (hF : (F.erase e).Nonempty)
    (hY : ∀ f ∈ F.erase e, Y f ≠ 0) (hx : ∃ x ∈ cell Z σ A (F.erase e) Y, σ x e = 0)
    (hy : ∃ x ∈ flat Z σ A, σ x e ≠ 0) :
    IsBallPair k {x ∈ cellBoundary Z σ A (F.erase e) Y | σ x e = 0 ∨ σ x e = s}
      {x ∈ cellBoundary Z σ A (F.erase e) Y | σ x e = 0} := by
  have h1 : IsArrangement (flat Z σ A) fun x (e : F) => σ x e := (h.restrict A).comp Subtype.val
  obtain ⟨σ₀, k1, k2, k3⟩ := h1.exists_model hj
  let e₀ : F := ⟨e, he⟩
  -- the sign vectors of the points of the boundary
  let L : Set (F → SignType) :=
    {W | (∀ f, f ≠ e₀ → W f = 0 ∨ W f = Y f) ∧ ∃ f, f ≠ e₀ ∧ W f = 0}
  have hL : ∀ V W, V ≤ₛ W → W ∈ L → V ∈ L := by
    rintro V W hVW ⟨h2, f, hf, h3⟩
    refine ⟨fun g hg => or_iff_not_imp_left.2 fun h0 => ?_, f, hf, ?_⟩
    · rw [hVW g h0]
      exact (h2 g hg).resolve_left (hVW g h0 ▸ h0)
    · by_contra h0
      exact h0 ((hVW f h0).trans h3)
  obtain ⟨f, hf⟩ := exists_isSignHomeomorph_of_isBallPair k1 h1
    ⟨(Homeomorph.Set.univ _).symm⟩ hj k3 hL
    (fun W _ i hW hx hi => k2.isBallPair hW hx hi)
    (fun W hWL i hW hx hi => hm.isBallPair A F (by
      obtain ⟨-, g, -, hg⟩ := hWL
      have h2 : (Finset.univ.filter fun e : F => W e ≠ 0) ⊂ Finset.univ :=
        Finset.filter_ssubset.2 ⟨g, Finset.mem_univ _, by simpa using hg⟩
      simpa using Finset.card_lt_card h2) hW hx hi)
  -- the pieces in the unit sphere
  let Y₀ : F → SignType := Function.update (fun e => Y e) e₀ s
  have hY₀ : ∀ f, f ≠ e₀ → Y₀ f = Y f := fun f hf => Function.update_of_ne hf _ _
  have hYe : Y₀ e₀ = s := Function.update_self _ _ _
  have hval : ∀ {f : F}, f ≠ e₀ → (f : E) ∈ F.erase e := fun {f} hf =>
    Finset.mem_erase.2 ⟨fun h => hf (Subtype.ext h), f.2⟩
  have hflat : flat (univ : Set (UnitSphere (k + 1))) σ₀ ∅ = univ := flat_empty
  obtain ⟨x, hx, hxe⟩ := hx
  obtain ⟨y, hy, hye⟩ := hy
  obtain ⟨x', -, hx'⟩ := (k3 fun e => σ x e).2 ⟨x, hx.1, rfl⟩
  obtain ⟨y', -, hy'⟩ := (k3 fun e => σ y e).2 ⟨y, hy, rfl⟩
  have h4 := k2.side (A := ∅) (F := Finset.univ.erase e₀) (Y := Y₀) (e := e₀) (j := k)
    (hflat.symm ▸ ⟨(Homeomorph.Set.univ _).symm⟩)
    (by
      obtain ⟨f, hf⟩ := hF
      exact ⟨⟨f, Finset.mem_of_mem_erase hf⟩, Finset.mem_erase.2
        ⟨fun h => (Finset.ne_of_mem_erase hf) (congrArg Subtype.val h), Finset.mem_univ _⟩⟩)
    (fun f hf => by
      have h5 := Finset.ne_of_mem_erase hf
      rw [hY₀ f h5]
      exact hY f (hval h5)) (hYe.symm ▸ hs)
    ⟨x', ⟨by rw [hflat]; trivial, fun f hf => by
      have h5 := Finset.ne_of_mem_erase hf
      rw [hY₀ f h5, hx']
      exact hx.2 f (hval h5)⟩, by rw [hx']; exact hxe⟩
    ⟨y', by rw [hflat]; trivial, by rw [hy']; exact hye⟩
  rw [hYe] at h4
  have hbd₀ : ∀ z, z ∈ cellBoundary univ σ₀ ∅ (Finset.univ.erase e₀) Y₀ ↔ σ₀ z ∈ L := by
    intro z
    unfold cellBoundary closedCell
    rw [hflat]
    constructor
    · rintro ⟨⟨-, z2⟩, g, hg, hz⟩
      exact ⟨fun f hf => hY₀ f hf ▸ z2 f (Finset.mem_erase.2 ⟨hf, Finset.mem_univ _⟩), g,
        Finset.ne_of_mem_erase hg, hz⟩
    · rintro ⟨z2, g, hg, hz⟩
      exact ⟨⟨trivial, fun f hf => (hY₀ f (Finset.ne_of_mem_erase hf)).symm ▸
        z2 f (Finset.ne_of_mem_erase hf)⟩, g, Finset.mem_erase.2 ⟨hg, Finset.mem_univ _⟩, hz⟩
  have hbd : ∀ z, z ∈ cellBoundary Z σ A (F.erase e) Y ↔
      z ∈ flat Z σ A ∧ (fun e : F => σ z e) ∈ L := by
    intro z
    constructor
    · rintro ⟨⟨z1, z2⟩, g, hg, hz⟩
      exact ⟨z1, fun f hf => z2 f (hval hf), ⟨g, Finset.mem_of_mem_erase hg⟩,
        fun h => Finset.ne_of_mem_erase hg (congrArg Subtype.val h), hz⟩
    · rintro ⟨z1, z2, g, hg, hz⟩
      exact ⟨⟨z1, fun f hf => z2 ⟨f, Finset.mem_of_mem_erase hf⟩ fun h =>
        Finset.ne_of_mem_erase hf (congrArg Subtype.val h)⟩, g, hval hg, hz⟩
  have hsep₀ : ∀ p : SignType → Prop,
      {z ∈ cellBoundary univ σ₀ ∅ (Finset.univ.erase e₀) Y₀ | p (σ₀ z e₀)} =
        {z ∈ {z ∈ univ | σ₀ z ∈ L} | (fun W : F → SignType => p (W e₀)) (σ₀ z)} := fun p => by
    ext z
    exact and_congr_left fun _ => (hbd₀ z).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have hsep : ∀ p : SignType → Prop, {z ∈ cellBoundary Z σ A (F.erase e) Y | p (σ z e)} =
      {z ∈ {z ∈ flat Z σ A | (fun e : F => σ z e) ∈ L} |
        (fun W : F → SignType => p (W e₀)) fun e : F => σ z e} := fun p => by
    ext z
    exact and_congr_left fun _ => hbd z
  rw [hsep₀ (· = 0), hsep₀ (fun a => a = 0 ∨ a = s)] at h4
  rw [hsep (· = 0), hsep (fun a => a = 0 ∨ a = s)]
  exact hf.isBallPair (P := fun W => W e₀ = 0 ∨ W e₀ = s) (Q := fun W => W e₀ = 0) h4

private theorem neg_ne_zero_aux : ∀ s : SignType, s ≠ 0 → -s ≠ 0 := by decide

private theorem or_aux : ∀ a s : SignType, s ≠ 0 →
    ((a = 0 ∨ a = s) ∨ a = 0 ∨ a = -s) ∧ (((a = 0 ∨ a = s) ∧ (a = 0 ∨ a = -s)) ↔ a = 0) := by
  decide

namespace IsArrangement

/-- **The closed cells are balls.** -/
theorem isBallPair_closedCell (h : IsArrangement Z σ) {A : Set E} {F : Finset E} {Y : E → SignType}
    {j : ℕ} (hj : IsTopSphere j (flat Z σ A)) (hF : F.Nonempty) (hY : ∀ f ∈ F, Y f ≠ 0)
    (hne : (cell Z σ A F Y).Nonempty) :
    IsBallPair j (closedCell Z σ A F Y) (cellBoundary Z σ A F Y) := by
  classical
  suffices key : ∀ m, BallsBelow Z σ m from
    key (F.card + 1) A F Y j (Nat.lt_succ_self _) hj hF hY hne
  intro m
  induction m with
  | zero => exact fun A F Y j h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro A F Y j hFm hj hF hY hne
    obtain ⟨e, he⟩ := hF
    have hm : BallsBelow Z σ F.card := fun A' F' Y' j' h' => ih A' F' Y' j' (by omega)
    obtain ⟨x, hx⟩ := hne
    have hcut : IsCut j (flat Z σ A) fun x => σ x e := by
      obtain ⟨i, hi⟩ := (h.cut A e ⟨x, hx.1⟩).resolve_left
        fun h' => hY e he ((hx.2 e he).symm.trans (h' x hx.1))
      obtain rfl := hi.isTopSphere.dim_eq hj
      exact hi
    have hlt : (F.erase e).card < F.card := Finset.card_erase_lt_of_mem he
    have hY' : ∀ f ∈ F.erase e, Y f ≠ 0 := fun f hf => hY f (Finset.mem_of_mem_erase hf)
    have hx' : x ∈ cell Z σ A (F.erase e) Y :=
      ⟨hx.1, fun f hf => hx.2 f (Finset.mem_of_mem_erase hf)⟩
    rcases (F.erase e).eq_empty_or_nonempty with hF' | hF'
    · -- one pseudosphere
      have hFe : F = {e} := by
        rw [← Finset.insert_erase he, hF', insert_empty_eq]
      have h1 := hcut.isBallPair (hY e he)
      convert h1 using 1
      · ext z
        simp [closedCell, hFe]
      · ext z
        simp only [cellBoundary, closedCell, hFe, Finset.mem_singleton, forall_eq, exists_eq_left,
          mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
    by_cases h0 : ∃ z ∈ cell Z σ A (F.erase e) Y, σ z e = 0
    · -- the pseudosphere of `e` meets the cell of the other elements
      obtain ⟨z, hz, hze⟩ := h0
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_succ_of_ne_zero fun hj0 => by
        subst hj0
        exact hcut.zeros_eq_empty.subset ⟨hz.1, hze⟩
      have hTs : IsTopSphere k (flat Z σ (insert e A)) := by
        rw [flat_insert]
        exact hcut.isTopSphere_zeros
      have hzc : (cell Z σ (insert e A) (F.erase e) Y).Nonempty :=
        ⟨z, by rw [flat_insert]; exact ⟨hz.1, hze⟩, hz.2⟩
      have r1 := hm A (F.erase e) Y (k + 1) hlt hj hF' hY' ⟨x, hx'⟩
      have r2 := hm.coCell h hlt hj hF' hY' ⟨x, hx'⟩
      have r3 := hm (insert e A) (F.erase e) Y k hlt hTs hF' hY' hzc
      have r4 := hm.coCell h hlt hTs hF' hY' hzc
      have hye : ∃ w ∈ flat Z σ A, σ w e ≠ 0 := ⟨x, hx.1, by rw [hx.2 e he]; exact hY e he⟩
      have r5 := hm.side h he (hY e he) hj hF' hY' ⟨z, hz, hze⟩ hye
      have r6 := hm.side h he (neg_ne_zero_aux _ (hY e he)) hj hF' hY' ⟨z, hz, hze⟩ hye
      have t1 := hcut.isBallPair (hY e he)
      have t2 := hcut.isBallPair (neg_ne_zero_aux _ (hY e he))
      set S := cellBoundary Z σ A (F.erase e) Y
      set T := {w ∈ flat Z σ A | σ w e = 0}
      set S₁ := closedCell Z σ A (F.erase e) Y
      set S₂ := PseudosphereArrangements.coCell Z σ A (F.erase e) Y
      set T₁ := {w ∈ flat Z σ A | σ w e = 0 ∨ σ w e = Y e}
      set T₂ := {w ∈ flat Z σ A | σ w e = 0 ∨ σ w e = -Y e}
      have hSs : S ⊆ flat Z σ A := fun w hw => hw.1.1
      have hS₂ : S₂ = (flat Z σ A \ S₁) ∪ S := coCell_eq hY'
      have e1 : S₁ ∩ S₂ = S := by
        rw [hS₂]
        ext w
        exact ⟨fun hw => hw.2.resolve_left fun h' => h'.2 hw.1, fun hw => ⟨hw.1, Or.inr hw⟩⟩
      have e2 : T₁ ∩ T₂ = T := by
        ext w
        exact ⟨fun hw => ⟨hw.1.1, (or_aux _ _ (hY e he)).2.1 ⟨hw.1.2, hw.2.2⟩⟩,
          fun hw => ⟨⟨hw.1, Or.inl hw.2⟩, hw.1, Or.inl hw.2⟩⟩
      have e3 : S₁ ∪ S₂ = T₁ ∪ T₂ := by
        have k1 : S₁ ∪ S₂ = flat Z σ A := by
          rw [hS₂]
          ext w
          constructor
          · rintro (hw | hw | hw)
            exacts [hw.1, hw.1, hSs hw]
          · intro hw
            by_cases h' : w ∈ S₁
            exacts [Or.inl h', Or.inr (Or.inl ⟨hw, h'⟩)]
        have k2 : T₁ ∪ T₂ = flat Z σ A := by
          ext w
          constructor
          · rintro (hw | hw) <;> exact hw.1
          · exact fun hw => (or_aux (σ w e) _ (hY e he)).1.imp (fun h' => ⟨hw, h'⟩)
              fun h' => ⟨hw, h'⟩
        rw [k1, k2]
      have e4 : S ∩ T = {w ∈ S | σ w e = 0} := by
        ext w
        exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hSs hw.1, hw.2⟩⟩
      have e5 : S ∩ T₁ = {w ∈ S | σ w e = 0 ∨ σ w e = Y e} := by
        ext w
        exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hSs hw.1, hw.2⟩⟩
      have e6 : S ∩ T₂ = {w ∈ S | σ w e = 0 ∨ σ w e = -Y e} := by
        ext w
        exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hSs hw.1, hw.2⟩⟩
      have e7 : T ∩ S₁ = closedCell Z σ (insert e A) (F.erase e) Y := by
        unfold closedCell
        rw [flat_insert]
        ext w
        exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hw.1.1, hw.2⟩⟩
      have e8 : T ∩ S₂ = PseudosphereArrangements.coCell Z σ (insert e A) (F.erase e) Y := by
        unfold PseudosphereArrangements.coCell
        rw [flat_insert]
        ext w
        exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hw.1.1, hw.2⟩⟩
      have e9 : S ∩ T = cellBoundary Z σ (insert e A) (F.erase e) Y := by
        unfold cellBoundary
        rw [← e7]
        ext w
        exact ⟨fun hw => ⟨⟨hw.2, hw.1.1⟩, hw.1.2⟩, fun hw => ⟨⟨hw.1.2, hw.2⟩, hw.1.1⟩⟩
      rw [← e4] at r5 r6
      rw [← e5] at r5
      rw [← e6] at r6
      rw [← e7, ← e9] at r3
      rw [← e8, ← e9] at r4
      obtain ⟨φ⟩ := nonempty_homeomorph_inter_of_isBallPair r1 r2 e1 t1 t2 e2 e3 r5 r6 r3 r4
      have e10 : S₁ ∩ T₁ = closedCell Z σ A F Y := by
        ext w
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1.1, fun f hf => ?_⟩
          by_cases hfe : f = e
          · exact hfe ▸ h2.2
          · exact h1.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
        · exact fun hw => ⟨⟨hw.1, fun f hf => hw.2 f (Finset.mem_of_mem_erase hf)⟩, hw.1, hw.2 e he⟩
      rw [e10] at φ
      rw [← h.closedCell_inter_closure hY ⟨x, hx⟩]
      exact isBallPair_of_homeomorph hj closedCell_subset φ
    · -- the pseudosphere of `e` is not needed
      push Not at h0
      have h1 : cell Z σ A F Y = cell Z σ A (F.erase e) Y := by
        ext w
        refine ⟨fun hw => ⟨hw.1, fun f hf => hw.2 f (Finset.mem_of_mem_erase hf)⟩, fun hw =>
          ⟨hw.1, fun f hf => ?_⟩⟩
        by_cases hfe : f = e
        · subst hfe
          obtain ⟨g, hg⟩ := hF'
          rw [← hx.2 f hf]
          exact h.eq_of_forall_ne_zero ⟨g, hg, hY' g hg⟩ hw hx' h0
        · exact hw.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
      have h2 : closedCell Z σ A F Y = closedCell Z σ A (F.erase e) Y := by
        rw [← h.closure_cell ⟨x, hx⟩, h1, h.closure_cell ⟨x, hx'⟩]
      have h3 := hm A (F.erase e) Y j hlt hj hF' hY' ⟨x, hx'⟩
      rwa [← h.closedCell_inter_closure hY' ⟨x, hx'⟩, ← h2,
        h.closedCell_inter_closure hY ⟨x, hx⟩] at h3

/-- **The complements of the open cells are balls.** -/
theorem isBallPair_coCell (h : IsArrangement Z σ) {A : Set E} {F : Finset E} {Y : E → SignType}
    {j : ℕ} (hj : IsTopSphere j (flat Z σ A)) (hF : F.Nonempty) (hY : ∀ f ∈ F, Y f ≠ 0)
    (hne : (cell Z σ A F Y).Nonempty) :
    IsBallPair j (coCell Z σ A F Y) (cellBoundary Z σ A F Y) :=
  BallsBelow.coCell (m := F.card + 1)
    (fun _ _ _ _ _ h1 h2 h3 h4 => h.isBallPair_closedCell h1 h2 h3 h4)
    h (Nat.lt_succ_self _) hj hF hY hne

/-- The closed cell of a sign vector is a ball. -/
theorem isBallPair_of_sign [Finite E] (h : IsArrangement Z σ) {W : E → SignType} {j : ℕ}
    (hW : W ≠ 0) (hx : ∃ x ∈ Z, σ x = W) (hj : IsTopSphere j (flat Z σ {e | W e = 0})) :
    IsBallPair j {x ∈ Z | σ x ≤ₛ W} {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} := by
  have := Fintype.ofFinite E
  obtain ⟨x, hx, rfl⟩ := hx
  rw [← closedCell_support_eq, ← cellBoundary_support_eq]
  refine h.isBallPair_closedCell hj ?_ (fun f hf => by simpa using hf)
    ⟨x, ⟨hx, fun e he => he⟩, fun _ _ => rfl⟩
  obtain ⟨e, he⟩ := Function.ne_iff.1 hW
  exact ⟨e, by simpa using he⟩

/-- **Uniqueness.** Two arrangements in spheres of the same dimension with the same sign vectors are
related by a sign preserving homeomorphism. -/
theorem exists_isSignHomeomorph [Finite E] {X' : Type*} [TopologicalSpace X'] [T2Space X']
    {Z' : Set X'} {σ' : X' → E → SignType} {n : ℕ} (h : IsArrangement Z σ)
    (h' : IsArrangement Z' σ') (hZ : IsTopSphere n Z) (hZ' : IsTopSphere n Z')
    (hσ : ∀ W, (∃ x ∈ Z, σ x = W) ↔ ∃ x ∈ Z', σ' x = W) :
    ∃ f, IsSignHomeomorph Z σ Z' σ' f := by
  obtain ⟨f, hf⟩ := exists_isSignHomeomorph_of_isBallPair h h' hZ hZ' hσ (L := univ)
    (fun _ _ _ _ => trivial) (fun W _ i hW hx hi => h.isBallPair_of_sign hW hx hi)
    (fun W _ i hW hx hi => h'.isBallPair_of_sign hW hx hi)
  simp only [mem_univ, and_true] at hf
  exact ⟨f, hf⟩

end IsArrangement

end TopComb.PseudosphereArrangements
