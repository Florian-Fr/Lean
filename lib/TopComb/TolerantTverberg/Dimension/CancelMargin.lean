module

public import TopComb.TolerantTverberg.Dimension.Interfaces
public import TopComb.DiffCochain.Final
public import TopComb.DiffCochain.Margin
public import TopComb.PL.Moves
public import TopComb.PLTop.Margin

/-!
# Maps close to a map in general position

Three facts about a map `f` in general position, used in the proof of Lemma B.7.

* `exists_interNum_eq_of_close`: a map in general position that is close to `f` has the same
  `r`-intersection numbers. The straight homotopy between the two maps has no `r`-fold points on
  cells of codimension one, so the difference cochain is `0`.
* `exists_core_of_close`: all approximate `r`-fold points of `f` on balanced tuples lie in the cores
  of the faces, for some `κ > 0`.
* `exists_le_height`: a half-space map has positive distance from `H` on the cores.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s d : ℕ}

/-- Maps in general position that are close to `f` have the same `r`-intersection numbers as `f`. -/
theorem exists_interNum_eq_of_close {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hdd : ∀ i, dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) :
    ∃ η > 0, ∀ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g →
      (∀ p ∈ K.space, ‖g p - f p‖ < η) →
      ∀ σ, IsCell K dd ((r - 1) * d) σ → interNum g σ = interNum f σ := by
  obtain ⟨m, hm, hmargin⟩ := hf.exists_margin
  refine ⟨m, hm, fun g hg hgf σ hσ => ?_⟩
  let H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ := fun t p => f p + t • (g p - f p)
  have hH : IsHomotopyOn K H f g := by
    refine ⟨?_, fun p _ => by simp [H], fun p _ => by simp [H]⟩
    have h1 : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => f q.2) (Set.Icc 0 1 ×ˢ K.space) :=
      hf.2.1.comp continuous_snd.continuousOn fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × (Fin (N + 1) → ℝ) => g q.2) (Set.Icc 0 1 ×ˢ K.space) :=
      hg.2.1.comp continuous_snd.continuousOn fun q hq => hq.2
    exact h1.add (continuous_fst.continuousOn.smul (h2.sub h1))
  -- the homotopy has no `r`-fold points on cells of positive codimension
  have hempty : ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d → homInterPts H τ = ∅ := by
    intro τ hτ hdim
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have h0 : interPts (H t) τ = ∅ := by
      refine interPts_eq_empty_of_dist_lt hτ.1 (hmargin τ hτ hdim) fun p hp => ?_
      rw [dist_eq_norm, show H t p - f p = t • (g p - f p) from add_sub_cancel_left _ _,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hgf p hp)
    exact Set.eq_empty_iff_forall_notMem.1 h0 x hx
  have hpos : 1 ≤ (r - 1) * d := Nat.mul_pos (by omega) (by omega)
  obtain ⟨κ, -, h⟩ := exists_difference_cochain r d dd hr hd hdd hsum N K
  obtain ⟨c, hc, -, hcross, hphi⟩ := h f g H hf hg hH fun τ hτ hdim => hempty τ hτ (by omega)
  have hc0 : c = 0 := by
    funext τ
    by_cases hτ : IsCell K dd ((r - 1) * d - 1) τ
    · have h0 := hempty τ hτ.1 (by rw [hτ.2]; omega)
      rw [hcross τ hτ (by rw [h0]; exact Set.finite_empty) (by simp [h0])]
      simp [h0]
    · exact hc τ hτ
  have := congrFun hphi σ
  simpa [phi, hσ, hc0, cobdry_zero] using this

/-- A balanced tuple is a cell of dimension `(r - 1) d` if `r s = (r - 1) d`. -/
theorem IsTuple.isCell {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A)
    (hrs : r * s = (r - 1) * d) :
    IsCell (skelCard N (s + 1)) (fun _ : Fin r => s) ((r - 1) * d) A :=
  IsExactCell.isCell (dd := fun _ : Fin r => s)
    ⟨fun i => ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩, fun _ _ h => hA.2 h, hA.1⟩
    (by simpa using hrs)

/-- The points of a face whose coordinates on the face are greater than `κ ≥ 0` form the core. -/
theorem mem_core_of_mem_face {κ : ℝ} (hκ : 0 ≤ κ) {A : Finset (Fin (N + 1))}
    {p : Fin (N + 1) → ℝ} (hp : p ∈ TopComb.face A) (h : ∀ v ∈ A, κ < p v) : p ∈ core κ A :=
  ⟨⟨hp.1, hp.2.antisymm fun v hv => mem_supp.2 (hκ.trans_lt (h v hv)).ne'⟩, h⟩

theorem core_subset_face {κ : ℝ} {A : Finset (Fin (N + 1))} : core κ A ⊆ TopComb.face A :=
  fun _ hp => ⟨hp.1.1, hp.1.2.le⟩

/-- For a map in general position there is `κ > 0` such that all `r`-fold points on balanced tuples
have coordinates greater than `κ`. -/
theorem exists_lt_coord (hrs : r * s = (r - 1) * d) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f) :
    ∃ κ > 0, ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      ∀ x ∈ interPts f A, ∀ i, ∀ v ∈ A i, κ < x i v := by
  refine DiffCochain.exists_pos_forall (fun (A : Fin r → Finset (Fin (N + 1))) κ =>
    IsTuple (s + 1) A → ∀ x ∈ interPts f A, ∀ i, ∀ v ∈ A i, κ < x i v)
    (fun A κ κ' _ hle h hA x hx i v hv => hle.trans_lt (h hA x hx i v hv)) fun A => ?_
  by_cases hA : IsTuple (s + 1) A
  swap
  · exact ⟨1, one_pos, fun h => absurd h hA⟩
  have hcell := hA.isCell hrs
  have : Fintype (interPts f A) := (hf.finite hcell).fintype
  obtain ⟨κ, hκ, h⟩ := DiffCochain.exists_pos_forall
    (fun (q : interPts f A × Fin r × Fin (N + 1)) κ => q.2.2 ∈ A q.2.1 →
      κ < (q.1 : Fin r → Fin (N + 1) → ℝ) q.2.1 q.2.2)
    (fun q κ κ' _ hle h hq => hle.trans_lt (h hq)) fun ⟨⟨x, hx⟩, i, v⟩ => by
      by_cases hv : v ∈ A i
      · have hop := (((hf.2.2.2 A hcell).2 x hx).1 i).1
        have h0 : 0 < x i v := lt_of_le_of_ne (hop.1.1 v)
          (Ne.symm (mem_supp.1 (hop.2.symm ▸ hv)))
        exact ⟨x i v / 2, half_pos h0, fun _ => half_lt_self h0⟩
      · exact ⟨1, one_pos, fun h => absurd h hv⟩
  exact ⟨κ, hκ, fun _ x hx i v hv => h ⟨⟨x, hx⟩, i, v⟩ hv⟩

/-- Let `f` be continuous on the `s`-skeleton and `A` balanced. Suppose that the coordinate `v` of
the `i`-th entry is greater than `κ` for all `r`-fold points on `A`. Then the tuples `x` with
`x i v ≤ κ` are at a positive distance from being `r`-fold points. -/
theorem exists_le_norm_of_coord_le {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (skelCard N (s + 1)).space) {κ : ℝ}
    {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) {i : Fin r} {v : Fin (N + 1)}
    (h : ∀ x ∈ interPts f A, κ < x i v) :
    ∃ η > 0, ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A i)) → x i v ≤ κ →
      η ≤ ‖fun ij : Fin r × Fin r => f (x ij.1) - f (x ij.2)‖ := by
  let C : Set (Fin r → Fin (N + 1) → ℝ) :=
    (Set.univ.pi fun i => TopComb.face (A i)) ∩ {x | x i v ≤ κ}
  have hC : IsCompact C := (isCompact_univ_pi fun i => isCompact_closedFace (A i)).inter_right
    (isClosed_le ((continuous_apply v).comp (continuous_apply i)) continuous_const)
  have hfi : ∀ j, ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => f (x j)) C := fun j =>
    hf.comp (continuous_apply j).continuousOn fun x hx =>
      face_subset_space (mem_faces_skelCard.2 ⟨card_pos.1 (by rw [hA.1 j]; omega), (hA.1 j).le⟩)
        (hx.1 j (Set.mem_univ j))
  obtain ⟨η, hη, h'⟩ := DiffCochain.exists_pos_le_norm hC
    (F := fun x => fun ij : Fin r × Fin r => f (x ij.1) - f (x ij.2))
    (continuousOn_pi.2 fun ij => (hfi ij.1).sub (hfi ij.2)) fun x hx h0 => by
      have hx' : x ∈ interPts f A := ⟨fun j => hx.1 j (Set.mem_univ j), fun j l =>
        sub_eq_zero.1 (congrFun (norm_eq_zero.1 h0) (j, l))⟩
      exact absurd (h x hx') (not_lt.2 hx.2)
  exact ⟨η, hη, fun x hx hxv => h' x ⟨fun j _ => hx j, hxv⟩⟩

/-- For a map in general position there is `κ > 0` such that all approximate `r`-fold points on
balanced tuples lie in the cores of the faces. -/
theorem exists_core_of_close (hrs : r * s = (r - 1) * d)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f) :
    ∃ κ > 0, ∃ η > 0, ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A i)) →
        (∀ i j, ‖f (x i) - f (x j)‖ < η) → ∀ i, x i ∈ core κ (A i) := by
  obtain ⟨κ, hκ, hκf⟩ := exists_lt_coord hrs hf
  obtain ⟨η, hη, h⟩ := DiffCochain.exists_pos_forall
    (fun (q : (Fin r → Finset (Fin (N + 1))) × Fin r × Fin (N + 1)) η => IsTuple (s + 1) q.1 →
      q.2.2 ∈ q.1 q.2.1 → ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (q.1 i)) →
        x q.2.1 q.2.2 ≤ κ → η ≤ ‖fun ij : Fin r × Fin r => f (x ij.1) - f (x ij.2)‖)
    (fun q η η' _ hle h h1 h2 x hx h3 => hle.trans (h h1 h2 x hx h3)) fun ⟨A, i, v⟩ => by
      by_cases hAv : IsTuple (s + 1) A ∧ v ∈ A i
      · obtain ⟨η, hη, h⟩ := exists_le_norm_of_coord_le hf.2.1 hAv.1
          fun x hx => hκf A hAv.1 x hx i v hAv.2
        exact ⟨η, hη, fun _ _ => h⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hAv⟩
  refine ⟨κ, hκ, η, hη, fun A hA x hx hxf i => mem_core_of_mem_face hκ.le (hx i) fun v hv => ?_⟩
  by_contra! hle
  have h1 : η ≤ ‖fun ij : Fin r × Fin r => f (x ij.1) - f (x ij.2)‖ := h ⟨A, i, v⟩ hA hv x hx hle
  have h2 : ‖fun ij : Fin r × Fin r => f (x ij.1) - f (x ij.2)‖ < η :=
    (pi_norm_lt_iff hη).2 fun ij => hxf ij.1 ij.2
  exact absurd h2 (not_lt.2 h1)

/-- A half-space map has positive distance from `H` on the cores of the `s`-faces. -/
theorem exists_le_height {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hf : IsHalfSpaceMap r s (skelCard N (s + 1)) f) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ A : Finset (Fin (N + 1)), #A = s + 1 → ∀ p ∈ core κ A, δ ≤ f p (Fin.last e) := by
  refine DiffCochain.exists_pos_forall (fun (A : Finset (Fin (N + 1))) δ => #A = s + 1 →
    ∀ p ∈ core κ A, δ ≤ f p (Fin.last e))
    (fun A δ δ' _ hle h hA p hp => hle.trans (h hA p hp)) fun A => ?_
  by_cases hA : #A = s + 1
  swap
  · exact ⟨1, one_pos, fun h => absurd h hA⟩
  let C : Set (Fin (N + 1) → ℝ) := TopComb.face A ∩ ⋂ v ∈ A, {p | κ ≤ p v}
  have hC : IsCompact C := (isCompact_closedFace A).inter_right
    (isClosed_biInter fun v _ => isClosed_le continuous_const (continuous_apply v))
  have hCK : ∀ p ∈ C, p ∈ (skelCard N (s + 1)).space := fun p hp =>
    face_subset_space (mem_faces_skelCard.2 ⟨card_pos.1 (by omega), hA.le⟩) hp.1
  have hpos : ∀ p ∈ C, 0 < f p (Fin.last e) := fun p hp => by
    refine hf.height_pos p (hCK p hp) ?_
    have : A ⊆ supp p := fun v hv =>
      mem_supp.2 (hκ.trans_le (Set.mem_iInter₂.1 hp.2 v hv)).ne'
    have := card_le_card this
    omega
  obtain ⟨δ, hδ, h⟩ := DiffCochain.exists_pos_le_norm hC (F := fun p => f p (Fin.last e))
    ((continuous_apply _).comp_continuousOn (hf.continuousOn.mono hCK))
    fun p hp => norm_ne_zero_iff.2 (hpos p hp).ne'
  refine ⟨δ, hδ, fun _ p hp => ?_⟩
  have hpC : p ∈ C := ⟨core_subset_face hp, Set.mem_iInter₂.2 fun v hv => (hp.2 v hv).le⟩
  have := h p hpC
  rwa [Real.norm_of_nonneg (hpos p hpC).le] at this

end TopComb.TolerantTverberg.Dimension
