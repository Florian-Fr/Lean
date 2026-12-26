module

public import TopComb.FixedSetClosing.HandleAttachment
public import TopComb.FiniteOrder.RemovingPoints

@[expose] public section

/-!
# Cylindrical ends of a manifold with a one-handle

Let `N` be a manifold with a cylindrical end `c : ℝ × S → N` and let `S'` be obtained from `S` by
the connected sum along two disjoint charts `ψ_b : ℝᵈ → S`. If a one-handle is attached to `N` along
the cylinders `(h, v) ↦ c(h, ψ_b(v))`, then the manifold has a cylindrical end over `S'`.

* `TopComb.FixedSetClosing.IsCylinderEnd`: cylindrical ends;
* `TopComb.FixedSetClosing.IsSurgery`: the space `S'` is the connected sum along two charts of `S`;
* `TopComb.FixedSetClosing.IsCylinderEnd.isCylinderPair`: the two cylinders in `N`;
* `TopComb.FixedSetClosing.IsCylinderEnd.exists_isCylinderEnd`: the end over `S'`.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.SphereInvolution (inversion)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N S S' Y : Type} [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] [TopologicalSpace S'] [ChartedSpace (Euc d) S']
  [TopologicalSpace Y] [ChartedSpace E Y]

variable (d E) in
/-- **A cylindrical end** `c : ℝ × S → N`. The function `H` is the coordinate `t` of the points
`c(t, a)` for `t ≥ -3`, and `H = -3` at all other points. The sets `{H ≤ r}` are compact. -/
structure IsCylinderEnd (c : ℝ × S → N) (H : N → ℝ) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) ∞ c
  injective : Injective c
  continuous : Continuous H
  height_apply : ∀ q, H (c q) = max q.1 (-3)
  exists_of_lt : ∀ x, -3 < H x → ∃ q, c q = x
  isCompact : ∀ r, IsCompact {x | H x ≤ r}

/-- **The connected sum along two disjoint charts** `ψ_b : ℝᵈ → S`: the map `j` identifies
`S'` with the union of `S ∖ {ψ_0(0), ψ_1(0)}`, in which `ψ_b(v)` and `ψ_{1-b}(inversion v)` are
identified. -/
structure IsSurgery (ψ : Bool → Euc d → S) (j : S → S') : Prop where
  isLocalDiffeomorph : ∀ b, IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (ψ b)
  injective : ∀ b, Injective (ψ b)
  eq_of_eq : ∀ b b' v w, ψ b v = ψ b' w → b = b'
  isLocalDiffeomorphAt : ∀ a, (∀ b, a ≠ ψ b 0) → IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ j a
  glue : ∀ b v, v ≠ 0 → j (ψ b v) = j (ψ (!b) (inversion d v))
  exists_of_eq : ∀ a a', (∀ b, a ≠ ψ b 0) → (∀ b, a' ≠ ψ b 0) → j a = j a' →
    a = a' ∨ ∃ b v, v ≠ 0 ∧ a = ψ b v ∧ a' = ψ (!b) (inversion d v)
  exists_eq : ∀ z, ∃ a, (∀ b, a ≠ ψ b 0) ∧ j a = z

/-- The two cylinders in an end. -/
def cylinder (c : ℝ × S → N) (ψ : Bool → Euc d → S) (b : Bool) (q : ℝ × Euc d) : N :=
  c (q.1, ψ b q.2)

variable {c : ℝ × S → N} {H : N → ℝ} {ψ : Bool → Euc d → S} {j : S → S'}

namespace IsCylinderEnd

variable (hc : IsCylinderEnd d E c H) (hψ : IsSurgery ψ j)

include hc

theorem isOpenEmbedding : IsOpenEmbedding c :=
  hc.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hc.injective

theorem height_of_le {q : ℝ × S} (hq : -3 ≤ q.1) : H (c q) = q.1 :=
  (hc.height_apply q).trans (max_eq_left hq)

/-- Closed subsets of a cylinder that are bounded in the direction of `ℝᵈ`. -/
theorem isClosed_image_cylinder [T2Space N] (hψc : ∀ b, Continuous (ψ b)) (b : Bool)
    {C : Set (ℝ × Euc d)} (hC : IsClosed C) (h₁ : ∀ q ∈ C, -2 ≤ q.1) {R : ℝ → ℝ} (hR : Monotone R)
    (h₂ : ∀ q ∈ C, ‖q.2‖ ≤ R q.1) : IsClosed (cylinder c ψ b '' C) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have h3 : -2 ≤ H x := by
    have h4 : cylinder c ψ b '' C ⊆ {x | -2 ≤ H x} := by
      rintro _ ⟨q, hq, rfl⟩
      exact (h₁ q hq).trans (hc.height_of_le (q := (q.1, ψ b q.2)) (by linarith [h₁ q hq])).ge
    exact closure_minimal h4 (isClosed_le continuous_const hc.continuous) hx
  let C' : Set (ℝ × Euc d) := C ∩ (Icc (H x - 1) (H x + 1) ×ˢ Metric.closedBall 0 (R (H x + 1)))
  have h5 : IsCompact C' := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_left hC
  have h6 : IsClosed (cylinder c ψ b '' C') := (h5.image (hc.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk ((hψc b).comp continuous_snd)))).isClosed
  have h7 : x ∈ closure (cylinder c ψ b '' C') := by
    refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
    have h8 : {y | H y ∈ Icc (H x - 1) (H x + 1)} ∈ 𝓝 x := hc.continuous.continuousAt.eventually
      (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))
    obtain ⟨_, ⟨hy, hy'⟩, q, hq, rfl⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem hU h8)
    have h9 : H (cylinder c ψ b q) = q.1 := hc.height_of_le (by linarith [h₁ q hq])
    rw [mem_ofPred_eq, h9] at hy'
    exact ⟨_, hy, q, ⟨hq, hy', mem_closedBall_zero_iff.2 ((h₂ q hq).trans (hR hy'.2))⟩, rfl⟩
  exact image_mono inter_subset_left (h6.closure_subset h7)

/-- **The two cylinders in an end.** -/
theorem isCylinderPair [T2Space N] (hψ : IsSurgery ψ j) : IsCylinderPair E (cylinder c ψ) where
  isLocalDiffeomorph b := by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × Euc d) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
        (Prod.map (id : ℝ → ℝ) (ψ b)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).prodMap (hψ.isLocalDiffeomorph b)
    exact fun q ↦ (h1 q).comp (hg := hc.isLocalDiffeomorph _)
  injective b p q h := by
    have h1 := hc.injective h
    exact Prod.ext (congrArg (fun q : ℝ × S ↦ q.1) h1)
      (hψ.injective b (congrArg (fun q : ℝ × S ↦ q.2) h1))
  eq_of_eq b b' p q h := hψ.eq_of_eq _ _ _ _ (congrArg Prod.snd (hc.injective h))
  isClosed b := by
    refine hc.isClosed_image_cylinder (fun b ↦ (hψ.isLocalDiffeomorph b).contMDiff.continuous) b
      (isClosed_le continuous_gauge continuous_const) (fun q hq ↦ ?_) (R := fun h ↦ 8 * (1 + h))
      (fun a b h ↦ by dsimp only; linarith) fun q hq ↦ ?_
    · have : -q.1 ≤ 0 := (le_max_left _ _).trans hq
      linarith
    · have : ‖q.2‖ - 8 * (1 + q.1) ≤ 0 := (le_max_right _ _).trans hq
      linarith

end IsCylinderEnd

/-! ### The end of the union -/

section Union

variable (e : E ≃L[ℝ] ℝ × Euc d) {s₁ : N → Y} {s₂ : E → Y}

/-- The height `h = ‖y‖² - x²` on the handle. -/
def handleHeight (p : E) : ℝ := ‖(e p).2‖ ^ 2 - (e p).1 ^ 2

theorem continuous_handleHeight : Continuous (handleHeight e) := by
  unfold handleHeight
  fun_prop

variable {e}

theorem snd_ne_zero_of_pos {p : E} (hp : 0 < handleHeight e p) : (e p).2 ≠ 0 := fun h ↦ by
  rw [handleHeight, h, norm_zero, zero_pow two_ne_zero, zero_sub] at hp
  linarith [sq_nonneg (e p).1]

/-- Every point of the cylinder with `h > 0` and `v ≠ 0` belongs to the handle. -/
theorem exists_handleCoord_eq (b : Bool) {h : ℝ} (hh : 0 < h) {v : Euc d} (hv : v ≠ 0) :
    ∃ p : E, handleHeight e p = h ∧ handleCoord b (e p) = (h, v) := by
  obtain ⟨p, -, hp⟩ := exists_handleMap_of_pos hh hv
  refine ⟨e.symm (side b p), ?_, ?_⟩
  · rw [handleHeight, ← fst_handleCoord b, e.apply_symm_apply, handleCoord, side_side, hp]
  · rw [e.apply_symm_apply, handleCoord, side_side, hp]

theorem eq_of_handleCoord_eq {b : Bool} {p p' : E} (hp : 0 < handleHeight e p)
    (h : handleCoord b (e p) = handleCoord b (e p')) : p = p' := by
  have h1 : handleHeight e p = handleHeight e p' := by
    rw [handleHeight, handleHeight, ← fst_handleCoord b, ← fst_handleCoord b, h]
  exact e.injective (injOn_handleCoord b (mem_sidePart_of_pos b (sub_pos.1 hp))
    (mem_sidePart_of_pos b (sub_pos.1 (h1 ▸ hp : 0 < handleHeight e p'))) h)

/-- A point of the handle with `h > 0` whose coordinates satisfy `G > 0` belongs to that side. -/
theorem mem_overlap_of_gauge {b : Bool} {p : E} (hp : 0 < handleHeight e p)
    (hg : 0 < gauge (handleCoord b (e p))) : p ∈ overlap e ∧ (side b (e p)).1 < 0 := by
  obtain ⟨p', hp', h⟩ := exists_handleMap_of_gauge hg
  have h1 : handleCoord b (e (e.symm (side b p'))) = handleCoord b (e p) := by
    rw [e.apply_symm_apply, handleCoord, side_side, h]
  have h2 := eq_of_handleCoord_eq hp h1.symm
  have h3 : (side b (e p)).1 < 0 := by
    rw [h2, e.apply_symm_apply, side_side]
    exact hp'
  exact ⟨⟨b, h3, hg⟩, h3⟩

variable (e c ψ s₁ s₂) in
open Classical in
/-- The end of the union, in terms of `S`. -/
def endPoint (q : ℝ × S) : Y :=
  if h : ∃ (b : Bool) (p : E), handleHeight e p = q.1 ∧ ψ b (handleCoord b (e p)).2 = q.2 then
    s₂ h.choose_spec.choose else s₁ (c q)

section Endpoint

variable (hψ : IsSurgery ψ j)

include hψ

omit [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace Y] [ChartedSpace E Y] in
theorem endPoint_handle (b : Bool) {p : E} (hp : 0 < handleHeight e p) :
    endPoint c ψ e s₁ s₂ (handleHeight e p, ψ b (handleCoord b (e p)).2) = s₂ p := by
  have h : ∃ (b' : Bool) (p' : E), handleHeight e p' = handleHeight e p ∧
    ψ b' (handleCoord b' (e p')).2 = ψ b (handleCoord b (e p)).2 := ⟨b, p, rfl, rfl⟩
  refine (dite_eq_left h).trans (congrArg s₂ ?_)
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  have hb := hψ.eq_of_eq _ _ _ _ h2
  generalize h.choose_spec.choose = p' at h1 h2 ⊢
  generalize h.choose = b' at h2 hb
  subst hb
  refine (eq_of_handleCoord_eq hp (Prod.ext ?_ (hψ.injective _ h2.symm))).symm
  rw [fst_handleCoord, fst_handleCoord]
  exact h1.symm

theorem endPoint_of_mem (hY : IsHandleSum e (cylinder c ψ) s₁ s₂) {q : ℝ × S}
    (hq : 0 < q.1) (hq' : c q ∈ footCompl (cylinder c ψ)) :
    endPoint c ψ e s₁ s₂ q = s₁ (c q) := by
  by_cases h : ∃ (b : Bool) (p : E), handleHeight e p = q.1 ∧ ψ b (handleCoord b (e p)).2 = q.2
  · obtain ⟨b, p, h1, h2⟩ := h
    have hp : 0 < handleHeight e p := h1 ▸ hq
    obtain ⟨h, a⟩ := q
    simp only at h1 h2 hq
    subst h1 h2
    rw [endPoint_handle hψ b hp]
    have h3 : cylinder c ψ b (handleCoord b (e p)) =
        c (handleHeight e p, ψ b (handleCoord b (e p)).2) := by
      rw [cylinder, fst_handleCoord]
      rfl
    obtain ⟨h4, h5⟩ := mem_overlap_of_gauge hp (hq' b _ h3)
    rw [← hY.glue p h4, attach_eq h5, h3]
  · exact dite_eq_right h

omit [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  [TopologicalSpace S'] [ChartedSpace (Euc d) S'] hψ in
/-- **The two descriptions of a point of the end.** -/
theorem endPoint_cases (hc : Injective c) {q : ℝ × S} (hq : 0 < q.1) (h₀ : ∀ b, q.2 ≠ ψ b 0) :
    (c q ∈ footCompl (cylinder c ψ) ∧ ∀ b, q.2 ∉ range (ψ b)) ∨
      ∃ (b : Bool) (p : E), 0 < handleHeight e p ∧
        q = (handleHeight e p, ψ b (handleCoord b (e p)).2) := by
  by_cases h : ∃ b v, ψ b v = q.2
  · obtain ⟨b, v, hv⟩ := h
    have hv0 : v ≠ 0 := fun h ↦ h₀ b (h ▸ hv.symm)
    obtain ⟨p, h1, h2⟩ := exists_handleCoord_eq (e := e) b hq hv0
    exact .inr ⟨b, p, h1 ▸ hq, Prod.ext h1.symm (by rw [h2]; exact hv.symm)⟩
  · exact .inl ⟨fun b q' h' ↦ (h ⟨b, q'.2, congrArg Prod.snd (hc h')⟩).elim,
      fun b ⟨v, hv⟩ ↦ h ⟨b, v, hv⟩⟩

theorem apply_handleCoord (b b' : Bool) {p : E} (hp : 0 < handleHeight e p) :
    j (ψ b (handleCoord b (e p)).2) = j (ψ b' (handleCoord b' (e p)).2) := by
  have h0 := snd_ne_zero_of_pos hp
  by_cases h : b' = b
  · rw [h]
  · rw [Bool.eq_not_of_ne h, snd_handleCoord_not b h0]
    exact hψ.glue _ _ (snd_handleCoord_ne_zero b h0)

theorem handle_ne_center (b b' : Bool) {p : E} (hp : 0 < handleHeight e p) :
    ψ b (handleCoord b (e p)).2 ≠ ψ b' 0 := fun h ↦ by
  obtain rfl := hψ.eq_of_eq _ _ _ _ h
  exact snd_handleCoord_ne_zero b (snd_ne_zero_of_pos hp) (hψ.injective b h)

variable (hY : IsHandleSum e (cylinder c ψ) s₁ s₂) (hc : IsCylinderEnd d E c H)

omit [TopologicalSpace N] [ChartedSpace E N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace S] [ChartedSpace (Euc d) S] [TopologicalSpace S'] [ChartedSpace (Euc d) S']
  hψ in
theorem ne_center {q : ℝ × S} (hq : 0 < q.1) (hq' : c q ∈ footCompl (cylinder c ψ)) (b : Bool) :
    q.2 ≠ ψ b 0 := fun h ↦ by
  have h1 : 0 < gauge (q.1, (0 : Euc d)) := hq' b (q.1, 0) (by rw [cylinder, ← h])
  rcases lt_max_iff.1 h1 with h1 | h1
  · linarith [show 0 < -q.1 from h1]
  · rw [norm_zero] at h1
    linarith [show 0 < 0 - 8 * (1 + q.1) from h1]

omit [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace Y] [ChartedSpace E Y] in
/-- The points of `S` that correspond to the same point of `S'`. -/
theorem endPoint_eq_of_eq {h : ℝ} (hh : 0 < h) {a a' : S} (ha : ∀ b, a ≠ ψ b 0)
    (ha' : ∀ b, a' ≠ ψ b 0) (h' : j a = j a') :
    endPoint c ψ e s₁ s₂ (h, a) = endPoint c ψ e s₁ s₂ (h, a') := by
  rcases hψ.exists_of_eq a a' ha ha' h' with rfl | ⟨b, v, hv, rfl, rfl⟩
  · rfl
  · obtain ⟨p, rfl, h2⟩ := exists_handleCoord_eq (e := e) b hh hv
    have h3 := endPoint_handle (c := c) (s₁ := s₁) (s₂ := s₂) hψ b hh
    have h4 := endPoint_handle (c := c) (s₁ := s₁) (s₂ := s₂) hψ (!b) hh
    rw [snd_handleCoord_not b (snd_ne_zero_of_pos hh), h2] at h4
    rw [h2] at h3
    exact h3.trans h4.symm

include hY hc

/-- The points of `S` that correspond to the same point of the union. -/
theorem eq_of_endPoint_eq {q q' : ℝ × S} (hq : 0 < q.1) (hq' : 0 < q'.1) (ha : ∀ b, q.2 ≠ ψ b 0)
    (ha' : ∀ b, q'.2 ≠ ψ b 0) (h : endPoint c ψ e s₁ s₂ q = endPoint c ψ e s₁ s₂ q') :
    q.1 = q'.1 ∧ j q.2 = j q'.2 := by
  have key : ∀ {q : ℝ × S}, 0 < q.1 → c q ∈ footCompl (cylinder c ψ) → ∀ (b : Bool) (p : E),
      0 < handleHeight e p → s₁ (c q) = s₂ p →
        q.1 = handleHeight e p ∧ j q.2 = j (ψ b (handleCoord b (e p)).2) := by
    intro q hq hqf b p hp h1
    have h2 := hY.mem_of_eq _ hqf p h1
    have h3 := hY.eq_of_eq hqf h1
    obtain ⟨b', hb', -⟩ := h2
    rw [attach_eq hb'] at h3
    have h4 := hc.injective h3
    rw [← h4]
    exact ⟨fst_handleCoord _ _, apply_handleCoord hψ _ _ hp⟩
  rcases endPoint_cases (e := e) hc.injective hq ha with ⟨h1, -⟩ | ⟨b, p, hp, rfl⟩ <;>
  rcases endPoint_cases (e := e) hc.injective hq' ha' with ⟨h1', -⟩ | ⟨b', p', hp', rfl⟩
  · rw [endPoint_of_mem hψ hY hq h1, endPoint_of_mem hψ hY hq' h1'] at h
    rw [hc.injective (hY.injOn₁ h1 h1' h)]
    exact ⟨rfl, rfl⟩
  · rw [endPoint_of_mem hψ hY hq h1, endPoint_handle hψ b' hp'] at h
    exact key hq h1 b' p' hp' h
  · rw [endPoint_of_mem hψ hY hq' h1', endPoint_handle hψ b hp] at h
    have := key hq' h1' b p hp h.symm
    exact ⟨this.1.symm, this.2.symm⟩
  · rw [endPoint_handle hψ b hp, endPoint_handle hψ b' hp'] at h
    rw [hY.injective₂ h]
    exact ⟨rfl, apply_handleCoord hψ _ _ hp'⟩

/-- **The end in terms of `S` is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_endPoint [T2Space N] {q : ℝ × S} (hq : 0 < q.1)
    (h₀ : ∀ b, q.2 ≠ ψ b 0) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) ∞
      (endPoint c ψ e s₁ s₂) q := by
  have hB := hc.isCylinderPair hψ
  rcases endPoint_cases (e := e) hc.injective hq h₀ with ⟨h1, -⟩ | ⟨b, p, hp, rfl⟩
  · refine isLocalDiffeomorphAt_congr ((hc.isLocalDiffeomorph q).comp
      (hg := hY.isLocalDiffeomorphAt₁ _ h1)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq,
      (hB.isOpen_footCompl.preimage hc.isOpenEmbedding.continuous).mem_nhds h1] with q' h2 h3
      using endPoint_of_mem hψ hY h2 h3
  · let g : ℝ × Euc d → ℝ × S := Prod.map id (ψ b)
    have hg : IsLocalDiffeomorph 𝓘(ℝ, ℝ × Euc d) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞ g := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).prodMap (hψ.isLocalDiffeomorph b)
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Euc d) ∞ (fun q ↦ handleCoord b (e q)) p :=
      (e.toDiffeomorph.isLocalDiffeomorph p).comp (hg := isLocalDiffeomorphAt_handleCoord
        (mem_sidePart_of_pos b (sub_pos.1 hp)))
    have h2 : g (handleCoord b (e p)) = (handleHeight e p, ψ b (handleCoord b (e p)).2) :=
      Prod.ext (fst_handleCoord _ _) rfl
    rw [← h2]
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
        (g ∘ fun q ↦ handleCoord b (e q)) p := h1.comp (hg := hg _)
    have h4 : ∀ᶠ p' in 𝓝 p, endPoint c ψ e s₁ s₂ (g (handleCoord b (e p'))) = s₂ p' := by
      filter_upwards [(isOpen_lt continuous_const (continuous_handleHeight e)).mem_nhds hp]
        with p' hp'
      have h5 : g (handleCoord b (e p')) = (handleHeight e p', ψ b (handleCoord b (e p')).2) :=
        Prod.ext (fst_handleCoord _ _) rfl
      rw [h5]
      exact endPoint_handle hψ b hp'
    exact (isLocalDiffeomorphAt_congr (hY.isLocalDiffeomorph₂ p) h4).of_comp_right
      (f := endPoint c ψ e s₁ s₂) h3

end Endpoint

/-! ### The height -/

section Height

variable (hY : IsHandleSum e (cylinder c ψ) s₁ s₂) (hc : IsCylinderEnd d E c H)
  (hψ : IsSurgery ψ j)

include hc in
omit [ChartedSpace (Euc d) S'] [TopologicalSpace S'] [TopologicalSpace Y] [ChartedSpace E Y] in
theorem height_attach {p : E} (hp : p ∈ overlap e) :
    H (attach e (cylinder c ψ) p) = max (handleHeight e p) (-3) := by
  obtain ⟨b, hb, -⟩ := hp
  rw [attach_eq hb, cylinder, hc.height_apply, fst_handleCoord]
  rfl

include hY hc

/-- **The height function on the union.** -/
theorem exists_height : ∃ K : Y → ℝ, Continuous K ∧
    (∀ x ∈ footCompl (cylinder c ψ), K (s₁ x) = H x) ∧
    ∀ p, K (s₂ p) = max (handleHeight e p) (-3) := by
  classical
  let K : Y → ℝ := fun z ↦ if h : ∃ p, s₂ p = z then max (handleHeight e h.choose) (-3) else
    if h : ∃ x ∈ footCompl (cylinder c ψ), s₁ x = z then H h.choose else 0
  have h2 : ∀ p, K (s₂ p) = max (handleHeight e p) (-3) := fun p ↦ by
    have h : ∃ p', s₂ p' = s₂ p := ⟨p, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [hY.injective₂ h.choose_spec]
  have h1 : ∀ x ∈ footCompl (cylinder c ψ), K (s₁ x) = H x := fun x hx ↦ by
    by_cases h : ∃ p, s₂ p = s₁ x
    · obtain ⟨p, hp⟩ := h
      rw [← hp, h2, ← height_attach hc (hY.mem_of_eq x hx p hp.symm), hY.eq_of_eq hx hp.symm]
    · have h' : ∃ y ∈ footCompl (cylinder c ψ), s₁ y = s₁ x := ⟨x, hx, rfl⟩
      refine (dite_eq_right h).trans ((dite_eq_left h').trans ?_)
      rw [hY.injOn₁ h'.choose_spec.1 hx h'.choose_spec.2]
  refine ⟨K, continuous_iff_continuousAt.2 fun z ↦ ?_, h1, h2⟩
  rcases hY.cover z with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩
  · rw [ContinuousAt, ← (hY.isLocalDiffeomorphAt₁ x hx).map_nhds_eq, tendsto_map'_iff, h1 x hx]
    refine (hc.continuous.tendsto x).congr' ?_
    filter_upwards [hY.isOpen₁.mem_nhds hx] with y hy using (h1 y hy).symm
  · rw [ContinuousAt, ← (hY.isLocalDiffeomorph₂ p).map_nhds_eq, tendsto_map'_iff, h2 p]
    exact (((continuous_handleHeight e).max continuous_const).tendsto p).congr fun q ↦ (h2 q).symm

include hψ

/-- The sublevels of the height function are compact. -/
theorem isCompact_height [T2Space N] {K : Y → ℝ}
    (hK : Continuous K) (h₁ : ∀ x ∈ footCompl (cylinder c ψ), K (s₁ x) = H x)
    (h₂ : ∀ p, K (s₂ p) = max (handleHeight e p) (-3)) (r : ℝ) : IsCompact {z | K z ≤ r} := by
  have hB := hc.isCylinderPair hψ
  let A : ℝ := max r 1
  let D : Set (ℝ × Euc d) := {q | -1 < q.1 ∧ ‖q.2‖ < 9 * (2 + q.1)}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd.norm (continuous_const.mul (continuous_const.add continuous_fst)))
  let K₁ : Set N := {x | H x ≤ A} \ ⋃ b, cylinder c ψ b '' D
  have hK₁ : IsCompact K₁ := (hc.isCompact A).diff
    (isOpen_iUnion fun b ↦ (hB.isOpenEmbedding b).isOpenMap _ hD)
  have hK₁O : K₁ ⊆ footCompl (cylinder c ψ) := fun x hx b q hq ↦ by
    by_contra h
    have h3 := max_le_iff.1 (not_lt.1 h)
    refine hx.2 (mem_iUnion.2 ⟨b, q, ⟨?_, ?_⟩, hq⟩)
    · linarith [h3.1]
    · linarith [h3.1, h3.2]
  let M : ℝ := 2 + 36 * (2 + A)
  have hA : 1 ≤ A := le_max_right _ _
  let K₂ : Set E := e ⁻¹' {q | |q.1| ≤ M ∧ ‖q.2‖ ^ 2 - q.1 ^ 2 ≤ A}
  have hK₂ : IsCompact K₂ := by
    refine e.toHomeomorph.isCompact_preimage.2 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    · exact (isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le ((continuous_snd.norm.pow 2).sub (continuous_fst.pow 2)) continuous_const)
    · refine Metric.isBounded_closedBall (x := (0 : ℝ × Euc d)) (r := M + A) |>.subset ?_
      rintro q ⟨h3, h4⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le (h3.trans (by linarith)) ?_
      have h5 : q.1 ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      have h6 : 0 ≤ M := (abs_nonneg _).trans h3
      exact (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  refine ((hK₁.image_of_continuousOn (hY.continuousOn₁.mono hK₁O)).union
    (hK₂.image hY.isOpenEmbedding₂.continuous)).of_isClosed_subset
    (isClosed_le hK continuous_const) fun z hz ↦ ?_
  have hzA : K z ≤ A := le_trans hz (le_max_left _ _)
  -- the points of the handle
  have key : ∀ p, K (s₂ p) ≤ A → |(e p).1| ≤ M ∨ s₂ p ∈ s₁ '' K₁ := by
    intro p hp
    rw [h₂] at hp
    have hp' : handleHeight e p ≤ A := (le_max_left _ _).trans hp
    by_cases h0 : (e p).1 = 0
    · left
      rw [h0, abs_zero]
      positivity
    obtain ⟨b, hb⟩ := exists_side_neg h0
    by_cases h3 : handleCoord b (e p) ∈ D
    · left
      by_contra h4
      have h5 : -(side b (e p)).1 = |(e p).1| := by rw [← abs_fst_side b, abs_of_neg hb]
      have h6 := not_le.1 h4
      have h7 : (handleCoord b (e p)).1 = handleHeight e p := fst_handleCoord _ _
      have h8 := neg_fst_le (p := side b (e p)) (by linarith) h3.1.le
      have h9 := h3.2
      change _ ≤ 4 * ‖(handleCoord b (e p)).2‖ at h8
      linarith
    · right
      have h4 : p ∈ overlap e := by
        refine ⟨b, hb, ?_⟩
        by_contra h
        have h3' := max_le_iff.1 (not_lt.1 h)
        exact h3 ⟨by linarith [h3'.1], by linarith [h3'.1, h3'.2]⟩
      refine ⟨_, ⟨?_, ?_⟩, hY.glue p h4⟩
      · exact (height_attach hc h4).trans_le hp
      · rw [attach_eq hb]
        intro h5
        obtain ⟨b', q, hq, hq'⟩ := mem_iUnion.1 h5
        obtain rfl := hB.eq_of_eq _ _ _ _ hq'
        exact h3 (hB.injective _ hq' ▸ hq)
  have key' : ∀ p, K (s₂ p) ≤ A → s₂ p ∈ s₁ '' K₁ ∪ s₂ '' K₂ := fun p hp ↦ by
    refine (key p hp).elim (fun h ↦ .inr ⟨p, ⟨h, ?_⟩, rfl⟩) .inl
    rw [h₂] at hp
    exact (le_max_left _ _).trans hp
  rcases hY.cover z with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩
  · by_cases hx' : x ∈ K₁
    · exact .inl ⟨x, hx', rfl⟩
    · have h3 : x ∈ ⋃ b, cylinder c ψ b '' D := by
        by_contra h
        exact hx' ⟨(h₁ x hx).symm.trans_le hzA, h⟩
      obtain ⟨b, q, -, rfl⟩ := mem_iUnion.1 h3
      obtain ⟨p, hp, hpq⟩ := exists_handleMap_of_gauge (hB.mem_footCompl.1 hx)
      have h4 : e (e.symm (side b p)) = side b p := e.apply_symm_apply _
      have h5 : (side b (e (e.symm (side b p)))).1 < 0 := by rwa [h4, side_side]
      have h6 : handleCoord b (e (e.symm (side b p))) = q := by
        rw [h4, handleCoord, side_side, hpq]
      have h7 : e.symm (side b p) ∈ overlap e := ⟨b, h5, by
        rw [h6]
        exact hB.mem_footCompl.1 hx⟩
      have h8 := hY.glue _ h7
      rw [attach_eq h5, h6] at h8
      rw [h8] at hzA ⊢
      exact key' _ hzA
  · exact key' p hzA

/-- **The end of the union**: the manifold `Y` has a cylindrical end over `S'`. -/
theorem IsCylinderEnd.exists_isCylinderEnd [T2Space N] [T1Space S] :
    ∃ (c' : ℝ × S' → Y) (H' : Y → ℝ), IsCylinderEnd d E c' H' ∧
      ∀ t a, (∀ b, a ≠ ψ b 0) → c' (t, j a) = endPoint c ψ e s₁ s₂ (Real.exp t, a) := by
  obtain ⟨K, hK, h₁, h₂⟩ := exists_height hY hc
  choose a ha₀ ha using hψ.exists_eq
  let c' : ℝ × S' → Y := fun q ↦ endPoint c ψ e s₁ s₂ (Real.exp q.1, a q.2)
  have hc' : ∀ t x, (∀ b, x ≠ ψ b 0) → c' (t, j x) = endPoint c ψ e s₁ s₂ (Real.exp t, x) :=
    fun t x hx ↦ endPoint_eq_of_eq hψ (Real.exp_pos t) (ha₀ _) hx (ha _)
  have hKe : ∀ q : ℝ × S, 0 < q.1 → (∀ b, q.2 ≠ ψ b 0) → K (endPoint c ψ e s₁ s₂ q) = q.1 := by
    intro q hq hq₀
    rcases endPoint_cases (e := e) hc.injective hq hq₀ with ⟨h1, -⟩ | ⟨b, p, hp, rfl⟩
    · rw [endPoint_of_mem hψ hY hq h1, h₁ _ h1, hc.height_of_le (by linarith)]
    · rw [endPoint_handle hψ b hp, h₂]
      exact max_eq_left (by linarith)
  have hpos : ∀ z, 0 < max (K z) (Real.exp (-3)) := fun z ↦ lt_max_of_lt_right (Real.exp_pos _)
  refine ⟨c', fun z ↦ Real.log (max (K z) (Real.exp (-3))), ⟨fun q ↦ ?_, fun q q' h ↦ ?_, ?_,
    fun q ↦ ?_, fun z hz ↦ ?_, fun r ↦ ?_⟩, hc'⟩
  · -- local diffeomorphism
    have h3 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp :=
      isLocalDiffeomorph_of_deriv_ne_zero Real.contDiff_exp (by simp) fun t ↦ by
        rw [Real.deriv_exp]
        exact (Real.exp_pos t).ne'
    have h4 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
        (Prod.map (id : ℝ → ℝ) j) (q.1, a q.2) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
        (hψ.isLocalDiffeomorphAt _ (ha₀ _))
    have h5 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
        (Prod.map Real.exp (id : S → S)) (q.1, a q.2) :=
      (h3 _).prodMap ((Diffeomorph.refl (𝓡 d) S ∞).isLocalDiffeomorph _)
    have h6 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) ∞
        (c' ∘ Prod.map (id : ℝ → ℝ) j) (q.1, a q.2) := by
      refine isLocalDiffeomorphAt_congr (h5.comp (hg := isLocalDiffeomorphAt_endPoint hψ hY hc
        (Real.exp_pos _) (ha₀ _))) ?_
      have h7 : ∀ b, ∀ᶠ x : ℝ × S in 𝓝 (q.1, a q.2), x.2 ≠ ψ b 0 := fun b ↦
        (isOpen_compl_singleton.preimage continuous_snd).mem_nhds (ha₀ q.2 b)
      filter_upwards [h7 true, h7 false] with x h8 h9
      exact hc' _ _ fun b ↦ by cases b <;> assumption
    have h8 := IsLocalDiffeomorphAt.of_comp_right h6 h4
    have h9 : Prod.map (id : ℝ → ℝ) j (q.1, a q.2) = q := Prod.ext rfl (ha _)
    rwa [h9] at h8
  · -- injectivity
    have h3 := eq_of_endPoint_eq hψ hY hc (Real.exp_pos _) (Real.exp_pos _) (ha₀ _) (ha₀ _) h
    refine Prod.ext (Real.exp_injective h3.1) ?_
    rw [← ha q.2, ← ha q'.2]
    exact h3.2
  · exact (hK.max continuous_const).log fun z ↦ (hpos z).ne'
  · -- the height
    change Real.log (max (K (endPoint c ψ e s₁ s₂ (Real.exp q.1, a q.2))) _) = _
    rw [hKe _ (Real.exp_pos _) (ha₀ _), ← Real.exp_monotone.map_max, Real.log_exp]
  · have h3 : Real.exp (-3) < K z := by
      rw [Real.lt_log_iff_exp_lt (hpos z), lt_max_iff] at hz
      exact hz.resolve_right (lt_irrefl _)
    have h4 : 0 < K z := (Real.exp_pos _).trans h3
    have h5 : ∃ q : ℝ × S, 0 < q.1 ∧ (∀ b, q.2 ≠ ψ b 0) ∧ endPoint c ψ e s₁ s₂ q = z := by
      rcases hY.cover z with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩
      · rw [h₁ x hx] at h4
        obtain ⟨q, rfl⟩ := hc.exists_of_lt x (by linarith)
        have h6 : 0 < q.1 := by
          rw [hc.height_apply, lt_max_iff] at h4
          exact h4.resolve_right (by norm_num)
        exact ⟨q, h6, ne_center h6 hx, endPoint_of_mem hψ hY h6 hx⟩
      · rw [h₂, lt_max_iff] at h4
        have h6 := h4.resolve_right (by norm_num)
        exact ⟨_, h6, fun b ↦ handle_ne_center hψ true b h6, endPoint_handle hψ true h6⟩
    obtain ⟨q, h6, h7, h8⟩ := h5
    refine ⟨(Real.log q.1, j q.2), ?_⟩
    rw [hc' _ _ h7, Real.exp_log h6]
    exact h8
  · refine (isCompact_height hY hc hψ hK h₁ h₂ (Real.exp r)).of_isClosed_subset
      (isClosed_le ((hK.max continuous_const).log fun z ↦ (hpos z).ne') continuous_const)
      fun z hz ↦ ?_
    exact (le_max_left _ _).trans ((Real.log_le_iff_le_exp (hpos z)).1 hz)

end Height

end Union

end TopComb.FixedSetClosing
