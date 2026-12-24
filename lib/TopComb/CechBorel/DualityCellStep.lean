module

public import TopComb.CechBorel.DualityBundlePairs

/-!
# The Leray–Hirsch map and the attaching of a cell

Let `(E, S)` be a fibre bundle pair over a compact Hausdorff space `B`, `B₀ ⊆ B` closed and
`Φ : [-1, 1]ⁿ → B` a continuous map that sends the boundary of the cube into `B₀` and the open cube
injectively into `B ∖ B₀`. If the Leray–Hirsch map is bijective for `B₀ ∪ Φ([-1, 1]ⁿ)`, then it is
bijective for `B₀` (`TopComb.Cech.IsLerayHirsch.of_cell`). This is the induction step in the proof
of Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.1.4 (p. 372).

**Proof.** The cube is covered by finitely many convex sets `D₁, …, D_k` whose images lie in open
sets over which the bundle pair is trivial. The sets `B₀ ∪ Φ(D₁ ∪ ⋯ ∪ D_i)` are treated one after
the other: the pair for `i` and `i - 1` has the model `D_i × (X, A)` relative to the part of `D_i`
in the faces of the cube and in `D₁, …, D_{i-1}`, a finite union of convex sets
(`TopComb.Cech.isLerayHirsch_preimage_of_convex`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology Bundle Metric

universe u v w

namespace TopComb.Cech

section Cube

variable {n : ℕ}

/-- The hyperplanes `{x | xᵢ = ± 1}` spanned by the faces of the cube `[-1, 1]ⁿ`. -/
def cubeFaces (n : ℕ) : List (Set (Fin n → ℝ)) :=
  (Finset.univ : Finset (Fin n)).toList.map (fun i => {x | x i = 1}) ++
    (Finset.univ : Finset (Fin n)).toList.map (fun i => {x | x i = -1})

theorem mem_cubeFaces {D : Set (Fin n → ℝ)} :
    D ∈ cubeFaces n ↔ ∃ i, D = {x | x i = 1} ∨ D = {x | x i = -1} := by
  simp only [cubeFaces, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, ← exists_or]
  exact exists_congr fun i => or_congr eq_comm eq_comm

theorem isClosed_convex_of_mem_cubeFaces {D : Set (Fin n → ℝ)} (hD : D ∈ cubeFaces n) :
    IsClosed D ∧ Convex ℝ D := by
  have h : ∀ (i : Fin n) (c : ℝ), IsClosed {x : Fin n → ℝ | x i = c} ∧
      Convex ℝ {x : Fin n → ℝ | x i = c} := fun i c =>
    ⟨isClosed_eq (continuous_apply i) continuous_const,
      convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).isLinear c⟩
  obtain ⟨i, rfl | rfl⟩ := mem_cubeFaces.1 hD
  exacts [h i 1, h i (-1)]

/-- **The boundary of the cube** is its part in the hyperplanes spanned by the faces. -/
theorem mem_sphere_iff_cubeFaces {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    x ∈ sphere (0 : Fin n → ℝ) 1 ↔ ∃ D ∈ cubeFaces n, x ∈ D := by
  rw [mem_closedBall_zero_iff] at hx
  have h : (∃ D ∈ cubeFaces n, x ∈ D) ↔ ∃ i, x i = 1 ∨ x i = -1 := by
    constructor
    · rintro ⟨D, hD, hxD⟩
      obtain ⟨i, rfl | rfl⟩ := mem_cubeFaces.1 hD
      exacts [⟨i, Or.inl hxD⟩, ⟨i, Or.inr hxD⟩]
    · rintro ⟨i, hi | hi⟩
      exacts [⟨_, mem_cubeFaces.2 ⟨i, Or.inl rfl⟩, hi⟩, ⟨_, mem_cubeFaces.2 ⟨i, Or.inr rfl⟩, hi⟩]
  rw [mem_sphere_zero_iff_norm, h]
  constructor
  · intro h1
    by_contra! hne
    have : ‖x‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
      refine lt_of_le_of_ne ((norm_le_pi_norm x i).trans hx) fun h => ?_
      rw [Real.norm_eq_abs, abs_eq zero_le_one] at h
      exact h.elim (hne i).1 (hne i).2
    exact this.ne h1
  · rintro ⟨i, hi⟩
    refine le_antisymm hx ?_
    have : ‖x i‖ = 1 := by rw [Real.norm_eq_abs, abs_eq zero_le_one]; exact hi
    exact this ▸ norm_le_pi_norm x i

/-- **A covering of the cube by convex sets** with small images: for a continuous map `Φ` of the
cube and open sets `U b` with `b ∈ U b` there are finitely many closed convex sets that cover the
cube and whose images each lie in some `U b`. -/
theorem exists_convex_cover {B : Type*} [TopologicalSpace B] {Φ : (Fin n → ℝ) → B}
    (hΦ : ContinuousOn Φ (closedBall 0 1)) {U : B → Set B} (hU : ∀ b, U b ∈ 𝓝 b) :
    ∃ L : List (Set (Fin n → ℝ)), (∀ D ∈ L, (IsClosed D ∧ Convex ℝ D) ∧
      ∃ b, Φ '' (closedBall 0 1 ∩ D) ⊆ U b) ∧ closedBall 0 1 ⊆ ⋃ D ∈ L, D := by
  have h : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∃ ε > 0,
      Φ '' (closedBall 0 1 ∩ closedBall x ε) ⊆ U (Φ x) := fun x hx => by
    obtain ⟨ε, hε, h⟩ := (mem_nhdsWithin_iff.1 (hΦ x hx (hU (Φ x))))
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    exact h ⟨closedBall_subset_ball (half_lt_self hε) hyx, hy⟩
  choose! ε hε hεU using h
  obtain ⟨t, ht, htc⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1).elim_nhds_subcover
    (fun x => closedBall x (ε x)) fun x hx => closedBall_mem_nhds x (hε x hx)
  refine ⟨t.toList.map fun x => closedBall x (ε x), fun D hD => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hD
    exact ⟨⟨isClosed_closedBall, convex_closedBall _ _⟩, Φ x, hεU x (ht x (Finset.mem_toList.1 hx))⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy)
    exact mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, hyx⟩

end Cube

section Cell

variable {E B X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  [CompactSpace B] [T2Space B] [ParacompactSpace E] [T2Space E] [ParacompactSpace X] [T2Space X]
  {R : Type v} [CommRing R] {p : E → B} {S : Set E} {A : Set X} (hb : IsFiberBundlePair p S A)
  (hA : IsClosed A) {H : ℕ → Type w} [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)]
  [Module.Flat R (⨁ j, H j)] {θ : ∀ j, H j →ₗ[R] RelCohomology R E S j}
  (hθ : ∀ b j, Function.Bijective (bundleFibreRestrict R p S b j ∘ₗ θ j))
  {B₀ : Set B} (hB₀ : IsClosed B₀) {n : ℕ} {Φ : (Fin n → ℝ) → B}
  (hΦ : ContinuousOn Φ (closedBall 0 1)) (hΦs : MapsTo Φ (sphere 0 1) B₀)
  (hΦd : Disjoint (Φ '' ball 0 1) B₀) (hΦi : InjOn Φ (ball 0 1))

include hA hθ hB₀ hΦ hΦs hΦd hΦi in
/-- **The step over one convex set `D` of the cube.** -/
theorem IsLerayHirsch.of_convex_piece {D U : Set (Fin n → ℝ)} {L : List (Set (Fin n → ℝ))}
    (hU : U = ⋃ D ∈ L, D) (hL : ∀ D ∈ L, IsClosed D ∧ Convex ℝ D) (hD : IsClosed D ∧ Convex ℝ D)
    {e : Trivialization X p} (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 ∈ A)
    (hDe : Φ '' (closedBall 0 1 ∩ D) ⊆ e.baseSet)
    (h : IsLerayHirsch hb.continuous θ (B₀ ∪ Φ '' (closedBall 0 1 ∩ (D ∪ U)))) :
    IsLerayHirsch hb.continuous θ (B₀ ∪ Φ '' (closedBall 0 1 ∩ U)) := by
  have hUc : IsClosed U := by
    rw [hU]
    exact (List.finite_toSet L).isClosed_biUnion fun D hD => (hL D hD).1
  have hcl : ∀ {W : Set (Fin n → ℝ)}, IsClosed W → IsClosed (B₀ ∪ Φ '' (closedBall 0 1 ∩ W)) :=
    fun {W} hW => hB₀.union ((((isCompact_closedBall 0 1).inter_right hW).image_of_continuousOn
      (hΦ.mono inter_subset_left)).isClosed)
  have : CompactSpace ↥(closedBall (0 : Fin n → ℝ) 1 ∩ D) :=
    isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 1).inter_right hD.1)
  let C : Type u := ULift.{u} ↥(closedBall (0 : Fin n → ℝ) 1 ∩ D)
  let φ : C → Fin n → ℝ := fun c => c.down
  have hφ : Continuous φ := continuous_subtype_val.comp continuous_uliftDown
  have hφi : Function.Injective φ := Subtype.val_injective.comp ULift.down_injective
  have hφr : range φ = closedBall 0 1 ∩ D := by
    ext x
    exact ⟨by rintro ⟨c, rfl⟩; exact c.down.2, fun hx => ⟨⟨⟨x, hx⟩⟩, rfl⟩⟩
  have hφc : ∀ c, φ c ∈ closedBall (0 : Fin n → ℝ) 1 := fun c => c.down.2.1
  have hg : Continuous (Φ ∘ φ) := hΦ.comp_continuous hφ hφc
  have hge : range (Φ ∘ φ) ⊆ e.baseSet := by rwa [range_comp, hφr]
  -- the points of the cube over `B₀` and over the points of `U`
  have hball : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, x ∉ sphere (0 : Fin n → ℝ) 1 →
      x ∈ ball (0 : Fin n → ℝ) 1 := fun x hx hx' => by
    rw [← ball_union_sphere] at hx
    exact hx.resolve_right hx'
  have hmem : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, Φ x ∈ B₀ ∪ Φ '' (closedBall 0 1 ∩ U) ↔
      x ∈ sphere (0 : Fin n → ℝ) 1 ∨ x ∈ U := fun x hx => by
    refine ⟨fun h => ?_, fun h => h.elim (fun h => Or.inl (hΦs h)) fun h =>
      Or.inr ⟨x, ⟨hx, h⟩, rfl⟩⟩
    by_contra! hx'
    have hxb := hball x hx hx'.1
    have hx₀ : Φ x ∉ B₀ := disjoint_left.1 hΦd ⟨x, hxb, rfl⟩
    obtain ⟨y, ⟨hy, hyU⟩, hyx⟩ := h.resolve_left hx₀
    have hyb := hball y hy fun hys => hx₀ (hyx ▸ hΦs hys)
    exact hx'.2 (hΦi hyb hxb hyx ▸ hyU)
  have hpre : (Φ ∘ φ) ⁻¹' (B₀ ∪ Φ '' (closedBall 0 1 ∩ U)) = φ ⁻¹' ⋃ D ∈ cubeFaces n ++ L, D := by
    ext c
    rw [mem_preimage, Function.comp_apply, hmem _ (hφc c), mem_sphere_iff_cubeFaces (hφc c), hU]
    simp only [mem_preimage, mem_iUnion, List.mem_append, exists_prop, or_and_right, exists_or]
  have hK : B₀ ∪ Φ '' (closedBall 0 1 ∩ U) ⊆ B₀ ∪ Φ '' (closedBall 0 1 ∩ (D ∪ U)) :=
    union_subset_union_right _ (image_mono (inter_subset_inter_right _ subset_union_right))
  refine h.of_in_left (hb.isClosed hA) (hcl (hD.1.union hUc)) (hcl hUc) hK
    (isLerayHirschIn_of_chart hb.continuous (hb.isClosed hA) e he hge hg θ _ _ hK ?_ ?_ ?_ ?_)
  · rw [range_comp, hφr]
    exact subset_union_of_subset_right
      (image_mono (inter_subset_inter_right _ subset_union_left)) _
  · rw [range_comp, hφr, inter_union_distrib_left, image_union]
    rintro x (hx | hx | hx)
    exacts [Or.inr (Or.inl hx), Or.inl hx, Or.inr (Or.inr hx)]
  · intro c hc c' hc' hcc
    rw [mem_compl_iff, mem_preimage, Function.comp_apply, hmem _ (hφc _), not_or] at hc hc'
    exact hφi (hΦi (hball _ (hφc c) hc.1) (hball _ (hφc c') hc'.1) hcc)
  · rw [hpre]
    refine isLerayHirsch_preimage_of_convex hA _ (fun D' hD' => ?_) hφ hφi ?_
      (bijective_fibreRestrict_chartExtension e he hge hg hθ)
    · exact (List.mem_append.1 hD').elim isClosed_convex_of_mem_cubeFaces (hL D')
    · rw [hφr]
      exact (convex_closedBall _ _).inter hD.2

include hA hθ hB₀ hΦ hΦs hΦd hΦi in
/-- **The Leray–Hirsch property and the attaching of a cell**: if the Leray–Hirsch map is
bijective for `B₀ ∪ Φ([-1, 1]ⁿ)`, then it is bijective for `B₀`. -/
theorem IsLerayHirsch.of_cell
    (h : IsLerayHirsch hb.continuous θ (B₀ ∪ Φ '' closedBall 0 1)) :
    IsLerayHirsch hb.continuous θ B₀ := by
  have hb' := hb
  choose e heb he using hb'
  obtain ⟨L, hL, hLc⟩ := exists_convex_cover hΦ fun b => (e b).open_baseSet.mem_nhds (heb b)
  rw [← inter_eq_left.2 hLc] at h
  clear hLc
  induction L with
  | nil => simpa using h
  | cons D L ih =>
    refine ih ?_ (fun D' hD' => hL D' (List.mem_cons_of_mem _ hD'))
    obtain ⟨hD, b, hDb⟩ := hL D List.mem_cons_self
    refine IsLerayHirsch.of_convex_piece hb hA hθ hB₀ hΦ hΦs hΦd hΦi rfl
      (fun D' hD' => (hL D' (List.mem_cons_of_mem _ hD')).1) hD (he b) hDb ?_
    have e₁ : ⋃ D' ∈ D :: L, D' = D ∪ ⋃ D' ∈ L, D' := by
      ext x
      simp
    rwa [e₁] at h

end Cell

end TopComb.Cech
