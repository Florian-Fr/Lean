module

public import TopComb.FixedSetClosing.EndSums
public import TopComb.FixedSetClosing.OverlapContraction
public import TopComb.FramedManifolds.AcyclicFibre
public import TauCeti.AlgebraicTopology.Cohomology.Point

@[expose] public section

/-!
# The cohomology of a union with a one-handle

Let `Y` be obtained from `N` by a one-handle that connects two different parts of `N`. Then the
restriction `Hʲ(Y) → Hʲ(N)` is injective for `j ≥ 1`
(`TopComb.FixedSetClosing.eq_zero_of_absPull_eq_zero`).
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

/-- **The connecting map is natural.** -/
theorem pairPull_connecting_field {k : Type} [Field k] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) (i : ℕ)
    (b : AbsH k B i) : pairPull (k := k) f hf (i + 1) (connecting (k := k) B i b) =
      connecting (k := k) A i
        (absPull (k := k) (⟨hf.restrict, f.continuous.restrict hf⟩ : C(A, B)) i b) := by
  have h : TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom f) hf) =
      TopCat.ofHom ⟨hf.restrict, f.continuous.restrict hf⟩ :=
    TopCat.ext fun x => Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)
  have h₁ := TopPair.singularCohomologyδ_naturality (k := k) (R := ModuleCat.of k k)
    (M := ModuleCat.of k k) (TopPair.ofSubsetMap (TopCat.ofHom f) hf) i (i + 1) rfl
  rw [h] at h₁
  exact CategoryTheory.ConcreteCategory.congr_hom h₁ b

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N S S' Y : Type} [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] [TopologicalSpace S'] [ChartedSpace (Euc d) S']
  [TopologicalSpace Y] [ChartedSpace E Y] {c : ℝ × S → N} {H : N → ℝ} {ψ : Bool → Euc d → S}
  {j : S → S'} {e : E ≃L[ℝ] ℝ × Euc d} {s₁ : N → Y} {s₂ : E → Y}

section Push

variable (hY : IsHandleSum e (cylinder c ψ) s₁ s₂) (hc : IsCylinderEnd d E c H)

include hc in
omit [TopologicalSpace Y] [ChartedSpace E Y] in
/-- The points `c(t, a)` with `t < 0` belong to the complement of the sets `{G ≤ 0}`. -/
theorem mem_footCompl_of_neg {q : ℝ × S} (hq : q.1 < 0) : c q ∈ footCompl (cylinder c ψ) := by
  intro b q' hq'
  have h1 : q'.1 = q.1 := congrArg (fun q : ℝ × S ↦ q.1) (hc.injective hq')
  exact lt_max_iff.2 (.inl (by linarith))

omit [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_footCompl_of_notMem {x : N} (hx : x ∉ range c) : x ∈ footCompl (cylinder c ψ) :=
  fun _ _ hq ↦ (hx ⟨_, hq⟩).elim

include hc in
omit [TopologicalSpace Y] [ChartedSpace E Y] in
/-- The complement of the sets `{G ≤ 0}` is preserved if the points are pushed down. -/
theorem mem_footCompl_of_le {t : ℝ} {q : ℝ × S} (ht : t ≤ q.1)
    (hq : c q ∈ footCompl (cylinder c ψ)) : c (t, q.2) ∈ footCompl (cylinder c ψ) := by
  intro b q' hq'
  have h1 := hc.injective hq'
  have h2 : q'.1 = t := congrArg (fun q : ℝ × S ↦ q.1) h1
  have h3 : ψ b q'.2 = q.2 := congrArg (fun q : ℝ × S ↦ q.2) h1
  have h4 := hq b (q.1, q'.2) (by rw [cylinder, h3])
  refine lt_of_lt_of_le h4 (max_le_max ?_ ?_)
  · rw [h2]
    exact neg_le_neg ht
  · rw [h2]
    simp only
    linarith

/-- The data of a map that pushes `N` away from its end, see
`TopComb.FixedSetClosing.IsCylinderEnd.exists_pushing`. -/
structure IsPushing (c : ℝ × S → N) (μ : N → N) (D : unitInterval × N → N) : Prop where
  continuous : Continuous D
  apply_zero : ∀ x, D (0, x) = x
  apply_one : ∀ x, D (1, x) = μ x
  apply_of_notMem : ∀ τ x, x ∉ range c → D (τ, x) = x
  exists_apply : ∀ τ q, ∃ t, D (τ, c q) = c (t, q.2) ∧ (t < 0 ∨ t ≤ q.1)
  exists_apply_one : ∀ q, ∃ t < 0, μ (c q) = c (t, q.2)

variable {μ : N → N} {D : unitInterval × N → N} (hμ : IsPushing c μ D)

include hμ hc

omit [TopologicalSpace Y] [ChartedSpace E Y] in
theorem IsPushing.mem_footCompl (x : N) : μ x ∈ footCompl (cylinder c ψ) := by
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨t, ht, h⟩ := hμ.exists_apply_one q
    rw [h]
    exact mem_footCompl_of_neg hc ht
  · rw [← hμ.apply_one, hμ.apply_of_notMem 1 x hx]
    exact mem_footCompl_of_notMem hx

omit [TopologicalSpace Y] [ChartedSpace E Y] in
theorem IsPushing.mapsTo (τ : unitInterval) {x : N} (hx : x ∈ footCompl (cylinder c ψ)) :
    D (τ, x) ∈ footCompl (cylinder c ψ) := by
  by_cases hx' : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx'
    obtain ⟨t, h, ht⟩ := hμ.exists_apply τ q
    rw [h]
    exact ht.elim (fun h ↦ mem_footCompl_of_neg hc h) fun h ↦ mem_footCompl_of_le hc h hx
  · rwa [hμ.apply_of_notMem τ x hx']

include hY

/-- **The restriction to `N` is injective** in positive degrees: let `κ : N → {0, 1}` be a map that
separates the two cylinders, and let `x ∈ Hʲ(Y)`, `j ≥ 1`. If the restriction of `x` to `N` is zero,
then `x = 0`. -/
theorem eq_zero_of_absPull_eq_zero {k : Type} [Field k] (κ : C(N, Bool))
    (hκ : ∀ b q, κ (cylinder c ψ b q) = b) (ι : C(N, Y)) (hι : ∀ x, ι x = s₁ (μ x)) {i : ℕ}
    {x : AbsH k Y (i + 1)} (hx : absPull ι (i + 1) x = 0) : x = 0 := by
  let O : Set N := footCompl (cylinder c ψ)
  let U : Set Y := s₁ '' O
  have hU : IsOpen U := hY.isOpen_image hY.isOpen₁ subset_rfl
  -- the homeomorphism of `O` and `U`
  let f : C(O, Y) := ⟨fun x ↦ s₁ x, hY.isOpenEmbedding₁.continuous⟩
  have hfU : range f = U := by
    rw [← image_univ, show (univ : Set O) = Subtype.val ⁻¹' O from (by ext x; simp),
      show (⇑f : O → Y) = s₁ ∘ Subtype.val from rfl, image_comp, Subtype.image_preimage_coe,
      inter_self]
  let F : O ≃ₜ U := hY.isOpenEmbedding₁.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfU)
  have hF : ∀ x : O, (F x : Y) = s₁ x := fun x ↦ rfl
  -- the restriction to `U` is zero
  have h1 : absPull f (i + 1) x = 0 := by
    let G : f.Homotopy (ι.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
      { toFun := fun q ↦ f ⟨D (q.1, q.2), hμ.mapsTo hc q.1 q.2.2⟩
        continuous_toFun := f.continuous.comp ((hμ.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
        map_zero_left := fun x ↦ congrArg s₁ (hμ.apply_zero x)
        map_one_left := fun x ↦ (congrArg s₁ (hμ.apply_one x)).trans (hι x).symm }
    rw [absPull_eq_of_homotopy G, ← absPull_absPull, hx, map_zero]
  have h2 : absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y)) (i + 1) x = 0 := by
    refine (bijective_absPull_homeomorph (k := k) F (i + 1)).1 ?_
    rw [map_zero, absPull_absPull]
    exact h1
  obtain ⟨y, hy⟩ := (absPull_val_eq_zero_iff U (i + 1) x).1 h2
  -- the restriction to the handle
  let g : C(E, Y) := ⟨s₂, hY.isOpenEmbedding₂.continuous⟩
  have hgU : MapsTo g (overlap e) U := fun p hp ↦ ⟨_, hY.mapsTo hp, hY.glue p hp⟩
  have hb : Bijective (pairPull (k := k) g hgU (i + 1)) := by
    have h3 : ∀ V : Set Y, Vᶜ = U → ∀ h : MapsTo g (overlap e) Vᶜ,
        Bijective (pairPull (k := k) g h (i + 1)) := fun V hV h ↦ by
      refine bijective_pairPull_of_isOpenEmbedding (e := g) hY.isOpenEmbedding₂
        (isOpen_compl_iff.1 (hV ▸ hU)) (fun z hz ↦ ?_) h (fun p hp ↦ ?_) (i + 1)
      · rcases hY.cover z with ⟨x, hx, rfl⟩ | h
        · exact ((hV ▸ ⟨x, hx, rfl⟩ : s₁ x ∈ Vᶜ) hz).elim
        · exact h
      · obtain ⟨x, hx, hxp⟩ := (hV ▸ hp : g p ∈ U)
        exact hY.mem_of_eq x hx p hxp
    have h4 := h3 Uᶜ (compl_compl U)
    rw [compl_compl U] at h4
    exact h4 hgU
  have : Subsingleton (AbsH k E (i + 1)) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace _ _ _ _ i.succ_ne_zero)
  obtain ⟨w, hw⟩ := exists_connecting_eq (overlap e) (a := pairPull g hgU (i + 1) y)
    (Subsingleton.elim _ _)
  -- the classes of the overlap are restrictions
  obtain ⟨z, G, hG, hG1, hz, hG0⟩ := exists_contraction e
  let r : C(overlap e, U) := ⟨hgU.restrict, g.continuous.restrict hgU⟩
  let l : C(U, overlap e) := ⟨fun u ↦ z (κ (F.symm u)), by fun_prop⟩
  have hl : ∀ p, l (r p) = G (0, p) := by
    rintro ⟨p, b, hb, hp⟩
    rw [hG0 b _ hb]
    have hpO : p ∈ overlap e := ⟨b, hb, hp⟩
    have h3 : r ⟨p, hpO⟩ = F ⟨_, hY.mapsTo hpO⟩ := Subtype.ext (hY.glue p hpO).symm
    change z (κ (F.symm (r ⟨p, hpO⟩))) = _
    rw [h3, F.symm_apply_apply]
    refine congrArg z ?_
    change κ (attach e _ p) = b
    rw [attach_eq hb, hκ]
  let K : (l.comp r).Homotopy (ContinuousMap.id (overlap e)) :=
    { toFun := G
      continuous_toFun := hG
      map_zero_left := fun p ↦ (hl p).symm
      map_one_left := hG1 }
  have hw' : absPull r i (absPull l i w) = w := by
    rw [absPull_absPull, absPull_eq_of_homotopy K, absPull_id]
  have h4 : connecting U i (absPull l i w) = y := by
    refine hb.1 ?_
    rw [pairPull_connecting_field, ← hw]
    exact congrArg _ hw'
  rw [← hy, ← h4, toAbs_connecting]

end Push

end TopComb.FixedSetClosing
