module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TopComb.Homotopy.Backport.UnreducedSuspension
public import TopComb.SimplicialTopology.BallQuotient
public import TopComb.SimplicialTopology.JoinRealization

/-!
# Cones, suspensions and joins of balls

* `coneHomeomorph`: the join of a space `X` with a point is the cone `X × [0, 1] / X × {1}`.
* `suspensionHomeomorph`: the join of a space `X` with a discrete space with two points is the
  suspension, the quotient of `X × [0, 1]` in which `X × {0}` and `X × {1}` are collapsed to two
  points.
* `coneRealizationHomeomorph`, `suspensionRealizationHomeomorph`: the realizations of the join of a
  simplicial complex `K` with one vertex and with two vertices without an edge are homeomorphic to
  the cone and to the suspension of the realization of `K`. The complex `K` has at least one vertex
  and is otherwise arbitrary.
* `nonempty_ballJoinSphereHomeomorph`, `nonempty_ballJoinBallHomeomorph`: the joins `B^a * S^b` and
  `B^a * B^b` are homeomorphic to `B^(a+b+1)`. For two spheres see
  `TopComb.QuotientJoin.sphereHomeomorph`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, (9.4), (9.5) and (9.10).
-/

@[expose] public section

noncomputable section

open Metric Topology Set unitInterval

namespace TopComb.SimplicialTopology

/-! ### Cones and suspensions of spaces -/

section Spaces

variable (X : Type*) [TopologicalSpace X]

/-- The cone over `X`: the quotient of `X × [0, 1]` by `X × {1}`. -/
abbrev TopologicalCone : Type _ := SubspaceQuotient {p : X × I | p.2 = 1}

/-- The map from the cone to the join with a point that sends the class of `(x, t)` to the point
with the parameter `1 - t` on the segment from the added point to `x`. -/
def coneToJoin : TopologicalCone X → QuotientJoin X Unit :=
  Quotient.lift (s := subspaceSetoid {p : X × I | p.2 = 1})
    (fun p => QuotientJoin.mk (p.1, (), symm p.2)) (by
      rintro ⟨x, s⟩ ⟨y, t⟩ (h | ⟨hs, ht⟩)
      · rw [h]
      · have hs : s = 1 := hs
        have ht : t = 1 := ht
        simp only [hs, ht, symm_one]
        exact QuotientJoin.mk_zero _ _ _)

theorem isHomeomorph_coneToJoin : IsHomeomorph (coneToJoin X) := by
  let e : X × I ≃ₜ X × Unit × I :=
    (Homeomorph.refl X).prodCongr (symmHomeomorph.trans (Homeomorph.uniqueProd Unit I).symm)
  have hq : IsQuotientMap fun p : X × I => (QuotientJoin.mk (p.1, (), symm p.2) :
      QuotientJoin X Unit) := QuotientJoin.isQuotientMap_mk.comp e.isQuotientMap
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp
    (SubspaceQuotient.isQuotientMap_mk _).continuous (hq.continuous.quotient_lift _) hq, ?_⟩
  intro z w h
  obtain ⟨⟨x, s⟩, rfl⟩ := (SubspaceQuotient.isQuotientMap_mk _).surjective z
  obtain ⟨⟨y, t⟩, rfl⟩ := (SubspaceQuotient.isQuotientMap_mk _).surjective w
  refine SubspaceQuotient.mk_eq_mk_iff.2 ?_
  rcases QuotientJoin.mk_eq_mk_iff.1 h with h | h | h
  · simp only [Prod.mk.injEq, symm_inj, true_and] at h
    exact Or.inl (Prod.ext h.1 h.2)
  · exact Or.inr ⟨symm_eq_zero.1 h.1, symm_eq_zero.1 h.2.1⟩
  · simp only [symm_eq_one] at h
    exact Or.inl (Prod.ext h.2.2 (h.1.trans h.2.1.symm))

/-- The join of a space with a point is the cone over the space. -/
def coneHomeomorph : TopologicalCone X ≃ₜ QuotientJoin X Unit :=
  (isHomeomorph_coneToJoin X).homeomorph

/-- The height in the suspension of the point with the parameter `t` on the segment that ends at
one of the two suspension points. -/
def suspensionHeight (p : Fin 2 × I) : I :=
  if p.1 = 0 then ⟨p.2 / 2, by have := p.2.2.1; positivity, by have := p.2.2.2; linarith⟩
  else ⟨1 - p.2 / 2, by have := p.2.2.2; linarith, by have := p.2.2.1; linarith⟩

theorem coe_suspensionHeight_zero (t : I) : (suspensionHeight (0, t) : ℝ) = t / 2 := rfl

theorem coe_suspensionHeight_one (t : I) : (suspensionHeight (1, t) : ℝ) = 1 - t / 2 := rfl

theorem continuous_suspensionHeight : Continuous suspensionHeight := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  fin_cases i
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Continuous.subtype_mk (by fun_prop) _

theorem suspensionHeight_surjective : Function.Surjective suspensionHeight := by
  intro u
  have h0 := u.2.1
  have h1 := u.2.2
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · refine ⟨(0, ⟨2 * u, by linarith, by linarith⟩), Subtype.ext ?_⟩
    rw [coe_suspensionHeight_zero]
    ring
  · refine ⟨(1, ⟨2 - 2 * u, by linarith, by linarith⟩), Subtype.ext ?_⟩
    rw [coe_suspensionHeight_one]
    ring

variable {X}

/-- The map `(x, i, t) ↦ [x, suspensionHeight (i, t)]` has the same fibres as the quotient map of
the join. -/
theorem suspension_mk_eq_iff (p q : X × Fin 2 × I) :
    TauCeti.UnreducedSuspension.mk X (p.1, suspensionHeight p.2) =
      TauCeti.UnreducedSuspension.mk X (q.1, suspensionHeight q.2) ↔
        QuotientJoin.mk p = QuotientJoin.mk q := by
  obtain ⟨x, i, t⟩ := p
  obtain ⟨x', j, t'⟩ := q
  have h0 := t.2.1
  have h1 := t.2.2
  have h0' := t'.2.1
  have h1' := t'.2.2
  have key : ∀ (a b : ℝ), a = b → a - b = 0 := fun a b h => sub_eq_zero.2 h
  rw [TauCeti.UnreducedSuspension.mk_eq_mk_iff, QuotientJoin.mk_eq_mk_iff]
  simp only [Prod.mk.injEq, ne_eq, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, coe_suspensionHeight_zero, coe_suspensionHeight_one,
      zero_ne_one, one_ne_zero, false_and, and_false, false_or, true_and, Fin.isValue]
  · constructor
    · rintro ⟨h, h2⟩
      have ht : (t : ℝ) = t' := by linarith
      by_cases h3 : (t : ℝ) = 0
      · exact Or.inr (Or.inl ⟨h3, ht ▸ h3, trivial⟩)
      · exact Or.inl ⟨h2 (fun h => h3 (by linarith)) (fun h => by linarith), ht⟩
    · rintro (⟨h, h2⟩ | ⟨h, h2, -⟩ | ⟨h, h2, h3⟩)
      · exact ⟨by rw [h2], fun _ _ => h⟩
      · exact ⟨by rw [h, h2], fun h3 => (h3 (by rw [h]; ring)).elim⟩
      · exact ⟨by rw [h, h2], fun _ _ => h3⟩
  · constructor
    · rintro ⟨h, h2⟩
      have ht : (t : ℝ) = 1 := by linarith
      exact ⟨ht, by linarith, h2 (fun h => by linarith) fun h => by linarith⟩
    · rintro ⟨h, h2, h3⟩
      exact ⟨by rw [h, h2]; ring, fun _ _ => h3⟩
  · constructor
    · rintro ⟨h, h2⟩
      have ht : (t : ℝ) = 1 := by linarith
      exact ⟨ht, by linarith, h2 (fun h => by linarith) fun h => by linarith⟩
    · rintro ⟨h, h2, h3⟩
      exact ⟨by rw [h, h2]; ring, fun _ _ => h3⟩
  · constructor
    · rintro ⟨h, h2⟩
      have ht : (t : ℝ) = t' := by linarith
      by_cases h3 : (t : ℝ) = 0
      · exact Or.inr (Or.inl ⟨h3, ht ▸ h3, trivial⟩)
      · exact Or.inl ⟨h2 (fun h => by linarith) (fun h => h3 (by linarith)), ht⟩
    · rintro (⟨h, h2⟩ | ⟨h, h2, -⟩ | ⟨h, h2, h3⟩)
      · exact ⟨by rw [h2], fun _ _ => h⟩
      · exact ⟨by rw [h, h2], fun _ h3 => (h3 (by rw [h]; ring)).elim⟩
      · exact ⟨by rw [h, h2], fun _ _ => h3⟩

variable (X)

/-- The map from the join with two points to the suspension. -/
def joinToSuspension : QuotientJoin X (Fin 2) → TauCeti.UnreducedSuspension X :=
  Quotient.lift (s := joinSetoid X (Fin 2))
    (fun p => TauCeti.UnreducedSuspension.mk X (p.1, suspensionHeight p.2))
    fun p q h => (suspension_mk_eq_iff p q).2 (Quotient.sound h)

theorem isHomeomorph_joinToSuspension : IsHomeomorph (joinToSuspension X) := by
  have hq : IsQuotientMap (Prod.map id suspensionHeight : X × Fin 2 × I → X × I) :=
    ((isProperMap_id (X := X)).prodMap
      continuous_suspensionHeight.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap continuous_suspensionHeight)
        (Function.surjective_id.prodMap suspensionHeight_surjective)
  have hq' : IsQuotientMap fun p : X × Fin 2 × I =>
      TauCeti.UnreducedSuspension.mk X (p.1, suspensionHeight p.2) :=
    TauCeti.UnreducedSuspension.isQuotientMap_mk.comp hq
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨IsQuotientMap.of_comp
    QuotientJoin.continuous_mk (hq'.continuous.quotient_lift _) hq', fun z w h => ?_⟩
  obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  obtain ⟨q, rfl⟩ := QuotientJoin.exists_mk w
  exact (suspension_mk_eq_iff p q).1 h

/-- The join of a space with the discrete space with two points is the suspension of the space. -/
def suspensionHomeomorph : TauCeti.UnreducedSuspension X ≃ₜ QuotientJoin X (Fin 2) :=
  (isHomeomorph_joinToSuspension X).homeomorph.symm

end Spaces

/-! ### Cones and suspensions of simplicial complexes -/

section Complexes

open AbstractSimplicialComplex

variable {V : Type*} (K : AbstractSimplicialComplex V) [Nonempty V]

instance locallyCompactSpace_realization_bot (ι : Type*) :
    LocallyCompactSpace (⊥ : AbstractSimplicialComplex ι).Realization :=
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  (realizationBotHomeomorph (ι := ι)).isClosedEmbedding.locallyCompactSpace

/-- The cone of a simplicial complex `K`, the join of `K` with a complex with one vertex: its
realization is homeomorphic to the cone over the realization of `K`. -/
def coneRealizationHomeomorph :
    (K.join (⊥ : AbstractSimplicialComplex Unit)).Realization ≃ₜ TopologicalCone K.Realization :=
  (joinRealizationHomeomorphRight K (⊥ : AbstractSimplicialComplex Unit)).symm.trans
    ((QuotientJoin.congr (Homeomorph.refl _) realizationBotHomeomorph).trans
      (coneHomeomorph K.Realization).symm)

/-- The suspension of a simplicial complex `K`, the join of `K` with a complex with two vertices
and no edge: its realization is homeomorphic to the suspension of the realization of `K`. -/
def suspensionRealizationHomeomorph :
    (K.join (⊥ : AbstractSimplicialComplex (Fin 2))).Realization ≃ₜ
      TauCeti.UnreducedSuspension K.Realization :=
  (joinRealizationHomeomorphRight K (⊥ : AbstractSimplicialComplex (Fin 2))).symm.trans
    ((QuotientJoin.congr (Homeomorph.refl _) realizationBotHomeomorph).trans
      (suspensionHomeomorph K.Realization).symm)

end Complexes

/-! ### Joins of balls -/

section Balls

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A continuous map from `X × Y × [0, 1]` to a Hausdorff space whose fibres are those of the
quotient map of the join is, for compact `X` and `Y`, a homeomorphism from the join to its image. -/
theorem nonempty_joinHomeomorph_range {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z] {f : X × Y × I → Z}
    (hf : Continuous f) (h : ∀ p q, f p = f q ↔ QuotientJoin.mk p = QuotientJoin.mk q) :
    Nonempty (QuotientJoin X Y ≃ₜ range f) := by
  let k : QuotientJoin X Y → Z := Quotient.lift (s := joinSetoid X Y) f
    fun p q hpq => (h p q).2 (Quotient.sound hpq)
  have hk : Continuous k := hf.quotient_lift _
  have hi : Function.Injective k := by
    intro z w hzw
    obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    obtain ⟨q, rfl⟩ := QuotientJoin.exists_mk w
    exact (h p q).1 hzw
  have : CompactSpace (QuotientJoin X Y) :=
    QuotientJoin.isQuotientMap_mk.surjective.compactSpace QuotientJoin.continuous_mk
  have hr : range k = range f := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk w
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨QuotientJoin.mk p, rfl⟩
  exact ⟨(hk.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

private theorem exists_eq_smul_closedBall {u : E} {t : ℝ} (ht : ‖u‖ ≤ t) :
    ∃ x : closedBall (0 : E) 1, t • x.1 = u := by
  rcases (norm_nonneg u |>.trans ht).eq_or_lt with h | h
  · refine ⟨⟨0, by simp⟩, ?_⟩
    rw [← h, norm_le_zero_iff] at ht
    simp [ht]
  · refine ⟨⟨t⁻¹ • u, ?_⟩, by simp [smul_smul, h.ne']⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h),
      inv_mul_le_one₀ h]
    exact ht

/-- The join of the unit ball of `E` and the unit sphere of `F` is homeomorphic to the unit ball
of the product `E × F` for the norm `|u| + |v|`. -/
theorem nonempty_ballJoinSphere [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nontrivial F] :
    Nonempty (QuotientJoin (closedBall (0 : E) 1) (sphere (0 : F) 1) ≃ₜ
      {p : E × F | ‖p.1‖ + ‖p.2‖ ≤ 1}) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  let f : closedBall (0 : E) 1 × sphere (0 : F) 1 × I → E × F :=
    fun p => ((p.2.2 : ℝ) • p.1.1, (1 - (p.2.2 : ℝ)) • p.2.1.1)
  have hf : Continuous f := by fun_prop
  have hn : ∀ p, ‖(f p).2‖ = 1 - p.2.2 := fun p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.1.2, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 p.2.2.2.2)]
  have h : ∀ p q, f p = f q ↔ QuotientJoin.mk p = QuotientJoin.mk q := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩
    constructor
    · intro h
      have ht : t = t' := by
        have := congrArg (fun z : E × F => ‖z.2‖) h
        simp only [hn] at this
        exact Subtype.ext (by linarith)
      subst ht
      have h1 : (t : ℝ) • x.1 = (t : ℝ) • x'.1 := congrArg Prod.fst h
      have h2 : (1 - (t : ℝ)) • y.1 = (1 - (t : ℝ)) • y'.1 := congrArg Prod.snd h
      rw [QuotientJoin.mk_eq_mk_iff]
      by_cases h0 : t = 0
      · refine Or.inr (Or.inl ⟨h0, h0, Subtype.ext ?_⟩)
        simpa [h0] using h2
      · have hx : x = x' := Subtype.ext (smul_right_injective E
          (fun h => h0 (Subtype.ext h) : (t : ℝ) ≠ 0) h1)
        by_cases h3 : t = 1
        · exact Or.inr (Or.inr ⟨h3, h3, hx⟩)
        · have hy : y = y' := Subtype.ext (smul_right_injective F
            (fun h => h3 (Subtype.ext (sub_eq_zero.1 h).symm) : (1 - (t : ℝ)) ≠ 0) h2)
          rw [hx, hy]
          exact Or.inl rfl
    · intro h
      rcases QuotientJoin.mk_eq_mk_iff.1 h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h]
      · dsimp only at h1 h2 h3
        simp [f, h1, h2, h3]
      · dsimp only at h1 h2 h3
        simp [f, h1, h2, h3]
  have hr : range f = {p : E × F | ‖p.1‖ + ‖p.2‖ ≤ 1} := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨p, hp⟩
      have h1 := hn p
      have h2 : ‖(f p).1‖ ≤ p.2.2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.2.2.2.1]
        exact mul_le_of_le_one_right p.2.2.2.1 (mem_closedBall_zero_iff.1 p.1.2)
      change ‖(u, v).1‖ + ‖(u, v).2‖ ≤ 1
      rw [← hp]
      linarith
    · intro h
      have h : ‖u‖ + ‖v‖ ≤ 1 := h
      have hu := norm_nonneg u
      have hv := norm_nonneg v
      obtain ⟨x, hx⟩ := exists_eq_smul_closedBall (u := u) (t := 1 - ‖v‖) (by linarith)
      obtain ⟨y, hy⟩ : ∃ y : sphere (0 : F) 1, ‖v‖ • y.1 = v := by
        by_cases hv0 : v = 0
        · obtain ⟨y, hy⟩ := NormedSpace.sphere_nonempty (x := (0 : F)) (r := 1) |>.2 zero_le_one
          exact ⟨⟨y, hy⟩, by simp [hv0]⟩
        · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
          exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hne]⟩, by simp [smul_smul, hne]⟩
      refine ⟨(x, y, ⟨1 - ‖v‖, by linarith, by linarith⟩), Prod.ext hx ?_⟩
      change (1 - (1 - ‖v‖)) • y.1 = v
      rw [sub_sub_cancel, hy]
  exact (nonempty_joinHomeomorph_range hf h).map fun e => e.trans (Homeomorph.setCongr hr)

/-- The join of the unit balls of `E` and `F` is homeomorphic to the set of the points `(u, v, t)`
of `E × F × ℝ` with `|u| ≤ t` and `|v| ≤ 1 - t`. -/
theorem nonempty_ballJoinBall [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    Nonempty (QuotientJoin (closedBall (0 : E) 1) (closedBall (0 : F) 1) ≃ₜ
      {p : E × F × ℝ | ‖p.1‖ ≤ p.2.2 ∧ ‖p.2.1‖ ≤ 1 - p.2.2}) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  let f : closedBall (0 : E) 1 × closedBall (0 : F) 1 × I → E × F × ℝ :=
    fun p => ((p.2.2 : ℝ) • p.1.1, (1 - (p.2.2 : ℝ)) • p.2.1.1, p.2.2)
  have hf : Continuous f := by fun_prop
  have h : ∀ p q, f p = f q ↔ QuotientJoin.mk p = QuotientJoin.mk q := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩
    constructor
    · intro h
      have ht : t = t' := Subtype.ext (congrArg (fun z : E × F × ℝ => z.2.2) h)
      subst ht
      have h1 : (t : ℝ) • x.1 = (t : ℝ) • x'.1 := congrArg Prod.fst h
      have h2 : (1 - (t : ℝ)) • y.1 = (1 - (t : ℝ)) • y'.1 := congrArg (fun z => z.2.1) h
      rw [QuotientJoin.mk_eq_mk_iff]
      by_cases h0 : t = 0
      · refine Or.inr (Or.inl ⟨h0, h0, Subtype.ext ?_⟩)
        simpa [h0] using h2
      · have hx : x = x' := Subtype.ext (smul_right_injective E
          (fun h => h0 (Subtype.ext h) : (t : ℝ) ≠ 0) h1)
        by_cases h3 : t = 1
        · exact Or.inr (Or.inr ⟨h3, h3, hx⟩)
        · have hy : y = y' := Subtype.ext (smul_right_injective F
            (fun h => h3 (Subtype.ext (sub_eq_zero.1 h).symm) : (1 - (t : ℝ)) ≠ 0) h2)
          rw [hx, hy]
          exact Or.inl rfl
    · intro h
      rcases QuotientJoin.mk_eq_mk_iff.1 h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h]
      · dsimp only at h1 h2 h3
        simp [f, h1, h2, h3]
      · dsimp only at h1 h2 h3
        simp [f, h1, h2, h3]
  have hr : range f = {p : E × F × ℝ | ‖p.1‖ ≤ p.2.2 ∧ ‖p.2.1‖ ≤ 1 - p.2.2} := by
    ext ⟨u, v, t⟩
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      have h0 := p.2.2.2.1
      have h1 := sub_nonneg.2 p.2.2.2.2
      constructor
      · change ‖(p.2.2 : ℝ) • p.1.1‖ ≤ p.2.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_of_le_one_right h0 (mem_closedBall_zero_iff.1 p.1.2)
      · change ‖(1 - (p.2.2 : ℝ)) • p.2.1.1‖ ≤ 1 - p.2.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
        exact mul_le_of_le_one_right h1 (mem_closedBall_zero_iff.1 p.2.1.2)
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      obtain ⟨x, hx⟩ := exists_eq_smul_closedBall h1
      obtain ⟨y, hy⟩ := exists_eq_smul_closedBall h2
      exact ⟨(x, y, ⟨t, (norm_nonneg u).trans h1, by linarith [norm_nonneg v]⟩),
        Prod.ext hx (Prod.ext hy rfl)⟩
  exact (nonempty_joinHomeomorph_range hf h).map fun e => e.trans (Homeomorph.setCongr hr)

/-- The closed unit ball `B^d` of the Euclidean space of dimension `d`. -/
abbrev Ball (d : ℕ) : Type := closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The join `B^a * S^b` is homeomorphic to `B^(a+b+1)`. -/
theorem nonempty_ballJoinSphereHomeomorph (a b : ℕ) :
    Nonempty (QuotientJoin (Ball a) (Examples.Sphere b) ≃ₜ Ball (a + b + 1)) := by
  obtain ⟨e⟩ := nonempty_ballJoinSphere (E := EuclideanSpace ℝ (Fin a))
    (F := EuclideanSpace ℝ (Fin (b + 1)))
  let S : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1))) :=
    {p | ‖p.1‖ + ‖p.2‖ ≤ 1}
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (b + 1)) =>
    ‖p.1‖ + ‖p.2‖ := by fun_prop
  have hconv : Convex ℝ S := by
    rintro ⟨u, v⟩ h ⟨u', v'⟩ h' α β hα hβ hαβ
    have h : ‖u‖ + ‖v‖ ≤ 1 := h
    have h' : ‖u'‖ + ‖v'‖ ≤ 1 := h'
    change ‖α • u + β • u'‖ + ‖α • v + β • v'‖ ≤ 1
    calc ‖α • u + β • u'‖ + ‖α • v + β • v'‖
        ≤ (‖α • u‖ + ‖β • u'‖) + (‖α • v‖ + ‖β • v'‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = α * (‖u‖ + ‖v‖) + β * (‖u'‖ + ‖v'‖) := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hα,
          Real.norm_of_nonneg hβ]
        ring
      _ ≤ α * 1 + β * 1 := by gcongr
      _ = 1 := by linarith
  have hint : (interior S).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨{p | ‖p.1‖ + ‖p.2‖ < 1}, fun p hp =>
      (show ‖p.1‖ + ‖p.2‖ ≤ 1 from le_of_lt hp), isOpen_lt hcont continuous_const, ?_⟩⟩
    change ‖(0 : EuclideanSpace ℝ (Fin a))‖ + ‖(0 : EuclideanSpace ℝ (Fin (b + 1)))‖ < 1
    simp
  have hbd : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun p hp => ?_⟩)
    have hp : ‖p.1‖ + ‖p.2‖ ≤ 1 := hp
    exact max_le (by linarith [norm_nonneg p.2]) (by linarith [norm_nonneg p.1])
  obtain ⟨e'⟩ := TauCeti.nonempty_homeomorph_closedBall_of_convex
    (F := EuclideanSpace ℝ (Fin (a + b + 1))) hconv hbd hint (by simp; ring)
  exact ⟨e.trans e'⟩

/-- The join `B^a * B^b` is homeomorphic to `B^(a+b+1)`. -/
theorem nonempty_ballJoinBallHomeomorph (a b : ℕ) :
    Nonempty (QuotientJoin (Ball a) (Ball b) ≃ₜ Ball (a + b + 1)) := by
  obtain ⟨e⟩ := nonempty_ballJoinBall (E := EuclideanSpace ℝ (Fin a))
    (F := EuclideanSpace ℝ (Fin b))
  let S : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × ℝ) :=
    {p | ‖p.1‖ ≤ p.2.2 ∧ ‖p.2.1‖ ≤ 1 - p.2.2}
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × ℝ =>
    ‖p.1‖ := by fun_prop
  have c2 : Continuous fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × ℝ =>
    p.2.2 := by fun_prop
  have c3 : Continuous fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × ℝ =>
    ‖p.2.1‖ := by fun_prop
  have c4 : Continuous fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) × ℝ =>
    1 - p.2.2 := by fun_prop
  have hcl : IsClosed S := (isClosed_le c1 c2).inter (isClosed_le c3 c4)
  have hconv : Convex ℝ S := by
    rintro ⟨u, v, t⟩ ⟨h1, h2⟩ ⟨u', v', t'⟩ ⟨h1', h2'⟩ α β hα hβ hαβ
    dsimp only at h1 h2 h1' h2'
    constructor
    · change ‖α • u + β • u'‖ ≤ α * t + β * t'
      calc ‖α • u + β • u'‖ ≤ ‖α • u‖ + ‖β • u'‖ := norm_add_le _ _
        _ = α * ‖u‖ + β * ‖u'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ _ := by gcongr
    · change ‖α • v + β • v'‖ ≤ 1 - (α * t + β * t')
      calc ‖α • v + β • v'‖ ≤ ‖α • v‖ + ‖β • v'‖ := norm_add_le _ _
        _ = α * ‖v‖ + β * ‖v'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * (1 - t) + β * (1 - t') := by gcongr
        _ = _ := by linear_combination hαβ
  have hint : (interior S).Nonempty := by
    refine ⟨(0, 0, 1 / 2), mem_interior.2 ⟨{p | ‖p.1‖ < p.2.2 ∧ ‖p.2.1‖ < 1 - p.2.2},
      fun p hp => ⟨hp.1.le, hp.2.le⟩, (isOpen_lt c1 c2).inter (isOpen_lt c3 c4), ?_⟩⟩
    constructor
    · change ‖(0 : EuclideanSpace ℝ (Fin a))‖ < 1 / 2
      simp
    · change ‖(0 : EuclideanSpace ℝ (Fin b))‖ < 1 - 1 / 2
      rw [norm_zero]
      norm_num
  have hbd : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.2 ⟨1, fun p hp => ?_⟩)
    have h1 := hp.1
    have h2 := hp.2
    have h3 := norm_nonneg p.1
    have h4 := norm_nonneg p.2.1
    exact max_le (by linarith) (max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
  obtain ⟨e'⟩ := TauCeti.nonempty_homeomorph_closedBall_of_convex
    (F := EuclideanSpace ℝ (Fin (a + b + 1))) hconv hbd hint (by simp; ring)
  exact ⟨e.trans e'⟩

end Balls

end TopComb.SimplicialTopology
