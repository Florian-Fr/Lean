module

public import TopComb.FixedSetClosing.UnionStep

@[expose] public section

/-!
# Unions of several copies of a manifold with a cylindrical end

Let `V` be a connected manifold with a cylindrical end `c_V` over `S_V`, and let `χ : ℝᵈ → S_V` be a
chart. `TopComb.FixedSetClosing.IsPieceUnion` describes a connected manifold `P` with a cylindrical
end that contains disjoint copies of `V`. The orientations of these copies correspond to each other,
and the cohomology of `P` in positive degrees is detected on them. The union of `P` and `V` along a
one-handle is again such a manifold (`TopComb.FixedSetClosing.IsPieceUnion.step`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V S_V P S Y S' : Type} [TopologicalSpace V] [T2Space V] [ChartedSpace E V] [TopologicalSpace S_V]
  [ChartedSpace (Euc d) S_V] [TopologicalSpace P] [T2Space P] [ChartedSpace E P]
  [TopologicalSpace S] [ChartedSpace (Euc d) S] [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [TopologicalSpace S'] [ChartedSpace (Euc d) S'] {κ : Type}

/-- **A union of copies `u_i(V)` of `V`**, with an end `c` over `S`: the cohomology of `P` in
positive degrees is detected on the copies, and an orientation of `P` that corresponds to an
orientation of `V` in the charts `ψ` of `S` and `χ` of `S_V` restricts to this orientation on each
copy. -/
structure IsPieceUnion (e : E ≃L[ℝ] ℝ × Euc d) (c_V : ℝ × S_V → V) (χ : Euc d → S_V)
    (c : ℝ × S → P) (ψ : Euc d → S) (u : κ → V → P) : Prop where
  connected : ConnectedSpace P
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (u i)
  injective : ∀ i, Injective (u i)
  eq_of_eq : ∀ i i' x x', u i x = u i' x' → i = i'
  eq_zero : ∀ (k : Type) [Field k] (q : ℕ) (f : κ → C(V, P)), (∀ i, ⇑(f i) = u i) →
    ∀ x : AbsH k P (q + 1), (∀ i, absPull (f i) (q + 1) x = 0) → x = 0
  comap_eq : ∀ (o : HomologicalOrientation P E (finrank ℝ E))
    (o' : HomologicalOrientation V E (finrank ℝ E)) (h : IsOpenEmbedding (endChart e c ψ))
    (h' : IsOpenEmbedding (endChart e c_V χ)), o.comap h = o'.comap h' →
    ∀ i (hi : IsOpenEmbedding (u i)), o.comap hi = o'

variable {e : E ≃L[ℝ] ℝ × Euc d} {c_V : ℝ × S_V → V} {χ φ : Euc d → S_V} {c : ℝ × S → P}
  {ψ : Euc d → S} {u : κ → V → P}

omit [TopologicalSpace S_V] [ChartedSpace (Euc d) S_V] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] in
theorem IsPieceUnion.isOpenEmbedding (h : IsPieceUnion e c_V χ c ψ u) (i : κ) :
    IsOpenEmbedding (u i) :=
  (h.isLocalDiffeomorph i).isLocalHomeomorph.isOpenEmbedding_of_injective (h.injective i)

omit [TopologicalSpace S_V] [ChartedSpace (Euc d) S_V] in
/-- One copy of `V`. -/
theorem isPieceUnion_self [ConnectedSpace V] :
    IsPieceUnion e c_V χ c_V χ fun (_ : Unit) ↦ (id : V → V) where
  connected := inferInstance
  isLocalDiffeomorph _ := (Diffeomorph.refl 𝓘(ℝ, E) V ∞).isLocalDiffeomorph
  injective _ := injective_id
  eq_of_eq _ _ _ _ _ := rfl
  eq_zero k _ q f hf x hx := by
    have h1 : f () = .id V := ContinuousMap.ext fun x ↦ congrFun (hf ()) x
    have h2 := hx ()
    rwa [h1, absPull_id] at h2
  comap_eq o o' h h' hoo' _ _ := by
    rw [HomologicalOrientation.comap_id]
    exact comap_injective h hoo'

omit [TopologicalSpace S'] [ChartedSpace (Euc d) S'] in
/-- **The union with one more copy of `V`.** -/
theorem IsPieceUnion.step [ConnectedSpace V] (h : IsPieceUnion e c_V χ c ψ u) {j : S_V → S'}
    {c' : ℝ × S' → Y} {u₁ : P → Y} {u₂ : V → Y} (hY : IsBandSum e c c_V ψ φ j c' u₁ u₂)
    {H : P → ℝ} {H_V : V → ℝ} (hc : IsCylinderEnd d E c H) (hc_V : IsCylinderEnd d E c_V H_V)
    (hψ : IsOpenEmbedding ψ) (hχ : IsOpenEmbedding χ) (hφ : IsOpenEmbedding φ)
    (hd : Disjoint (range χ) (range φ))
    (hχφ : ∀ (o : HomologicalOrientation V E (finrank ℝ E))
      (h₁ : IsOpenEmbedding (endChart e c_V χ)) (h₂ : IsOpenEmbedding (endChart e c_V φ)),
      o.comap h₁ = o.comap h₂) :
    IsPieceUnion e c_V χ c' (j ∘ χ) fun i : Option κ ↦ i.elim u₂ fun i ↦ u₁ ∘ u i := by
  have o₁ : IsOpenEmbedding u₁ :=
    hY.isLocalDiffeomorph₁.isLocalHomeomorph.isOpenEmbedding_of_injective hY.injective₁
  have o₂ : IsOpenEmbedding u₂ :=
    hY.isLocalDiffeomorph₂.isLocalHomeomorph.isOpenEmbedding_of_injective hY.injective₂
  refine ⟨hY.connected, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact hY.isLocalDiffeomorph₂
    · exact fun x ↦ (h.isLocalDiffeomorph i x).comp (hg := hY.isLocalDiffeomorph₁ _)
  · rintro (_ | i)
    · exact hY.injective₂
    · exact hY.injective₁.comp (h.injective i)
  · rintro (_ | i) (_ | i') x x' hx
    · rfl
    · exact (hY.ne _ _ hx.symm).elim
    · exact (hY.ne _ _ hx).elim
    · exact congrArg some (h.eq_of_eq i i' x x' (hY.injective₁ hx))
  · intro k _ q f hf x hx
    refine hY.eq_zero k q ⟨u₁, o₁.continuous⟩ (f none) rfl (hf none) x ?_ (hx none)
    refine h.eq_zero k q (fun i ↦ ⟨u i, (h.isOpenEmbedding i).continuous⟩) (fun _ ↦ rfl) _
      fun i ↦ ?_
    rw [absPull_absPull]
    have h1 := hx (some i)
    rwa [show f (some i) = (⟨u₁, o₁.continuous⟩ : C(P, Y)).comp
      ⟨u i, (h.isOpenEmbedding i).continuous⟩ from
        ContinuousMap.ext fun x ↦ congrFun (hf (some i)) x] at h1
  · intro o o' h₁ h₂ hoo'
    have k₂ := hc_V.isOpenEmbedding_endChart e hφ
    have h3 : o.comap o₂ = o' := by
      have : Nonempty E := inferInstance
      refine comap_injective h₂ ?_
      exact (hY.comap_eq_end o o₂ χ hχ hd h₂ h₁).symm.trans hoo'
    have h4 : (o.comap o₁).comap (hc.isOpenEmbedding_endChart e hψ) = o'.comap h₂ := by
      rw [hY.comap_eq o o₁ o₂ (hc.isOpenEmbedding_endChart e hψ) k₂, h3]
      exact (hχφ o' h₂ k₂).symm
    rintro (_ | i) hi
    · exact h3
    · have h5 := h.comap_eq (o.comap o₁) o' _ h₂ h4 i (h.isOpenEmbedding i)
      rw [HomologicalOrientation.comap_comap] at h5
      exact h5

omit [T2Space P] [ChartedSpace E P] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  [TopologicalSpace P] in
/-- The charts `χ ∘ β` of the end, for parametrizations `β` of balls, give the same orientation. -/
theorem comap_endChart_ballParam {H_V : V → ℝ} (hc : IsCylinderEnd d E c_V H_V)
    (hχ : IsOpenEmbedding χ) (a b : Euc d) (o : HomologicalOrientation V E (finrank ℝ E))
    (h₁ : IsOpenEmbedding (endChart e c_V (χ ∘ ballParam a 1)))
    (h₂ : IsOpenEmbedding (endChart e c_V (χ ∘ ballParam b 1))) : o.comap h₁ = o.comap h₂ := by
  have h0 := hc.isOpenEmbedding_endChart e hχ
  have key : ∀ (a : Euc d) (h : IsOpenEmbedding (endChart e c_V (χ ∘ ballParam a 1))),
      o.comap h = o.comap h0 := fun a h ↦ by
    refine Eq.trans ?_ (comap_prodMap_ballParam e rfl a (o.comap h0))
    rw [HomologicalOrientation.comap_comap]
    refine o.comap_congr _ _ (funext fun p ↦ ?_)
    change c_V ((e p).1, χ (ballParam a 1 (e p).2)) =
      c_V ((e (conj e _ p)).1, χ (e (conj e _ p)).2)
    rw [apply_conj]
    rfl
  exact (key a h₁).trans (key b h₂).symm

end TopComb.FixedSetClosing
