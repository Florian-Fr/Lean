module

public import TopComb.Unknot.LMLHudson
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# A relative unknotting move on the complementary product

For embeddings of `D^(k+1) × S^(p−1)` into a ball, agreement on the source boundary can be
extended to agreement on an entire meridional disk by an ambient PL homeomorphism fixed on the
ambient boundary. This first handle move uses only the unknotting theorem for proper balls.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

variable {k p n : ℕ}

/-- The point of a meridian indexed by `θ` in the sphere factor. -/
abbrev meridianPoint (θ : sphere (0 : Fin p → ℝ) 1)
    (x : closedBall (0 : Fin (k + 1) → ℝ) 1) : complementaryProduct k p :=
  ⟨(x, θ), x.2, θ.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B X Y : Set E}

/-- Restrict a proper parametrization of the complementary product to one meridional disk, with
the induced parametrization and the intrinsic boundary of its image. -/
theorem exists_meridianBall (hB : IsPLBallE n B) (hX : X ⊆ B)
    (i : PLEquiv (complementaryProduct k p) X)
    (proper : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (θ : sphere (0 : Fin p → ℝ) 1) :
    ∃ (M : Set E) (m : PLEquiv (closedBall (0 : Fin (k + 1) → ℝ) 1) M),
      IsProperBallPair n (k + 1) B M ∧
        ∀ x, (m.toHomeomorph x : E) = i.toHomeomorph (meridianPoint θ x) := by
  let D := closedBall (0 : Fin (k + 1) → ℝ) 1
  obtain ⟨f, _, hf, _, hfe, _⟩ := i.exists_maps
  let s := fun x : Fin (k + 1) → ℝ => (x, θ.val)
  have hs : TauCeti.IsPLOn s D := (isPLOn_id D).prodMk
    (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ θ.val) D)
  have he (x : D) : f (s x) = i.toHomeomorph (meridianPoint θ x) := hfe (meridianPoint θ x)
  have hinj : InjOn (f ∘ s) D := by
    intro x hx y hy hxy
    have h := i.toHomeomorph.injective (Subtype.ext
      (((he ⟨x, hx⟩).symm.trans hxy).trans (he ⟨y, hy⟩)))
    exact congrArg (fun z : complementaryProduct k p => z.val.1) h
  let m := PLEquiv.ofInjOn' (isCell_closedBall (k + 1)).isCompactPolyhedron
    (hf.comp hs (fun _ hx => ⟨hx, θ.2⟩)) hinj rfl
  have hm (x : D) : (m.toHomeomorph x : E) = i.toHomeomorph (meridianPoint θ x) :=
    (PLEquiv.ofInjOn'_apply _ _ _ _ x).trans (he x)
  have hb (x : D) : (m.toHomeomorph x : E) ∈ plBoundary n B ↔ x.val ∈ sphere 0 1 := by
    rw [hm]
    exact proper _
  refine ⟨_, m, ⟨⟨hB, (isPLBall_closedBall _).of_plEquiv m, ?_⟩, ?_⟩, hm⟩
  · rintro _ ⟨x, hx, rfl⟩
    change f (s x) ∈ B
    rw [he ⟨x, hx⟩]
    exact hX (i.toHomeomorph (meridianPoint θ ⟨x, hx⟩)).2
  · rw [m.plBoundary_target (isPLBall_closedBall _), plBoundary_closedBall]
    ext y
    constructor
    · rintro ⟨hy, hyb⟩
      let x := m.toHomeomorph.symm ⟨y, hy⟩
      have ex : (m.toHomeomorph x : E) = y := congrArg Subtype.val (m.toHomeomorph.apply_symm_apply _)
      exact ⟨x, (hb x).1 (ex ▸ hyb), ex.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(m.toHomeomorph x).2, (hb x).2 hx⟩

/-- A boundary-fixing ambient move matching two embeddings on the entire disk over any chosen
point of the sphere. It applies whenever that disk has codimension at least three. -/
theorem exists_match_meridian_of_unknot (hB : IsPLBallE n B) (codim : k + 1 + 3 ≤ n)
    (unknot : UnknotBallStmt (k + 1)) (hX : X ⊆ B) (hY : Y ⊆ B)
    (i : PLEquiv (complementaryProduct k p) X) (j : PLEquiv (complementaryProduct k p) Y)
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z)
    (θ : sphere (0 : Fin p → ℝ) 1) :
    ∃ U : PLEquiv B B,
      (∀ y : B, (y : E) ∈ plBoundary n B → U.toHomeomorph y = y) ∧
        ∀ x, (U.toHomeomorph ⟨i.toHomeomorph (meridianPoint θ x),
          hX (i.toHomeomorph (meridianPoint θ x)).2⟩ : E) = j.toHomeomorph (meridianPoint θ x) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨M, m, hM, hm⟩ := exists_meridianBall hB hX i hi θ
  obtain ⟨N, n', hN, hn⟩ := exists_meridianBall hB hY j hj θ
  let g := m.symm.trans n'
  have stdM := unknot (a + 1) codim E _ _ hM
  have stdN := unknot (a + 1) codim E _ _ hN
  obtain ⟨U, hUb, hUm⟩ := extendBoundaryAndBall (Nat.zero_lt_succ _) (by omega) stdM stdN
    (PLEquiv.refl _) g (by
      intro y hy hyb
      let x := m.toHomeomorph.symm ⟨y, hy⟩
      have ey : (m.toHomeomorph x : E) = y := congrArg Subtype.val (m.toHomeomorph.apply_symm_apply _)
      have ei : (i.toHomeomorph (meridianPoint θ x) : E) = y := (hm x).symm.trans ey
      have hx := (hi (meridianPoint θ x)).1 (ei ▸ hyb)
      exact (hn x).trans ((agree _ hx).symm.trans ei))
  refine ⟨U, fun y hy => Subtype.ext (hUb _ hy), fun x => ?_⟩
  calc
    _ = (U.toHomeomorph ⟨m.toHomeomorph x, hM.1.2.2 (m.toHomeomorph x).2⟩ : E) :=
      congrArg (fun y : B => (U.toHomeomorph y : E)) (Subtype.ext (hm x).symm)
    _ = g.toHomeomorph (m.toHomeomorph x) := hUm _ _
    _ = n'.toHomeomorph x := congrArg (fun z => (n'.toHomeomorph z : E)) (m.toHomeomorph.symm_apply_apply x)
    _ = _ := hn x

end TopComb.MW.LML
