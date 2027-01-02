module

public import HypercubeHalving.Lowering
public import TopComb.MassPartition.CommonLevel

/-!
# Level sets that halve `d + 1` mass assignments

Let `φ s t`, `s² + t² = 1`, be functions on `ℝ^{m+1}` with the rules `SignRules` for changes of
signs and with null level sets. For `d + 1` mass assignments on the `(m + 1)`-dimensional subspaces
of `ℝ^d` and an `m`-dimensional subspace `L'` there are an orthonormal frame `v` of a subspace
`L ⊇ L'`, a point `(s, t)` of the unit circle and a level `b` such that `{φ s t < b}` and
`{φ s t > b}` have the same mass for all assignments, in the coordinates of `v`, or all masses on
`L` are zero (`exists_common_halving_level`).

This is the topological part of the proof of Theorem 1 of arXiv:2612.31138. The common level is from
`TopComb.MassPartition.exists_common_level`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open TopComb TopComb.MassPartition

namespace HypercubeHalving

variable {m d : ℕ}

/-- The behaviour of a family `φ s t` of functions on `ℝ^{m+1}` under changes of signs: if the
signs of `s` and of the coordinate `x₀` are changed, then the function changes its sign; if the
signs of `t` and `x₀`, or the sign of another coordinate, are changed, then the function does not
change. -/
structure SignRules (φ : ℝ → ℝ → E (m + 1) → ℝ) : Prop where
  neg_fst : ∀ s t x, φ (-s) t (flip 0 x) = -φ s t x
  neg_snd : ∀ s t x, φ s (-t) (flip 0 x) = φ s t x
  flip_succ : ∀ s t x (i : Fin (m + 1)), i ≠ 0 → φ s t (flip i x) = φ s t x

/-- The change of the sign of a vector of the frame for the signed mass of a function. -/
theorem signedMass_negAt (μ : MassAssignment (m + 1) d) (v : Stiefel (m + 1) d) (i : Fin (m + 1))
    {g : E (m + 1) → ℝ} (hg : Continuous g) :
    signedMass (μ (v.negAt i) : Measure (E (m + 1))) g =
      signedMass (μ v : Measure (E (m + 1))) fun x => g (flip i x) := by
  have key {A : Set (E (m + 1))} (hA : MeasurableSet A) :
      (μ (v.negAt i) : Measure (E (m + 1))) A =
        (μ v : Measure (E (m + 1))) {x | flip i x ∈ A} := by
    rw [← rotate_flip, μ.apply_rotate v (flip i) A hA]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => by rw [← hx]; simpa [flip_flip] using hy,
      fun hx => ⟨flip i x, hx, flip_flip i x⟩⟩
  have h1 := key (isOpen_lt continuous_const hg).measurableSet (A := {x | 0 < g x})
  have h2 := key (isOpen_lt hg continuous_const).measurableSet (A := {x | g x < 0})
  simp only [signedMass, Measure.real, h1, h2]
  rfl

/-- **A common level.** Let `φ s t` be functions on `ℝ^{m+1}` that satisfy the rules for changes of
signs and are continuous in all variables for `s² + t² = 1`, and whose level sets are null sets for
`d + 1` mass assignments on the `(m + 1)`-dimensional subspaces of `ℝ^d`. Let `L'` be a subspace of
dimension `m`. Then there are a frame `v` whose span contains `L'` and numbers `s, t` with
`s² + t² = 1` such that for some `b` the sets `{φ s t < b}` and `{φ s t > b}` have half of each of
the masses, or all masses for this frame are zero. -/
theorem exists_common_halving_level (hmd : m + 1 ≤ d) {φ : ℝ → ℝ → E (m + 1) → ℝ}
    (hφ : ContinuousOn (fun p : ℝ × ℝ × E (m + 1) => φ p.1 p.2.1 p.2.2)
      {p | p.1 ^ 2 + p.2.1 ^ 2 = 1}) (hsign : SignRules φ)
    (μ : Fin (d + 1) → MassAssignment (m + 1) d)
    (hnull : ∀ i v s t b, s ^ 2 + t ^ 2 = 1 →
      (μ i v : Measure (E (m + 1))) {x | φ s t x = b} = 0)
    (L' : Submodule ℝ (E d)) (hL' : finrank ℝ L' = m) :
    ∃ (v : Stiefel (m + 1) d) (s t : ℝ), L' ≤ LinearMap.range (frameMap v).toLinearMap ∧
      s ^ 2 + t ^ 2 = 1 ∧ ((∃ b, ∀ i,
        (μ i v : Measure (E (m + 1))).real {x | φ s t x < b} =
          (μ i v : Measure (E (m + 1))).real univ / 2 ∧
        (μ i v : Measure (E (m + 1))).real {x | b < φ s t x} =
          (μ i v : Measure (E (m + 1))).real univ / 2) ∨
        ∀ i, (μ i v : Measure (E (m + 1))).real univ = 0) := by
  have hcomp : CompactSpace (Stiefel (d + 1) (d + 1)) :=
    inferInstanceAs (CompactSpace (TauCeti.finiteOrthonormalFrame ℝ (d + 1) (d + 1)))
  have : CompactSpace (northFacing d) :=
    isCompact_iff_compactSpace.1 (isClosed_northFacing d).isCompact
  have : FirstCountableTopology (Stiefel (d + 1) (d + 1)) :=
    inferInstanceAs (FirstCountableTopology (TauCeti.finiteOrthonormalFrame ℝ (d + 1) (d + 1)))
  -- the functions in all variables
  have hψ : Continuous fun q : (northFacing d × ℝ) × E (m + 1) =>
      q.1.2 - φ (north₀ q.1.1) (north₁ q.1.1) q.2 := by
    refine continuous_fst.snd.sub (hφ.comp_continuous (f := fun q : (northFacing d × ℝ) ×
      E (m + 1) => (north₀ q.1.1, north₁ q.1.1, q.2)) ?_ fun q => north_sq hmd q.1.1)
    exact (continuous_north₀.comp continuous_fst.fst).prodMk
      ((continuous_north₁.comp continuous_fst.fst).prodMk continuous_snd)
  have hφc {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) : Continuous (φ s t) :=
    hφ.comp_continuous (f := fun x : E (m + 1) => (s, t, x))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ => hst
  let D : Fin (d + 1) → northFacing d → ℝ → ℝ := fun i p b =>
    signedMass (μ i (lower hmd p) : Measure (E (m + 1)))
      fun x => b - φ (north₀ p) (north₁ p) x
  have h0 (i p b) : (μ i (lower hmd p) : Measure (E (m + 1)))
      {x | b - φ (north₀ p) (north₁ p) x = 0} = 0 := by
    simpa only [sub_eq_zero, eq_comm] using
      hnull i (lower hmd p) (north₀ p) (north₁ p) b (north_sq hmd p)
  have hD (i) : Continuous (Function.uncurry (D i)) :=
    continuous_signedMass (T := northFacing d × ℝ)
      (μ := fun q => μ i (lower hmd q.1))
      (g := fun q x => q.2 - φ (north₀ q.1) (north₁ q.1) x)
      ((μ i).continuous_toFun.comp ((continuous_lower hmd).comp continuous_fst)) hψ
      fun q => h0 i q.1 q.2
  have hmono (i p) : Monotone (D i p) := fun b c hbc =>
    signedMass_mono _ fun x => sub_le_sub_right hbc _
  have hcb {p : northFacing d} (b : ℝ) : Continuous fun x => b - φ (north₀ p) (north₁ p) x :=
    continuous_const.sub (hφc (north_sq hmd p))
  -- a basis of `L'`
  let B := Module.finBasisOfFinrankEq ℝ L' hL'
  let q : ℕ → Fin (d + 1) → ℝ := fun j =>
    if hj : j < m then Fin.snoc (WithLp.ofLp (B ⟨j, hj⟩ : E d)) 0 else 0
  obtain ⟨p, hspan, hp⟩ : ∃ p : northFacing d,
      (∀ (i : Fin (d + 1)) (j : ℕ), i ≠ Fin.last d → j + 1 < i → p.1.vec i ⬝ᵥ q j = 0) ∧
      ((∃ b, ∀ i, D i p b = 0) ∨ (∀ i b, D i p b ≤ 0) ∨ ∀ i b, 0 ≤ D i p b) := by
    refine exists_common_level (Q := {p : northFacing d | ∀ (i : Fin (d + 1)) (j : ℕ),
      i ≠ Fin.last d → j + 1 < i → p.1.vec i ⬝ᵥ q j = 0}) negAt
      (fun j => if j = 0 then -1 else 1) ?_ ?_ D hD hmono ?_
    · simp only [ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun a _ => ((continuous_apply a).comp ((continuous_apply i).comp
        ((Z2.Stiefel.continuous_vec _ _).comp continuous_subtype_val))).mul continuous_const
    · intro f hf heq
      obtain ⟨p, hp, hq⟩ := exists_zero_northFacing q f hf
        (fun p => by simpa using heq 0 p) (fun p i hi => by simpa [hi] using heq i p)
      exact ⟨p, hq, hp⟩
    · intro i j p b
      by_cases h0 : j = 0
      · subst h0
        obtain ⟨e, e0, e1⟩ := lower_negAt_zero hmd p
        simp only [D, e, e0, e1, ↓reduceIte, neg_one_mul]
        have hc : Continuous fun x => -b - φ (-north₀ p) (north₁ p) x :=
          continuous_const.sub (hφc (by rw [neg_sq]; exact north_sq hmd p))
        rw [signedMass_negAt _ _ _ hc, ← signedMass_neg]
        congr 1
        funext x
        rw [hsign.neg_fst]
        ring
      · by_cases h1 : j = Fin.last d
        · subst h1
          obtain ⟨e, e0, e1⟩ := lower_negAt_last hmd p
          simp only [D, e, e0, e1, h0, ↓reduceIte, one_mul]
          have hc : Continuous fun x => b - φ (north₀ p) (-north₁ p) x :=
            continuous_const.sub (hφc (by rw [neg_sq]; exact north_sq hmd p))
          rw [signedMass_negAt _ _ _ hc]
          simp only [hsign.neg_snd]
        · obtain ⟨e, e0, e1⟩ := lower_negAt hmd p h0 h1
          simp only [D, e0, e1, h0, ↓reduceIte, one_mul]
          rcases e with e | ⟨l, hl, e⟩
          · rw [e]
          · rw [e, signedMass_negAt _ _ _ (hcb b)]
            simp only [hsign.flip_succ _ _ _ l hl]
  refine ⟨lower hmd p, north₀ p, north₁ p, ?_, north_sq hmd p, ?_⟩
  · intro x hx
    refine mem_range_lower hmd p x fun i hi hil => ?_
    -- the condition is linear in `x`, and it holds for the basis
    let ℓ : E d →ₗ[ℝ] ℝ := ∑ a : Fin d, p.1.vec i a.castSucc • EuclideanSpace.projₗ a
    have hℓ (y : E d) : ℓ y = p.1.vec i ⬝ᵥ (Fin.snoc (WithLp.ofLp y) 0 : Fin (d + 1) → ℝ) := by
      simp [ℓ, dotProduct, Fin.sum_univ_castSucc]
    have hker : ℓ ∘ₗ L'.subtype = 0 := B.ext fun j => by
      have h := hspan i j hil (by omega)
      simp only [q, j.isLt, ↓reduceDIte] at h
      simpa [hℓ] using h
    rw [← hℓ]
    exact congrArg (fun f : L' →ₗ[ℝ] ℝ => f ⟨x, hx⟩) hker
  · rcases hp with ⟨b, hb⟩ | hle | hge
    · refine Or.inl ⟨b, fun i => ?_⟩
      simpa only [sub_pos, sub_neg] using
        measureReal_eq_half_of_signedMass_eq_zero _ (hcb b) (h0 i p b) (hb i)
    · exact Or.inr fun i => measureReal_univ_eq_zero_of_signedMass_nonpos _
        (hφc (north_sq hmd p)) (h0 i p) (hle i)
    · refine Or.inr fun i => measureReal_univ_eq_zero_of_signedMass_nonpos _
        (hφc (north_sq hmd p)).neg (fun b => ?_) fun b => ?_
      · refine measure_mono_null (fun x hx => ?_) (h0 i p (-b))
        have hx : b - -φ (north₀ p) (north₁ p) x = 0 := hx
        change -b - φ (north₀ p) (north₁ p) x = 0
        linarith
      · have := hge i (-b)
        have e : signedMass (μ i (lower hmd p) : Measure (E (m + 1)))
            (fun x => b - -φ (north₀ p) (north₁ p) x) = -D i p (-b) := by
          rw [← signedMass_neg]
          congr 1
          funext x
          ring
        rw [Pi.neg_def, e]
        linarith

end HypercubeHalving
