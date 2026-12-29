module

public import TopComb.OneAngle.Bound
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Spherical codes and equiangular lines

Theorem 1 of arXiv:1508.00136 and its consequence for equiangular lines.
The angle between lines is specified by its cosine, the absolute inner product
of unit direction vectors.
-/

noncomputable section

namespace TopComb.OneAngle

open scoped RealInnerProductSpace

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An `L`-spherical code, without a finiteness assumption. -/
def Spherical {d : ℕ} (L : Set ℝ) (S : Set (Space d)) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ∈ L)

/-- Theorem 1, in the form of a bound for every code. -/
theorem spherical_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ c : ℕ, ∀ (a : ℝ) (d : ℕ) (S : Set (Space d)),
      Spherical (Set.Icc (-1) (-b) ∪ {a}) S → S.Finite ∧ S.ncard ≤ c * d := by
  obtain ⟨c, h⟩ := linear_bound.{0} hb hb'
  refine ⟨c, fun a d S hs => ?_⟩
  have hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ -b ∨ ⟪x, y⟫ = a := by
    intro x hx y hy ne
    exact (hs.2 x hx y hy ne).imp_left fun m => m.2
  simpa [Space] using h (Space d) a S hs.1 hp

/-- Theorem 1, in terms of the largest cardinality `N_L(d)` of an `L`-spherical code. -/
theorem maximum_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ c : ℕ, ∀ (a : ℝ) (d : ℕ),
      ∃ N, IsGreatest {n | ∃ S : Set (Space d),
        Spherical (Set.Icc (-1) (-b) ∪ {a}) S ∧ S.ncard = n} N ∧ N ≤ c * d := by
  obtain ⟨c, h⟩ := spherical_bound hb hb'
  refine ⟨c, fun a d => ?_⟩
  let V := {n | ∃ S : Set (Space d), Spherical (Set.Icc (-1) (-b) ∪ {a}) S ∧ S.ncard = n}
  have hv : V.Nonempty := ⟨0, ∅, by simp [Spherical], by simp⟩
  have hu : c * d ∈ upperBounds V := by
    rintro n ⟨S, hs, rfl⟩
    exact (h a d S hs).2
  have bv : BddAbove V := ⟨_, hu⟩
  exact ⟨sSup V, ⟨Nat.sSup_mem hv bv, fun _ m => le_csSup bv m⟩, csSup_le hv hu⟩

/-- Equiangular unit directions, including the orthogonal case `a = 0`. -/
theorem direction_bound (a : ℝ) :
    ∃ c : ℕ, ∀ (d : ℕ) (S : Set (Space d)), (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪x, y⟫| = a) → S.Finite ∧ S.ncard ≤ c * d := by
  have sep : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ t : ℝ, |t| = a → t ≤ -b ∨ t = a := by
    rcases lt_or_ge 0 a with h | h
    · refine ⟨min a 1, lt_min h one_pos, min_le_right _ _, fun t ht => ?_⟩
      rcases (abs_eq h.le).mp ht with e | e
      · exact Or.inr e
      · exact Or.inl (e.trans_le (neg_le_neg (min_le_left _ _)))
    · refine ⟨1, one_pos, le_rfl, fun t ht => Or.inr ?_⟩
      linarith [le_abs_self t, neg_le_abs t]
  obtain ⟨b, hb, hb', hb''⟩ := sep
  obtain ⟨c, h⟩ := linear_bound.{0} hb hb'
  refine ⟨c, fun d S hu hp => ?_⟩
  simpa [Space] using h (Space d) a S hu (fun x hx y hy ne => hb'' _ (hp x hx y hy ne))

/-- A set of one-dimensional linear subspaces, with angle cosine `a` between distinct
members. -/
def Equiangular {d : ℕ} (a : ℝ) (L : Set (Submodule ℝ (Space d))) : Prop :=
  (∀ U ∈ L, Module.finrank ℝ U = 1) ∧
    ∀ U ∈ L, ∀ V ∈ L, U ≠ V →
      ∀ x ∈ U, ∀ y ∈ V, ‖x‖ = 1 → ‖y‖ = 1 → |⟪x, y⟫| = a

/-- The linear bound for equiangular lines in all Euclidean dimensions. -/
theorem equiangular_lines (a : ℝ) :
    ∃ c : ℕ, ∀ (d : ℕ) (L : Set (Submodule ℝ (Space d))),
      Equiangular a L → L.Finite ∧ L.ncard ≤ c * d := by
  classical
  obtain ⟨c, h⟩ := direction_bound a
  refine ⟨c, fun d L hl => ?_⟩
  have choose : ∀ U ∈ L, ∃ x : Space d, x ∈ U ∧ ‖x‖ = 1 := by
    intro U hu
    have ne := (Submodule.isAtom_iff_finrank_eq_one.mpr (hl.1 U hu)).ne_bot
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨‖x‖⁻¹ • x, U.smul_mem _ hx, norm_smul_inv_norm (𝕜 := ℝ) nx⟩
  choose! f m u using choose
  have span : ∀ U ∈ L, U = Submodule.span ℝ {f U} := by
    intro U hu
    exact eq_span_singleton_of_mem_of_finrank_eq_one (hl.1 U hu) (m U hu)
      (norm_ne_zero_iff.mp (by rw [u U hu]; norm_num))
  have inj : Set.InjOn f L := by
    intro U hu V hv he
    exact (span U hu).trans ((congrArg (fun x => Submodule.span ℝ {x}) he).trans (span V hv).symm)
  have hd : (f '' L).Finite ∧ (f '' L).ncard ≤ c * d := by
    apply h
    · rintro _ ⟨U, hu, rfl⟩
      exact u U hu
    · rintro _ ⟨U, hu, rfl⟩ _ ⟨V, hv, rfl⟩ he
      exact hl.2 U hu V hv (fun e => he (congrArg f e)) _ (m U hu) _ (m V hv) (u U hu) (u V hv)
  exact ⟨hd.1.of_finite_image inj, inj.ncard_image ▸ hd.2⟩

end TopComb.OneAngle
