module

public import TopComb.BandDiamonds.Flatten

/-!
# Strong diamond for closed slabs

The Mayer–Vietoris exact sequence yields exactness at the two sides,
surjectivity at the union in degree zero and a connecting operator from
the union to the intersection one degree lower.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

section Transport

variable {M N P M' N' P' : Type u} [Zero P] [Zero P']

/-- Transfer of exactness by three changes of coordinates. -/
theorem transport {s : M → N} {t : N → P} {s' : M' → N'} {t' : N' → P'}
    (e : M ≃ M') (g : N ≃ N') (h : P ≃ P') (hz : h 0 = 0)
    (hs : ∀ x, g (s x) = s' (e x)) (ht : ∀ y, h (t y) = t' (g y))
    (he : Function.Exact s t) : Function.Exact s' t' := by
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  rw [← ht,← hz,h.injective.eq_iff,he]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨e m,(hs m).symm⟩
  rintro ⟨m,hm⟩
  obtain ⟨a,rfl⟩ := e.surjective m
  exact ⟨a,g.injective ((hs a).trans hm)⟩

end Transport

variable {X : Type u} [TopologicalSpace X] (k : Type u) [Field k] {f : X → ℝ}
  {a b c d : ℝ} (ha : a ≤ b) (hd : c ≤ d)

variable (h : IsExcisiveCouple (X := TopCat.of (space f a d)) (C := ModuleCat.{u} k)
    (ModuleCat.of k k) (L f a c d) (R f a b d))

/-- The Mayer–Vietoris connecting homomorphism between the union and the intersection. -/
def boundary (h : IsExcisiveCouple (X := TopCat.of (space f a d)) (C := ModuleCat.{u} k)
    (ModuleCat.of k k) (L f a c d) (R f a b d)) (p : ℕ) :
    H k (p+1) f a d →ₗ[k] H k p f b c :=
  (center f k p ha hd).toLinearMap.comp (h.δ (p+1) p).hom

include h in
theorem exact_middle (p : ℕ) :
    Function.Exact (lower k p f ha hd) (upper k p f ha hd) := by
  exact transport (s := incoming k p (L f a c d) (R f a b d))
    (t := outgoing k p (L f a c d) (R f a b d)) (center f k p ha hd).toEquiv
    (pieces f k p ha hd).toEquiv (Equiv.refl _) rfl
    (low f k p ha hd) (high f k p ha hd) (exact_linear (h.exact₂ p))

include h in
theorem surjective_zero : Function.Surjective (upper k 0 f ha hd) := by
  intro z
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp h.epi_fromBiprod_zero z
  exact ⟨pieces f k 0 ha hd x,(high f k 0 ha hd x).symm⟩

theorem exact_at_union (p : ℕ) :
    Function.Exact (upper k (p+1) f ha hd) (boundary k ha hd h p) := by
  exact transport (s := outgoing k (p+1) (L f a c d) (R f a b d))
    (t := h.δ (p+1) p) (pieces f k (p+1) ha hd).toEquiv (Equiv.refl _)
    (center f k p ha hd).toEquiv (map_zero (center f k p ha hd))
    (high f k (p+1) ha hd) (fun _ => rfl) (exact_linear (h.exact₃ (p+1) p))

theorem exact_at_meet (p : ℕ) :
    Function.Exact (boundary k ha hd h p) (lower k p f ha hd) := by
  exact transport (s := h.δ (p+1) p) (t := incoming k p (L f a c d) (R f a b d))
    (Equiv.refl _) (center f k p ha hd).toEquiv (pieces f k p ha hd).toEquiv
    (map_zero (pieces f k p ha hd)) (fun _ => rfl)
    (low f k p ha hd) (exact_linear (h.exact₁ (p+1) p))

/-- One step of the Mayer–Vietoris pyramid of arXiv:1903.08298, §3. -/
theorem diamond (hf : Continuous f) (ha : a < b) (hbc : b ≤ c) (hd : c < d)
    (hb : Regular f b) (hc : Regular f c) : Diamond k f ha.le hd.le := by
  have he := excisive k hf ha.le hbc hd.le hb hc
  exact ⟨exact_middle k ha.le hd.le he,surjective_zero k ha.le hd.le he,
    fun p => ⟨_,exact_at_union k ha.le hd.le he p,exact_at_meet k ha.le hd.le he p⟩⟩

end TopComb.BandDiamonds
