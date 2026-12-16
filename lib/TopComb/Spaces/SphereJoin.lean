module

public import TopComb.Spaces.QuotientJoinTopology
public import TopComb.Index.JoinMaps

@[expose] public section

/-!
# The join of two spheres

* `QuotientJoin.sphereHomeomorph`: the join `Sᵃ ∗ Sᵇ` (`QuotientJoin`, Definition 4.2.3 of
  J. Matoušek, *Using the Borsuk–Ulam Theorem*) is homeomorphic to `S^{a+b+1}` through
  `[(x, y, t)] ↦ (√t x, √(1 − t) y)`, the round parametrization `SphereJoin.map` with the
  interval reversed (in `QuotientJoin` the first point is forgotten at `t = 0`). It is a
  continuous bijection from a compact space onto a Hausdorff space; the parameters are unique
  by `SphereJoin.parameters_of_eq`.
-/

noncomputable section

open unitInterval

namespace TopComb.QuotientJoin

open Examples

/-- The round parametrization `[(x, y, t)] ↦ (√t x, √(1 − t) y)` of `S^{a+b+1}` by the join
`Sᵃ ∗ Sᵇ`. -/
def toSphere (a b : ℕ) : QuotientJoin (Sphere a) (Sphere b) → Sphere (a + b + 1) :=
  Quotient.lift (s := joinSetoid (Sphere a) (Sphere b))
    (fun p => SphereJoin.map (p.1, p.2.1, σ p.2.2)) (by
    rintro ⟨xa, ya, ta⟩ ⟨xb, yb, tb⟩ (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [h]
    · dsimp only at h1 h2 h3 ⊢
      subst h1 h2 h3
      exact SphereJoin.map_one _ _ _ _ (by simp)
    · dsimp only at h1 h2 h3 ⊢
      subst h1 h2 h3
      exact SphereJoin.map_zero _ _ _ _ (by simp))

theorem continuous_toSphere (a b : ℕ) : Continuous (toSphere a b) :=
  ((SphereJoin.continuous_map a b).comp (by fun_prop)).quotient_lift _

theorem toSphere_injective (a b : ℕ) : Function.Injective (toSphere a b) := by
  intro z w h
  induction z using Quotient.inductionOn with | h p => ?_
  induction w using Quotient.inductionOn with | h q => ?_
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := q
  obtain ⟨ht, hx, hy⟩ := SphereJoin.parameters_of_eq h
  simp only [coe_symm_eq, sub_right_inj] at ht hx hy
  have htt : t = t' := Subtype.ext ht
  subst htt
  apply Quotient.sound (s := joinSetoid (Sphere a) (Sphere b))
  change (joinSetoid _ _).r _ _
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · exact Or.inr (Or.inl ⟨Subtype.ext h0.symm, Subtype.ext h0.symm,
      hy (by rw [← h0]; norm_num)⟩)
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h1, hx (by rw [h1]; norm_num)⟩)
  · exact Or.inl (by rw [hx (by linarith), hy (by linarith)])

theorem toSphere_surjective (a b : ℕ) : Function.Surjective (toSphere a b) := by
  intro u
  obtain ⟨⟨x, y, s⟩, rfl⟩ := SphereJoin.map_surjective a b u
  exact ⟨mk (x, y, σ s), by simp [toSphere, mk]⟩

/-- **The join of two spheres is a sphere**: `Sᵃ ∗ Sᵇ ≅ S^{a+b+1}`, through
`[(x, y, t)] ↦ (√t x, √(1 − t) y)`. -/
def sphereHomeomorph (a b : ℕ) : QuotientJoin (Sphere a) (Sphere b) ≃ₜ Sphere (a + b + 1) :=
  (continuous_toSphere a b).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toSphere_injective a b, toSphere_surjective a b⟩)

theorem sphereHomeomorph_mk (a b : ℕ) (x : Sphere a) (y : Sphere b) (t : I) :
    sphereHomeomorph a b (mk (x, y, t)) = SphereJoin.map (x, y, σ t) :=
  rfl

end TopComb.QuotientJoin
