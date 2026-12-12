module

public import TopComb.Index.Antipodal

@[expose] public section

/-!
# Antipodal coverings of spheres

The covering data of arXiv:2509.07247 (F. Frick, Z. Wellner, *Covering and labeling
generalizations of the Borsuk–Ulam theorem*): closed sets `A₁, …, A_m ⊆ Sᵈ` with
`Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ` cover the sphere.
-/

noncomputable section

namespace FanCovering

open TopComb TopComb.Examples

/-- An antipodal covering of `Sⁿ` by `M + 1` sets: closed sets `A i` with `A i ∩ −A i = ∅` whose
copies `±A i` cover the sphere. -/
structure AntipodalCover (n M : ℕ) where
  /-- The sets `A₀, …, A_M`. -/
  A : Fin (M + 1) → Set (Sphere n)
  closed : ∀ i, IsClosed (A i)
  disj : ∀ i, ∀ x ∈ A i, -x ∉ A i
  cover : ∀ x, ∃ i, x ∈ A i ∨ -x ∈ A i

/-! ### The product `Sᵐ × S^q` with its `(ℤ/2)²`-action -/

/-- The generator `g₁ (x, y) = (−x, y)`. -/
def g₁ {m q : ℕ} (v : Sphere m × Sphere q) : Sphere m × Sphere q := (-v.1, v.2)

/-- The generator `g₂ (x, y) = (x, −y)`. -/
def g₂ {m q : ℕ} (v : Sphere m × Sphere q) : Sphere m × Sphere q := (v.1, -v.2)

/-- `α = true` acts by `g₁`, `α = false` by `g₂`. -/
def act₁₂ {m q : ℕ} (α : Bool) (v : Sphere m × Sphere q) : Sphere m × Sphere q :=
  if α then g₁ v else g₂ v

/-- `β = true` acts by `g₁g₂`, `β = false` by the identity. -/
def act₀₃ {m q : ℕ} (β : Bool) (v : Sphere m × Sphere q) : Sphere m × Sphere q :=
  if β then g₁ (g₂ v) else v

/-- A covering of `Sᵈ × S^{d−1}` as in Theorem 6.2: closed sets `A i` with `A i ∩ g₁ A i = ∅`
and `A i ∩ g₂ A i = ∅` whose orbits `G · A i = A i ∪ g₁ A i ∪ g₂ A i ∪ g₁g₂ A i` cover. -/
structure ProductCover (d M : ℕ) where
  /-- The sets `A₀, …, A_M`. -/
  A : Fin (M + 1) → Set (Sphere d × Sphere (d - 1))
  closed : ∀ i, IsClosed (A i)
  disj₁ : ∀ i, ∀ v ∈ A i, g₁ v ∉ A i
  disj₂ : ∀ i, ∀ v ∈ A i, g₂ v ∉ A i
  cover : ∀ v, ∃ i, v ∈ A i ∨ g₁ v ∈ A i ∨ g₂ v ∈ A i ∨ g₁ (g₂ v) ∈ A i

end FanCovering
