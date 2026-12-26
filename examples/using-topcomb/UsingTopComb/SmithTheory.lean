import TopComb.Smith.Spheres

/-!
# Smith theory

Let a finite `p`-group `G` act on a finite-dimensional simplicial complex `K`. If `K` has the mod
`p` homology of a sphere `Sⁿ`, then the fixed complex `Kᴳ` has the mod `p` homology of a sphere
`Sʳ`, `-1 ≤ r ≤ n`, and `n - r` is even for odd `p` (`TopComb.Smith.fixed_isModHomologySphere`). If
`K` has the mod `p` homology of a point, so does `Kᴳ` (`TopComb.Smith.fixed_isModHomologyDisk`, the
theorem on pairs `(K, L)` with the homology of `(Dⁿ, Sⁿ⁻¹)`, for `n = 0` and `L = ∅`).

The hypotheses on the action are:

* `Smith.IsRegularAction K G`, the regularity of Bredon's book; it implies that a simplex that is
  mapped to itself is fixed pointwise, and it holds on the second barycentric subdivision of every
  simplicial action;
* `Smith.SmulStrictMonoOnFaces K G`: the vertices are linearly ordered, and the group preserves the
  order of the vertices of each simplex. For a regular action, any order in which the vertices of
  each orbit are consecutive has this property.

The first argument of the theorems is the order of the group.
-/

open MulAction TopComb TopComb.Smith

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] {V : Type*} [LinearOrder V]
  [MulAction G V] (K : AbstractSimplicialComplex V) [IsRegularAction K G]

/-- For odd `p`, a `p`-group that acts on a mod `p` homology sphere of even dimension fixes a
vertex. -/
example (hp : p ≠ 2) (hG : IsPGroup p G) (hmono : SmulStrictMonoOnFaces K G)
    (hdim : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : Even n) (hK : IsModHomologySphere p K n) :
    ∃ v : V, ∀ g : G, g • v = v := by
  by_contra! hfix
  have hempty : IsEmpty (fixedPoints G V) := ⟨fun v => (hfix v).elim fun g hg => hg (v.2 g)⟩
  rcases fixed_isModHomologySphere _ rfl hG K hmono hdim hK with ⟨-, hodd⟩ | ⟨r, -, hr, -⟩
  · exact Nat.not_even_iff_odd.2 (hodd hp) hn
  · -- the empty complex has no homology, but a homology sphere has some in degree zero
    have := subsingleton_homology_of_isEmpty (fixedComplex G K) (k := ZMod p) ⊥ 0
    have h0 := hr 0
    rw [rankENat_eq_zero] at h0
    exact absurd (Nat.cast_eq_zero.1 h0.symm) (by simp)

/-- A `p`-group that acts on a finite-dimensional complex with the mod `p` homology of a point fixes
a vertex. -/
example (hG : IsPGroup p G) (hmono : SmulStrictMonoOnFaces K G)
    (hdim : ∃ N, ∀ s ∈ K, s.card ≤ N) (hK : IsModHomologyDisk p K ⊥ 0) :
    ∃ v : V, ∀ g : G, g • v = v := by
  by_contra! hfix
  have hempty : IsEmpty (fixedPoints G V) := ⟨fun v => (hfix v).elim fun g hg => hg (v.2 g)⟩
  obtain ⟨r, hr0, hr, -⟩ := fixed_isModHomologyDisk _ rfl hG K ⊥ hmono hdim hK
  obtain rfl : r = 0 := Nat.le_zero.1 hr0
  have := subsingleton_homology_of_isEmpty (fixedComplex G K) (k := ZMod p)
    (preFixedComplex G ⊥) 0
  have h0 := hr 0
  rw [rankENat_eq_zero] at h0
  simp at h0
