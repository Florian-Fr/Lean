module

public import TopComb.PolyhedralSpaces.LinkPattern

/-!
# Shortest paths in spaces glued from finitely many polyhedral shapes

Let a space be glued from compact polyhedral shapes in model spaces of curvature `κ` and of bounded
dimension, with a gluing pattern, that is, with finitely many shapes and finitely many changes of
charts. The number of the cells may be infinite. Then the distance of two points at finite distance
is attained by a string, and the number of the steps is bounded by a constant that depends only on
the pattern and on the distance. If the shapes have shortest paths, then so has the space.

The proof is by induction on the dimension. Near a point `x` a string is replaced by the lift of a
string in the link of `x`, which has a smaller dimension; there one needs only strings of length
less than `π`. The shapes are compact, so the radii of these neighbourhoods and the numbers of the
steps in them are uniform, and a string of length at most `L` is divided into a bounded number of
pieces in such neighbourhoods and of single steps.

* `IsSphereLike n S`: spheres of dimension at most `n - 1`, described by polar coordinates.
* `GluingPattern.hasShortStrings`: the bound for the number of steps.
* `CellAtlas.HasPattern.exists_joined_eq`: the distance is the length of a string.
* `CellAtlas.HasPattern.isStrictlyIntrinsic`: shortest paths exist.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.1.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Theorem I.7.19.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.LengthStructures TopComb.MetricCones
open scoped ENNReal Topology

namespace TopComb.PolyhedralSpaces

universe u

/-- Spaces with polar coordinates at every point up to the dimension `n`: the empty space for
`n = 0`; for `n + 1` a compact space that is at each point `p` the spherical suspension with the
pole `p` over a space for `n`. The unit spheres of dimension at most `n - 1` have this property. -/
def IsSphereLike : ℕ → ∀ (S : Type u) [MetricSpace S], Prop
  | 0, S, _ => IsEmpty S
  | n + 1, S, _ => CompactSpace S ∧ ∃ K : ConeCharts.{u, u} 1 S, ∀ p, IsSphereLike n (K.Base p)

theorem IsSphereLike.compactSpace {n : ℕ} {S : Type u} [MetricSpace S] (h : IsSphereLike n S) :
    CompactSpace S := by
  cases n with
  | zero =>
    have : IsEmpty S := h
    infer_instance
  | succ n => exact h.1

/-- An empty space has polar coordinates at every point. -/
def ConeCharts.ofIsEmpty (κ : ℝ) (X : Type*) [MetricSpace X] [IsEmpty X] : ConeCharts κ X where
  Base := isEmptyElim
  metric := isEmptyElim
  dist_le_pi {p} := isEmptyElim p
  chart := isEmptyElim
  chart_apex := isEmptyElim

theorem IsSphereLike.succ {n : ℕ} {S : Type u} [MetricSpace S] (h : IsSphereLike n S) :
    IsSphereLike (n + 1) S := by
  induction n generalizing S with
  | zero =>
    have : IsEmpty S := h
    exact ⟨inferInstance, ConeCharts.ofIsEmpty 1 S, isEmptyElim⟩
  | succ n ih =>
    obtain ⟨h1, K, hK⟩ := h
    exact ⟨h1, K, fun p => ih (hK p)⟩

theorem IsSphereLike.mono {m n : ℕ} {S : Type u} [MetricSpace S] (h : IsSphereLike m S)
    (hmn : m ≤ n) : IsSphereLike n S := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

/-! ### Division of strings -/

namespace CellAtlas

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {x y : P} {ℓ δ : ℝ} {n N : ℕ}

/-- A string of length `ℓ` is shorter than `δ`, or it consists of a string that is shorter than `δ`,
of one step such that both together are at least as long as `δ`, and of the rest. -/
theorem Joined.exists_split (h : C.Joined n x y ℓ) (hδ : 0 < δ) : ℓ < δ ∨
    ∃ (m m' : ℕ) (z z' : P) (ℓ₁ d ℓ₂ : ℝ), C.Joined m x z ℓ₁ ∧ ℓ₁ < δ ∧ C.Joined 1 z z' d ∧
      δ ≤ ℓ₁ + d ∧ C.Joined m' z' y ℓ₂ ∧ ℓ₁ + d + ℓ₂ ≤ ℓ := by
  induction n generalizing x ℓ δ with
  | zero =>
    obtain ⟨rfl, h0⟩ := h
    refine or_iff_not_imp_left.2 fun hlt => ⟨0, 0, x, x, 0, ℓ, 0, ⟨rfl, le_rfl⟩, hδ,
      joined_refl 1 x h0, ?_, ⟨rfl, le_rfl⟩, ?_⟩ <;> linarith
  | succ n ih =>
    obtain ⟨t, a, p, q, w, hp, hq, h⟩ := h
    rcases le_or_gt δ (dist p q) with hd | hd
    · exact .inr ⟨0, n, x, w, 0, dist p q, _, ⟨rfl, le_rfl⟩, hδ, hp.joined hq le_rfl, by linarith,
        h, by linarith⟩
    · rcases ih h (sub_pos.2 hd) with hlt | ⟨m, m', z, z', ℓ₁, d, ℓ₂, h1, h2, h3, h4, h5, h6⟩
      · exact .inl (by linarith)
      · exact .inr ⟨m + 1, m', z, z', dist p q + ℓ₁, d, ℓ₂,
          ⟨t, a, p, q, w, hp, hq, h1.mono (by linarith)⟩, by linarith, h3, by linarith, h5,
          by linarith⟩

/-- If strings that are shorter than `δ` can be replaced by strings with `N` steps, then strings
that are shorter than `k δ` can be replaced by strings with `k (N + 1)` steps. -/
theorem joined_of_local (hδ : 0 < δ)
    (hloc : ∀ (n : ℕ) (x y : P) (ℓ : ℝ), ℓ < δ → C.Joined n x y ℓ → C.Joined N x y ℓ) (k : ℕ)
    (hℓ : ℓ < k * δ) (h : C.Joined n x y ℓ) : C.Joined (k * (N + 1)) x y ℓ := by
  induction k generalizing n x ℓ with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hℓ
    exact absurd h.nonneg (not_le.2 hℓ)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hℓ
    rcases h.exists_split hδ with hlt | ⟨m, m', z, z', ℓ₁, d, ℓ₂, h1, h2, h3, h4, h5, h6⟩
    · exact (hloc n x y ℓ hlt h).mono_left (by nlinarith)
    · have := (((hloc m x z ℓ₁ h2 h1).trans h3).trans (ih (by linarith) h5)).mono h6
      exact this.mono_left (le_of_eq (by ring))

end CellAtlas

/-! ### The induction on the dimension -/

namespace GluingPattern

variable {T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)} {κ : ℝ}

/-- The pattern **has short strings** up to the length `L`: there is a number `N` such that, in each
space with this pattern, every string that is shorter than `L` can be replaced by a string with `N`
steps that is not longer. -/
def HasShortStrings (𝓡 : GluingPattern D) (L : ℝ) : Prop :=
  ∃ N, ∀ (P : Type u) (A : T → Type u) (C : CellAtlas P D A), C.HasPattern 𝓡 →
    ∀ (n : ℕ) (x y : P) (ℓ : ℝ), ℓ < L → C.Joined n x y ℓ → C.Joined N x y ℓ

variable {𝓡 : GluingPattern D}

private theorem hasShortStrings_of_link (h𝓡 : 𝓡.IsPolyhedral) (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t))
    (hlink : ∀ t (p : X t), (linkPattern h𝓡 K p).HasShortStrings π) (L : ℝ) :
    𝓡.HasShortStrings L := by
  -- uniform constants for the points in one shape
  have h1 : ∀ t ∈ 𝓡.types, ∃ δ > 0, ∃ N, ∀ (P : Type u) (A : T → Type u) (C : CellAtlas P D A),
      C.HasPattern 𝓡 → ∀ (a : A t), ∀ p ∈ D t, ∀ (n : ℕ) (x y : P) (ℓ : ℝ), C.Carries a p x →
        ℓ < δ → C.Joined n x y ℓ → C.Joined N x y ℓ := by
    intro t ht
    refine (hD t ht).induction_on (p := fun S => ∃ δ > 0, ∃ N, ∀ (P : Type u) (A : T → Type u)
      (C : CellAtlas P D A), C.HasPattern 𝓡 → ∀ (a : A t), ∀ p ∈ S, ∀ (n : ℕ) (x y : P) (ℓ : ℝ),
        C.Carries a p x → ℓ < δ → C.Joined n x y ℓ → C.Joined N x y ℓ) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, fun _ _ _ _ _ p hp => absurd hp (notMem_empty p)⟩
    · rintro S S' hS ⟨δ, hδ, N, h⟩
      exact ⟨δ, hδ, N, fun P A C hC a p hp => h P A C hC a p (hS hp)⟩
    · rintro S S' ⟨δ, hδ, N, h⟩ ⟨δ', hδ', N', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', max N N', fun P A C hC a p hp n x y ℓ hx hℓ hj => ?_⟩
      rcases hp with hp | hp
      · exact (h P A C hC a p hp n x y ℓ hx (hℓ.trans_le (min_le_left _ _)) hj).mono_left
          (le_max_left _ _)
      · exact (h' P A C hC a p hp n x y ℓ hx (hℓ.trans_le (min_le_right _ _)) hj).mono_left
          (le_max_right _ _)
    · intro p₀ hp₀
      obtain ⟨ρ, hρ⟩ := (eventually_isConeRadius h𝓡 K p₀).exists
      obtain ⟨N, hN⟩ := hlink t p₀
      have hρ2 : 0 < ρ / 2 := half_pos hρ.pos
      refine ⟨Metric.ball p₀ (ρ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ2),
        ρ / 2, hρ2, N + 2, fun P A C hC a p hp n x y ℓ hx hℓ hj => ?_⟩
      obtain ⟨x₀, hx₀⟩ := C.exists_carries hp₀ a
      rw [Metric.mem_ball'] at hp
      exact (hC.isConeRadius hρ hx₀).joined_add_two
        (fun n ξ η θ hθ => hN _ _ _ (hC.linkAtlas h𝓡 hx₀) n ξ η θ hθ)
        (hx₀.joined hx le_rfl) hj (by linarith)
  -- uniform constants for all shapes
  choose! δ hδ N hN using h1
  obtain ⟨M, hM⟩ := (𝓡.finite_types.image N).bddAbove
  obtain ⟨ε, hε, hε0⟩ : ∃ ε, (∀ t ∈ 𝓡.types, ε ≤ δ t) ∧ 0 < ε := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (.and ?_ self_mem_nhdsWithin)
    exact 𝓡.finite_types.eventually_all.2 fun t ht =>
      (Ioc_mem_nhdsGT (hδ t ht)) |> fun h => by filter_upwards [h] with ε hε using hε.2
  obtain ⟨k, hk⟩ := exists_nat_gt (L / ε)
  rw [div_lt_iff₀ hε0] at hk
  refine ⟨k * (M + 1), fun P A C hC n x y ℓ hℓ hj =>
    CellAtlas.joined_of_local hε0 (fun n x y ℓ hℓ hj => ?_) k (hℓ.trans hk) hj⟩
  obtain ⟨t, a, p, hp⟩ := C.exists_eq_carries x
  have ht := hC.mem_types a
  exact (hN t ht P A C hC a p hp.mem n x y ℓ hp (hℓ.trans_le (hε t ht)) hj).mono_left
    (hM (mem_image_of_mem N ht))

/-- **Short strings**: for finitely many compact polyhedral shapes of bounded dimension in model
spaces and finitely many polyhedral changes of charts there is, for each `L`, a number `N` such that
every string that is shorter than `L` in a space with this pattern can be replaced by a string with
`N` steps that is not longer. -/
theorem hasShortStrings (n : ℕ) (h𝓡 : 𝓡.IsPolyhedral) (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike n ((K t).Base p)) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) (L : ℝ) :
    𝓡.HasShortStrings L := by
  induction n generalizing T X κ L with
  | zero =>
    refine hasShortStrings_of_link h𝓡 K hD (fun t p => ⟨0, fun P A C hC n ξ η ℓ _ _ => ?_⟩) L
    obtain ⟨i, a, v, -⟩ := C.exists_eq_carries ξ
    have : IsEmpty ((K i.1).Base i.2) := hK i.1 i.2
    exact isEmptyElim v
  | succ n ih =>
    refine hasShortStrings_of_link h𝓡 K hD (fun t p => ?_) L
    choose hcpt K' hK' using fun i : Σ t, X t => hK i.1 i.2
    refine ih (X := fun i : Σ t, X t => (K i.1).Base i.2) (h𝓡.linkPattern K p) K' hK'
      (fun i hi => ?_) π
    exact ((h𝓡.linkPattern K p).shape i hi).isClosed.isCompact

end GluingPattern

/-! ### Shortest paths -/

namespace CellAtlas.HasPattern

variable {T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)} {κ : ℝ}
  {𝓡 : GluingPattern D} {P : Type u} {A : T → Type u} {C : CellAtlas P D A} (h : C.HasPattern 𝓡)
  [PseudoEMetricSpace P] (hC : C.IsGlued) (h𝓡 : 𝓡.IsPolyhedral)
  (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) (K : ∀ t, ConeCharts.{u, u} κ (X t)) {n : ℕ}
  (hK : ∀ t p, IsSphereLike n ((K t).Base p))
include h hC h𝓡 hD K hK

/-- **Shortest strings**: the distance of two points at finite distance is the length of a
string. -/
theorem exists_joined_eq {x y : P} (hxy : edist x y ≠ ∞) :
    ∃ N, C.Joined N x y (edist x y).toReal := by
  obtain ⟨N, hN⟩ := GluingPattern.hasShortStrings n h𝓡 K hK hD ((edist x y).toReal + 1)
  refine ⟨N, h.joined_of_forall_lt hD fun L' hL' => ?_⟩
  obtain ⟨m, hm⟩ := hC.exists_joined hxy (L := min L' ((edist x y).toReal + 1 / 2))
    (lt_min hL' (by linarith))
  exact (hN P A C h m x y _ ((min_le_right _ _).trans_lt (by linarith)) hm).mono (min_le_left _ _)

/-- **Shortest paths** (M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
1999, Theorem I.7.19): let a space be glued from finitely many compact polyhedral shapes of bounded
dimension in model spaces of curvature `κ` with finitely many polyhedral changes of charts, and let
the shapes have shortest paths. Then points at finite distance are joined by shortest paths. -/
theorem isStrictlyIntrinsic [∀ t, IsStrictlyIntrinsic (D t)] : IsStrictlyIntrinsic P :=
  hC.isStrictlyIntrinsic fun _ _ hxy => h.exists_joined_eq hC h𝓡 hD K hK hxy

end CellAtlas.HasPattern

end TopComb.PolyhedralSpaces
