module

public import TopComb.MassAssignments.FlagLines
public import TopComb.MassAssignments.FlagManifold
public import TopComb.MassAssignments.Hyperplanes
public import TopComb.MassAssignments.SphereContinuity

/-!
# The Fairy Bread Sandwich theorem

**Theorem** (`TopComb.MassAssignments.fairy_bread_sandwich`). Let `V` be a Euclidean space of
dimension `d + 1`, let `k ≤ d`, and let `(j k, …, j d)` be a permutation of the numbers `k, …, d`.
For `k ≤ a ≤ d` let `j a` continuous functions `φ a b (W, v)` of an `(a + 1)`-dimensional subspace
`W` of `V` and a unit vector `v ∈ W` be given. Then there is a flag
`W k < W (k + 1) < ⋯ < W d < W (d + 1) = V` with `dim (W a) = a` such that for every `a` the
hyperplane `W a` of `W (a + 1)` cuts the unit sphere of `W (a + 1)` into two halves on which each of
the `j a` functions `φ a b (W (a + 1), ·)` has the same integral.

This is the spherical form of a theorem of I. Axelrod-Freed and P. Soberón, in the form given by
P. V. M. Blagojević and M. C. Crabb.

* `exists_halves_eq`: line bundles `L a ≤ F a` over a space `T` and `j a` functions on the sphere
  bundle of each `F a`; if `∏ w₁(L a)^{j a} ≠ 0`, then over some point of `T` the hyperplanes
  orthogonal to the lines `L a` halve the integrals of all functions;
* `fiber_orthSum_eq_inf`: the hyperplanes of a flag that is given by orthogonal lines;
* `fairy_bread_sandwich`: the theorem. The case `k = 0`, a permutation of the numbers `0, …, d` and
  complete flags, is included.

For the proof let `T` be the space of the ordered orthogonal decompositions of `V` into lines with
the classes `y_i`. Then `∏ y_i^i ≠ 0` (`ProjectionBundle.HasRank.exists_lines`), and the lines are
numbered such that the line orthogonal to `W a` in `W (a + 1)` has the class `y_i` with `i = j a`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, Theorem 2.12 (number of arXiv:2303.01085v2).
* I. Axelrod-Freed, P. Soberón, *Bisections of mass assignments using flags of affine spaces*,
  Discrete Comput. Geom. (2022).
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Line bundles with a nonzero product of classes -/

section Scheme

variable {T : Type} [TopologicalSpace T]

/-- The difference of the integrals over the two halves of a sphere is an odd function of the
normal. -/
theorem halves_sub_neg {F : ProjectionBundle T V} (φ : F.Sph → ℝ) (t : T) (u : V) (γ : ℤˣ) :
    orthantIntegral φ t (fun _ : Fin 1 => γ • u) (fun _ => 1) -
        orthantIntegral φ t (fun _ : Fin 1 => γ • u) (fun _ => -1) =
      ((γ : ℤ) : ℝ) * (orthantIntegral φ t (fun _ : Fin 1 => u) (fun _ => 1) -
        orthantIntegral φ t (fun _ : Fin 1 => u) (fun _ => -1)) := by
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simp
  · have h : ∀ ε : ℤˣ, orthantIntegral φ t (fun _ : Fin 1 => (-1 : ℤˣ) • u) (fun _ => ε) =
        orthantIntegral φ t (fun _ : Fin 1 => u) (fun _ => -ε) := fun ε => by
      simp only [orthantIntegral, Units.neg_smul, one_smul, inner_neg_right, Units.val_neg,
        Int.cast_neg, neg_mul, mul_neg]
    rw [h, h, neg_neg]
    simp

/-- **Hyperplanes orthogonal to line bundles.** Let `L a ≤ F a`, `a ∈ κ`, be finitely many vector
bundles over a space `T`, given as families of projections of `V`, where the `L a` are line bundles,
and let `φ a b`, `b < j a`, be continuous functions on the sphere bundle of `F a`. If the product of
the powers `w₁(L a)^{j a}` is not zero in `H*(T; 𝔽₂)`, then there are a point `t` and unit vectors
`u a ∈ (L a)_t` such that for all `a` and `b` the integrals of `φ a b` over the two halves of the
unit sphere of `(F a)_t` given by the hyperplane orthogonal to `u a` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
for flag manifolds. -/
theorem exists_halves_eq {κ : Type} [Fintype κ] {L F : κ → ProjectionBundle T V}
    (hL : ∀ a, (L a).HasRank 1) (hLF : ∀ a t, (L a).fiber t ≤ (F a).fiber t) {j : κ → ℕ}
    (φ : ∀ a, Fin (j a) → C((F a).Sph, ℝ))
    (h : ∏ a, cls 1 ((hL a).sw 1) ^ j a ≠ 0) :
    ∃ t, ∃ u : κ → V, ∀ a, u a ∈ (L a).fiber t ∧ ‖u a‖ = 1 ∧ ∀ b,
      ∫ z in {z : Metric.sphere (0 : (F a).fiber t) 1 | 0 < ⟪((z : (F a).fiber t) : V), u a⟫},
        φ a b (fiberPoint (F a) t z) ∂(volume : Measure ((F a).fiber t)).toSphere =
      ∫ z in {z : Metric.sphere (0 : (F a).fiber t) 1 | ⟪((z : (F a).fiber t) : V), u a⟫ < 0},
        φ a b (fiberPoint (F a) t z) ∂(volume : Measure ((F a).fiber t)).toSphere := by
  choose s hs using fun a => (hL a).exists_section
  let p : ∀ a, C((L a).Sph, (L a).Projective) := fun a => (L a).line
  have hp : ∀ a, IsQuotientCoveringMap (p a) ℤˣ := fun a => (L a).isCover
  have hpt : ∀ (z : LiftSpace p s) (a : κ), (z.lift a).pt = z.base := fun z a => by
    rw [← hs a z.base, ← LiftSpace.apply_lift, ← toBase_line]
  have hmem : ∀ (z : LiftSpace p s) (a : κ), (z.lift a).vec ∈ (L a).fiber z.base := fun z a => by
    rw [← hpt z a]
    exact (z.lift a).vec_mem
  let ψ : (Σ a, Fin (j a)) → LiftSpace p s → ℝ := fun i z =>
    orthantIntegral (φ i.1 i.2) z.base (fun _ : Fin 1 => (z.lift i.1).vec) (fun _ => 1) -
      orthantIntegral (φ i.1 i.2) z.base (fun _ : Fin 1 => (z.lift i.1).vec) (fun _ => -1)
  have hψ : ∀ i, Continuous (ψ i) := fun i => by
    have h1 : ∀ ε : Fin 1 → ℤˣ, Continuous fun z : LiftSpace p s =>
        orthantIntegral (φ i.1 i.2) z.base (fun _ : Fin 1 => (z.lift i.1).vec) ε := fun ε =>
      continuous_orthantIntegral (u := fun _ (z : LiftSpace p s) => (z.lift i.1).vec)
        LiftSpace.base.continuous
        (fun z h0 => (z.lift i.1).vec_ne_zero
          ((Submodule.mem_bot ℝ).1 (h0 ▸ hLF i.1 _ (hmem z i.1))))
        (φ i.1 i.2).continuous
        (fun _ => Sph.continuous_vec.comp (LiftSpace.lift i.1).continuous)
        (fun _ z => hLF i.1 _ (hmem z i.1)) (fun _ z => (z.lift i.1).vec_ne_zero) ε
    exact (h1 _).sub (h1 _)
  obtain ⟨z, hz⟩ := exists_forall_eq_zero (g := s) hp (fun i : Σ a, Fin (j a) => {i.1}) hψ
    (fun i γ z => by
      rw [charSign, Finset.prod_singleton]
      exact halves_sub_neg _ _ _ _)
    (by
      rw [Fintype.prod_sigma]
      simp only [Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : ∀ a, pullRing (s a) (L a).tautRing = cls 1 ((hL a).sw 1) := fun a =>
        (hL a).pullRing_section (s a) (hs a)
      rw [← Finset.prod_congr rfl fun a _ => congrArg (· ^ j a) (h1 a)] at h
      exact h)
  refine ⟨z.base, fun a => (z.lift a).vec, fun a => ⟨hmem z a, (z.lift a).norm_vec, fun b => ?_⟩⟩
  have h1 := sub_eq_zero.1 (hz ⟨a, b⟩)
  rwa [orthantIntegral_one, orthantIntegral_neg_one] at h1

end Scheme

/-! ### Flags -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The members of a flag that is given by orthogonal lines: `W a = W (a + 1) ∩ (ℝ u)ᗮ` for a unit
vector `u` of the line with the number `a`. -/
theorem fiber_orthSum_eq_inf {T : Type} [TopologicalSpace T] {m : ℕ}
    {L : Fin m → ProjectionBundle T V} (ho : Orthogonal L) {a : Fin m} (hL : (L a).HasRank 1)
    {t : T} {u : V} (hu : u ∈ (L a).fiber t) (h1 : ‖u‖ = 1) :
    (orthSum L ho (Finset.univ.filter fun i => (i : ℕ) < a)).fiber t =
      (orthSum L ho (Finset.univ.filter fun i => (i : ℕ) < a + 1)).fiber t ⊓ (ℝ ∙ u)ᗮ := by
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact one_ne_zero h1.symm
  have hS : (Finset.univ.filter fun i : Fin m => (i : ℕ) < a + 1) =
      insert a (Finset.univ.filter fun i : Fin m => (i : ℕ) < a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have ha : a ∉ Finset.univ.filter fun i : Fin m => (i : ℕ) < a := by simp
  -- The projection onto the line is zero on the vectors orthogonal to `u`.
  have key : ∀ v, (L a).pr t v = 0 ↔ ⟪u, v⟫ = 0 := fun v => by
    have h2 : ⟪u, v⟫ = ⟪u, (L a).pr t v⟫ := by rw [← (L a).symm, (L a).mem_fiber.1 hu]
    refine ⟨fun h => by rw [h2, h, inner_zero_right], fun h => ?_⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, hu⟩ : (L a).fiber t)
      fun h0 => hu0 (congrArg Subtype.val h0)).1 (hL t) ⟨_, (L a).pr_mem t v⟩
    have h3 : c • u = (L a).pr t v := congrArg Subtype.val hc
    rw [h2, ← h3, inner_smul_right, real_inner_self_eq_norm_sq, h1, one_pow, mul_one] at h
    rw [← h3, h, zero_smul]
  ext v
  rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right, ← key, hS,
    mem_fiber_orthSum, mem_fiber_orthSum, Finset.sum_insert ha]
  constructor
  · intro h
    have h2 : (L a).pr t v = 0 := by
      rw [← h, ← orthSum_pr ho]
      exact pr_orthSum_of_notMem ho _ ha t v
    exact ⟨by rw [h2, zero_add, h], h2⟩
  · rintro ⟨h, h2⟩
    rwa [h2, zero_add] at h

/-- **The Fairy Bread Sandwich theorem** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of
mass assignments*, Doc. Math. 30 (2025), Theorem 2.12 of arXiv:2303.01085v2; I. Axelrod-Freed,
P. Soberón, *Bisections of mass assignments using flags of affine spaces*). Let `V` be a Euclidean
space of dimension `d + 1`, and let `j` be a permutation of the numbers `k, …, d`. For `k ≤ a ≤ d`
let `φ a b`, `b < j a`, be continuous real functions of an `(a + 1)`-dimensional subspace of `V` and
a unit vector in it. Then there are subspaces `W k ≤ ⋯ ≤ W d ≤ W (d + 1) = V` with `dim (W a) = a`
and unit vectors `u a ∈ W (a + 1)`, `k ≤ a ≤ d`, such that `W a` is the hyperplane of `W (a + 1)`
orthogonal to `u a`, and for all `b < j a` the integrals of `φ a b (W (a + 1), ·)` over the two
halves of the unit sphere of `W (a + 1)` on the two sides of `W a` are equal. -/
theorem fairy_bread_sandwich {d k : ℕ} (hV : finrank ℝ V = d + 1) (j : ℕ → ℕ)
    (hj : Set.BijOn j (Set.Icc k d) (Set.Icc k d))
    (φ : ∀ a, Fin (j a) → C(Plane.Sphere V (a + 1), ℝ)) :
    ∃ (W : ℕ → Submodule ℝ V) (u : ℕ → V) (hW : ∀ a ≤ d + 1, finrank ℝ (W a) = a),
      Monotone W ∧ W (d + 1) = ⊤ ∧ ∀ a, k ≤ a → ∀ ha : a ≤ d,
        u a ∈ W (a + 1) ∧ ‖u a‖ = 1 ∧ W a = W (a + 1) ⊓ (ℝ ∙ u a)ᗮ ∧ ∀ b,
          ∫ v in {v : Metric.sphere (0 : W (a + 1)) 1 | 0 < ⟪((v : W (a + 1)) : V), u a⟫},
            φ a b (Plane.point (.of (W (a + 1)) (hW _ (Nat.succ_le_succ ha))) v)
              ∂(volume : Measure (W (a + 1))).toSphere =
          ∫ v in {v : Metric.sphere (0 : W (a + 1)) 1 | ⟪((v : W (a + 1)) : V), u a⟫ < 0},
            φ a b (Plane.point (.of (W (a + 1)) (hW _ (Nat.succ_le_succ ha))) v)
              ∂(volume : Measure (W (a + 1))).toSphere := by
  classical
  have := nontrivial_hRing (X := Unit)
  have hT : (trivial Unit V).HasRank (d + 1) := by rw [← hV]; exact hasRank_trivial
  obtain ⟨T, _, f, L, y, hL, ho, hs, hne⟩ := hT.exists_lines (a := 1) one_ne_zero
  rw [map_one, one_mul] at hne
  -- The numbering of the lines.
  let j' : ℕ → ℕ := fun a => if k ≤ a then j a else a
  have hj' : ∀ a < d + 1, j' a < d + 1 := fun a ha => by
    by_cases h : k ≤ a
    · have h1 := (hj.mapsTo ⟨h, by omega⟩).2
      simp only [j', ite_eq_left h]
      omega
    · simp only [j', ite_eq_right h]
      exact ha
  let σ : Fin (d + 1) → Fin (d + 1) := fun a => ⟨j' a, hj' a a.2⟩
  have hσ : Function.Injective σ := fun a b hab => by
    have h : j' a = j' b := congrArg Fin.val hab
    have ha := a.2
    have hb := b.2
    refine Fin.ext ?_
    by_cases h1 : k ≤ (a : ℕ) <;> by_cases h2 : k ≤ (b : ℕ)
    · simp only [j', ite_eq_left h1, ite_eq_left h2] at h
      exact hj.injOn ⟨h1, by omega⟩ ⟨h2, by omega⟩ h
    · simp only [j', ite_eq_left h1, ite_eq_right h2] at h
      have h3 := (hj.mapsTo ⟨h1, by omega⟩).1
      omega
    · simp only [j', ite_eq_right h1, ite_eq_left h2] at h
      have h3 := (hj.mapsTo ⟨h2, by omega⟩).1
      omega
    · simpa only [j', ite_eq_right h1, ite_eq_right h2] using h
  let M : Fin (d + 1) → ProjectionBundle T V := L ∘ σ
  have hM : Orthogonal M := ho.comp σ hσ
  have hM1 : ∀ a, ∃ hr : (M a).HasRank 1, hr.sw 1 = y (σ a) := fun a => hL (σ a)
  let E : ℕ → ProjectionBundle T V := fun a =>
    orthSum M hM (Finset.univ.filter fun i => (i : ℕ) < a)
  have hE : ∀ a ≤ d + 1, (E a).HasRank a := fun a ha => by
    have h1 := hasRank_orthSum hM hM1 (Finset.univ.filter fun i : Fin (d + 1) => (i : ℕ) < a)
    rwa [Fin.card_filter_val_lt, min_eq_right ha] at h1
  let κ := {a : Fin (d + 1) // k ≤ (a : ℕ)}
  let ψ : ∀ a : κ, Fin (j a.1) → C((E (a.1 + 1)).Sph, ℝ) := fun a b =>
    (φ a.1 b).comp
      ⟨fun z => ⟨(Plane.ofBundle (hE (a.1 + 1) a.1.2) z.pt, z.vec), z.vec_mem, z.norm_vec⟩,
        (((Plane.ofBundle (hE (a.1 + 1) a.1.2)).continuous.comp Sph.continuous_pt).prodMk
          Sph.continuous_vec).subtype_mk _⟩
  obtain ⟨t, u, hu⟩ := exists_halves_eq (κ := κ) (L := fun a => M a.1)
    (F := fun a => E (a.1 + 1)) (fun a => (hM1 a.1).choose)
    (fun a t => fiber_le_orthSum hM (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩) t)
    ψ (fun h0 => hne (by
      have h1 : ∀ a : κ, cls 1 ((hM1 a.1).choose.sw 1) ^ j a.1 =
          cls 1 (y (σ a.1)) ^ ((σ a.1 : Fin (d + 1)) : ℕ) := fun a => by
        rw [(hM1 a.1).choose_spec]
        simp only [σ, j', ite_eq_left a.2]
      rw [Finset.prod_congr rfl fun a _ => h1 a] at h0
      rw [← (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)).prod_comp,
        ← Fintype.prod_subtype_mul_prod_subtype (fun a : Fin (d + 1) => k ≤ (a : ℕ))]
      exact (congrArg (· * _) h0).trans (zero_mul _)))
  have hW : ∀ a ≤ d + 1, finrank ℝ ((E a).fiber t) = a := fun a ha => hE a ha t
  have hu' : ∃ u' : ℕ → V, ∀ a (hka : k ≤ a) (ha : a ≤ d),
      u' a = u ⟨⟨a, Nat.lt_succ_of_le ha⟩, hka⟩ :=
    ⟨fun a => if h : k ≤ a ∧ a ≤ d then u ⟨⟨a, Nat.lt_succ_of_le h.2⟩, h.1⟩ else 0,
      fun a hka ha => dite_eq_left (⟨hka, ha⟩ : k ≤ a ∧ a ≤ d)⟩
  obtain ⟨u', hu'⟩ := hu'
  refine ⟨fun a => (E a).fiber t, u', hW,
    fun a b hab => orthSum_mono hM (Finset.monotone_filter_right _ fun i _ hi => hi.trans_le hab) t,
    Submodule.eq_top_of_finrank_eq ((hW _ le_rfl).trans hV.symm), fun a hka ha => ?_⟩
  have key := hu ⟨⟨a, Nat.lt_succ_of_le ha⟩, hka⟩
  rw [← hu' a hka ha] at key
  obtain ⟨h1, h2, h3⟩ := key
  exact ⟨fiber_le_orthSum hM (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self a⟩) t h1, h2,
    fiber_orthSum_eq_inf hM (a := ⟨a, Nat.lt_succ_of_le ha⟩) (hM1 _).choose h1 h2, fun b => h3 b⟩

end TopComb.MassAssignments
