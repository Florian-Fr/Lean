module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

/-!
# Equivariant avoidance of small sets

Let `D₄` act linearly on finite-dimensional real spaces `X` and `Y`, by generators `ε₀, ε₁, τ`
with `ε₀² = ε₁² = τ² = 1`, `ε₀ε₁ = ε₁ε₀`, `τε₀ = ε₁τ` (`D4Act`), and let `H : ℝ × X → Y` be a
continuous homotopy, equivariant in the second variable. If `S ⊆ X` is compact, the group acts
freely on `S`, and every differentiable `g : ℝ × X → Y` maps `[0, 1] × S` to a set with dense
complement (for instance because `dimH (g '' ([0, 1] × S)) < dim Y`), then `H` is uniformly
approximated by equivariant homotopies with no zeros on `[0, 1] × S` (`exists_avoid`).

The proof is smooth avoidance by a Hausdorff-dimension argument; it involves no transversality.
First `H` is approximated by a smooth map (`Continuous.exists_contDiff_approx`) and averaged over
the group (`D4Act.sym`), which keeps it equivariant and close to `H`
(`exists_differentiable_equivariant_near`). Then finitely many free balls cover `S`, and on each
ball `B` in turn the map is moved by the symmetrization of `β · v`, for a bump `β` equal to `1`
near the center of `B` and supported in `B`. On `B` the symmetrization is `β · v` itself, since
the translates of `B` by the nontrivial elements are disjoint from `B` (`D4Act.sym_eq_self`). The
vector `v` is small, so no zeros return where they were removed before, and `−v` lies off the
image of `[0, 1] × S`, so the moved map has no zeros over the center of `B` (`avoid_step`).

The avoidance argument uses only these properties of the symmetrization, collected in
`TopComb.SymAvoid` (`SymAvoid.avoid_step`, `SymAvoid.avoid_finset`, `SymAvoid.exists_avoid`); the
`D₄` case is `D4Act.toSymAvoid`.
-/

noncomputable section

open Set Metric Function

namespace TopComb

/-- **Symmetrization data for equivariant avoidance.** An equivariance predicate on homotopies
`ℝ × X → Y`, a symmetrization `sym` into equivariant maps with norm bound `K`, and the free balls,
on which the symmetrization of a map supported in the ball is the map itself; for instance a
linear action of `D₄` (`Dihedral.D4Act.toSymAvoid`). The avoidance argument (`SymAvoid.avoid_step`,
`SymAvoid.avoid_finset`, `SymAvoid.exists_avoid`) only uses these properties. -/
structure SymAvoid (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- Equivariance of a homotopy `ℝ × X → Y` in the second variable. -/
  Equivariant : (ℝ × X → Y) → Prop
  /-- The symmetrization. -/
  sym : (ℝ × X → Y) → ℝ × X → Y
  /-- A bound for the norm of the symmetrization. -/
  K : ℝ
  /-- The ball `B(z₀, r)` is disjoint from its translates by the nontrivial elements. -/
  FreeBall : X → ℝ → Prop
  one_le_K : 1 ≤ K
  sym_equivariant : ∀ f, Equivariant (sym f)
  equivariant_add : ∀ {h g : ℝ × X → Y}, Equivariant h → Equivariant g →
    Equivariant fun p => h p + g p
  norm_sym_le : ∀ {f : ℝ × X → Y} {δ : ℝ}, (∀ q, ‖f q‖ ≤ δ) → ∀ p, ‖sym f p‖ ≤ K * δ
  differentiable_sym : ∀ {f : ℝ × X → Y}, Differentiable ℝ f → Differentiable ℝ (sym f)
  sym_eq_self : ∀ {f : ℝ × X → Y} {z₀ : X} {r : ℝ}, FreeBall z₀ r →
    (∀ p : ℝ × X, p.2 ∉ ball z₀ r → f p = 0) → ∀ {p : ℝ × X}, p.2 ∈ ball z₀ r → sym f p = f p

namespace SymAvoid

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : SymAvoid X Y)

/-- **One avoidance step**, on a free ball `B(z₀, r)`: an equivariant differentiable `h` with no
zeros on a compact set `C` is moved by less than `η` to one with no zeros on `C` and none on the
points of `R` over `closedBall z₀ (r / 2)`, provided `h '' R` has dense complement. -/
theorem avoid_step [FiniteDimensional ℝ X] {h : ℝ × X → Y} (hd : Differentiable ℝ h)
    (he : D.Equivariant h) {C : Set (ℝ × X)} (hC : IsCompact C) (hCh : ∀ p ∈ C, h p ≠ 0)
    {R : Set (ℝ × X)} (hR : Dense (h '' R)ᶜ) {z₀ : X} {r : ℝ} (hr : 0 < r)
    (hB : D.FreeBall z₀ r) {η : ℝ} (hη : 0 < η) :
    ∃ h' : ℝ × X → Y, Differentiable ℝ h' ∧ D.Equivariant h' ∧ (∀ p, ‖h' p - h p‖ < η) ∧
      (∀ p ∈ C, h' p ≠ 0) ∧ ∀ p ∈ R, p.2 ∈ closedBall z₀ (r / 2) → h' p ≠ 0 := by
  -- a margin `μ` of `h` on `C`
  obtain ⟨μ, hμ, hμC⟩ : ∃ μ > 0, ∀ p ∈ C, μ ≤ ‖h p‖ := by
    rcases C.eq_empty_or_nonempty with hC0 | hCne
    · exact ⟨1, one_pos, by simp [hC0]⟩
    · obtain ⟨q, hq, hqmin⟩ := hC.exists_isMinOn hCne
        (continuous_norm.comp hd.continuous).continuousOn
      exact ⟨‖h q‖, norm_pos_iff.2 (hCh q hq), fun p hp => hqmin hp⟩
  have hK := D.one_le_K
  set ρ := min μ η / (2 * D.K)
  have hρ : 0 < ρ := by positivity
  obtain ⟨w, hwball, hwR⟩ := hR.inter_open_nonempty (ball 0 ρ) isOpen_ball (nonempty_ball.2 hρ)
  rw [mem_ball_zero_iff] at hwball
  let β : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : ℝ × X → Y := fun p => β p.2 • (-w)
  have hf : ∀ q, ‖f q‖ ≤ ‖w‖ := fun q => by
    simp only [f, norm_smul, norm_neg, Real.norm_of_nonneg (β.nonneg' _)]
    exact mul_le_of_le_one_left (norm_nonneg _) β.le_one
  have hfd : Differentiable ℝ f :=
    ((β.contDiff (n := 1)).differentiable one_ne_zero |>.comp differentiable_snd).smul_const _
  have hsym : ∀ p, ‖D.sym f p‖ < min μ η := fun p => by
    have := D.norm_sym_le hf p
    have h2 : D.K * ‖w‖ < D.K * ρ := mul_lt_mul_of_pos_left hwball (by linarith)
    have h3 : D.K * ρ = min μ η / 2 := by
      simp only [ρ]; field_simp
    have h4 : 0 < min μ η := lt_min hμ hη
    linarith
  refine ⟨fun p => h p + D.sym f p, hd.add (D.differentiable_sym hfd),
    D.equivariant_add he (D.sym_equivariant f), fun p => ?_, fun p hp => ?_, fun p hp hpB => ?_⟩
  · simpa using (hsym p).trans_le (min_le_right _ _)
  · have h1 := hμC p hp
    have h2 := (hsym p).trans_le (min_le_left _ _)
    intro h0
    have : ‖h p‖ ≤ ‖D.sym f p‖ := by
      rw [show h p = -D.sym f p from eq_neg_of_add_eq_zero_left h0, norm_neg]
    linarith
  · have hpB' : p.2 ∈ ball z₀ r := closedBall_subset_ball (half_lt_self hr) hpB
    have hsupp : ∀ q : ℝ × X, q.2 ∉ ball z₀ r → f q = 0 := fun q hq => by
      simp only [f]
      rw [β.zero_of_le_dist (not_lt.1 fun h' => hq (mem_ball.2 h')), zero_smul]
    show h p + D.sym f p ≠ 0
    rw [D.sym_eq_self hB hsupp hpB']
    simp only [f]
    rw [β.one_of_mem_closedBall hpB, one_smul, ← sub_eq_add_neg, sub_ne_zero]
    exact fun hw => hwR ⟨p, hp, hw⟩

/-- **Iterated avoidance** over finitely many free balls. -/
theorem avoid_finset [FiniteDimensional ℝ X] {ι : Type*} (s : Finset ι) (z : ι → X) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) (hB : ∀ i ∈ s, D.FreeBall (z i) (r i)) {R : Set (ℝ × X)}
    (hR : ∀ g : ℝ × X → Y, Differentiable ℝ g → Dense (g '' R)ᶜ)
    (hRc : ∀ i ∈ s, IsCompact {p ∈ R | p.2 ∈ closedBall (z i) (r i / 2)}) :
    ∀ {h : ℝ × X → Y}, Differentiable ℝ h → D.Equivariant h → ∀ {C : Set (ℝ × X)},
      IsCompact C → (∀ p ∈ C, h p ≠ 0) → ∀ {η : ℝ}, 0 < η →
      ∃ h' : ℝ × X → Y, Differentiable ℝ h' ∧ D.Equivariant h' ∧ (∀ p, ‖h' p - h p‖ < η) ∧
        (∀ p ∈ C, h' p ≠ 0) ∧ ∀ i ∈ s, ∀ p ∈ R, p.2 ∈ closedBall (z i) (r i / 2) → h' p ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h hd he C _ hCh η hη
    exact ⟨h, hd, he, fun p => by simpa using hη, hCh, by simp⟩
  | insert i s hi ih =>
    intro h hd he C hC hCh η hη
    obtain ⟨h₁, hd₁, he₁, hη₁, hC₁, hs₁⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      (fun j hj => hB j (Finset.mem_insert_of_mem hj))
      (fun j hj => hRc j (Finset.mem_insert_of_mem hj)) hd he hC hCh (half_pos hη)
    let C' := C ∪ ⋃ j ∈ s, {p ∈ R | p.2 ∈ closedBall (z j) (r j / 2)}
    have hC' : IsCompact C' := hC.union (s.isCompact_biUnion fun j hj =>
      hRc j (Finset.mem_insert_of_mem hj))
    have hC'h : ∀ p ∈ C', h₁ p ≠ 0 := by
      rintro p (hp | hp)
      · exact hC₁ p hp
      · simp only [mem_iUnion] at hp
        obtain ⟨j, hj, hpR, hpB⟩ := hp
        exact hs₁ j hj p hpR hpB
    obtain ⟨h₂, hd₂, he₂, hη₂, hC₂, hB₂⟩ := D.avoid_step hd₁ he₁ hC' hC'h (hR h₁ hd₁)
      (hr i (Finset.mem_insert_self i s)) (hB i (Finset.mem_insert_self i s)) (half_pos hη)
    refine ⟨h₂, hd₂, he₂, fun p => ?_, fun p hp => hC₂ p (Or.inl hp), fun j hj p hpR hpB => ?_⟩
    · calc ‖h₂ p - h p‖ = ‖(h₂ p - h₁ p) + (h₁ p - h p)‖ := by congr 1; abel
        _ ≤ ‖h₂ p - h₁ p‖ + ‖h₁ p - h p‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add (hη₂ p) (hη₁ p)
        _ = η := add_halves η
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hB₂ p hpR hpB
      · exact hC₂ p (Or.inr (mem_biUnion hj ⟨hpR, hpB⟩))

/-- **Equivariant avoidance.** Let `H` be a homotopy that is uniformly approximated by
differentiable equivariant ones, `S ⊆ X` compact and covered by free balls, and suppose every
differentiable `g : ℝ × X → Y` maps `[0, 1] × S` to a set with dense complement. Then for every
`η > 0` there is a continuous equivariant `H'` with `‖H' − H‖ < η` and no zeros on
`[0, 1] × S`. -/
theorem exists_avoid [FiniteDimensional ℝ X] {H : ℝ × X → Y}
    (hnear : ∀ η > 0, ∃ h : ℝ × X → Y, Differentiable ℝ h ∧ D.Equivariant h ∧
      ∀ p, ‖h p - H p‖ < η)
    {S : Set X} (hS : IsCompact S) (hball : ∀ z ∈ S, ∃ r > 0, D.FreeBall z r)
    (hR : ∀ g : ℝ × X → Y, Differentiable ℝ g → Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H' : ℝ × X → Y, Continuous H' ∧ D.Equivariant H' ∧ (∀ p, ‖H' p - H p‖ < η) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H' (t, z) ≠ 0 := by
  choose! r hr hB using hball
  obtain ⟨s, hsS, hcov⟩ := hS.elim_nhds_subcover (fun z => ball z (r z / 2))
    fun z hz => ball_mem_nhds z (half_pos (hr z hz))
  obtain ⟨h₀, hd₀, he₀, hη₀⟩ := hnear _ (half_pos hη)
  have hRc : ∀ i ∈ s, IsCompact {p ∈ Icc (0 : ℝ) 1 ×ˢ S | p.2 ∈ closedBall i (r i / 2)} :=
    fun i _ => (isCompact_Icc.prod hS).inter_right
      (isClosed_closedBall.preimage continuous_snd)
  obtain ⟨h', hd', he', hη', -, hs'⟩ := D.avoid_finset s id r (fun i hi => hr i (hsS i hi))
    (fun i hi => hB i (hsS i hi)) hR hRc hd₀ he₀ isCompact_empty (by simp) (half_pos hη)
  refine ⟨h', hd'.continuous, he', fun p => ?_, fun t ht z hz => ?_⟩
  · calc ‖h' p - H p‖ = ‖(h' p - h₀ p) + (h₀ p - H p)‖ := by congr 1; abel
      _ ≤ ‖h' p - h₀ p‖ + ‖h₀ p - H p‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hη' p) (hη₀ p)
      _ = η := add_halves η
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz)
    exact hs' i hi (t, z) ⟨ht, hz⟩ (ball_subset_closedBall hzi)

end SymAvoid

end TopComb

namespace TopComb.Dihedral

/-- A linear action of `D₄` on `X` and `Y`, given by the generators `ε₀, ε₁, τ` and their
relations. -/
structure D4Act (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- `ε₀` on `X`. -/
  A₀ : X →L[ℝ] X
  /-- `ε₁` on `X`. -/
  A₁ : X →L[ℝ] X
  /-- `τ` on `X`. -/
  Aτ : X →L[ℝ] X
  /-- `ε₀` on `Y`. -/
  T₀ : Y →L[ℝ] Y
  /-- `ε₁` on `Y`. -/
  T₁ : Y →L[ℝ] Y
  /-- `τ` on `Y`. -/
  Tτ : Y →L[ℝ] Y
  A₀_A₀ : ∀ z, A₀ (A₀ z) = z
  A₁_A₁ : ∀ z, A₁ (A₁ z) = z
  Aτ_Aτ : ∀ z, Aτ (Aτ z) = z
  A₀_A₁ : ∀ z, A₀ (A₁ z) = A₁ (A₀ z)
  Aτ_A₀ : ∀ z, Aτ (A₀ z) = A₁ (Aτ z)
  T₀_T₀ : ∀ y, T₀ (T₀ y) = y
  T₁_T₁ : ∀ y, T₁ (T₁ y) = y
  Tτ_Tτ : ∀ y, Tτ (Tτ y) = y
  T₀_T₁ : ∀ y, T₀ (T₁ y) = T₁ (T₀ y)
  Tτ_T₀ : ∀ y, Tτ (T₀ y) = T₁ (Tτ y)

namespace D4Act

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : D4Act X Y)

theorem Aτ_A₁ (z : X) : D.Aτ (D.A₁ z) = D.A₀ (D.Aτ z) := by
  have h := D.Aτ_A₀ (D.Aτ z)
  rw [D.Aτ_Aτ] at h
  rw [← h, D.Aτ_Aτ]

theorem Tτ_T₁ (y : Y) : D.Tτ (D.T₁ y) = D.T₀ (D.Tτ y) := by
  have h := D.Tτ_T₀ (D.Tτ y)
  rw [D.Tτ_Tτ] at h
  rw [← h, D.Tτ_Tτ]

/-- Equivariance of a homotopy `ℝ × X → Y` in the second variable. -/
structure Equivariant (h : ℝ × X → Y) : Prop where
  map_A₀ : ∀ t z, h (t, D.A₀ z) = D.T₀ (h (t, z))
  map_A₁ : ∀ t z, h (t, D.A₁ z) = D.T₁ (h (t, z))
  map_Aτ : ∀ t z, h (t, D.Aτ z) = D.Tτ (h (t, z))

/-- The sum over the Klein four-group `⟨ε₀, ε₁⟩` of the translates `g⁻¹ ∘ f ∘ g`. -/
def sym₁ (f : ℝ × X → Y) (p : ℝ × X) : Y :=
  f p + D.T₀ (f (p.1, D.A₀ p.2)) + D.T₁ (f (p.1, D.A₁ p.2)) +
    D.T₀ (D.T₁ (f (p.1, D.A₀ (D.A₁ p.2))))

/-- The sum over `D₄` of the translates `g⁻¹ ∘ f ∘ g`. -/
def sym (f : ℝ × X → Y) (p : ℝ × X) : Y :=
  D.sym₁ f p + D.Tτ (D.sym₁ f (p.1, D.Aτ p.2))

theorem sym₁_A₀ (f : ℝ × X → Y) (t : ℝ) (z : X) :
    D.sym₁ f (t, D.A₀ z) = D.T₀ (D.sym₁ f (t, z)) := by
  simp only [sym₁, map_add, D.A₀_A₀, D.T₀_T₀, ← D.A₀_A₁]
  abel

theorem sym₁_A₁ (f : ℝ × X → Y) (t : ℝ) (z : X) :
    D.sym₁ f (t, D.A₁ z) = D.T₁ (D.sym₁ f (t, z)) := by
  simp only [sym₁, map_add, D.A₁_A₁, D.T₁_T₁, ← D.T₀_T₁]
  abel

theorem sym_equivariant (f : ℝ × X → Y) : D.Equivariant (D.sym f) where
  map_A₀ t z := by
    simp only [sym, D.sym₁_A₀, D.Aτ_A₀, D.sym₁_A₁, map_add, D.Tτ_T₁]
  map_A₁ t z := by
    simp only [sym, D.sym₁_A₁, D.Aτ_A₁, D.sym₁_A₀, map_add, D.Tτ_T₀]
  map_Aτ t z := by
    simp only [sym, D.Aτ_Aτ, map_add, D.Tτ_Tτ]
    abel

theorem sym_of_equivariant {f : ℝ × X → Y} (hf : D.Equivariant f) (p : ℝ × X) :
    D.sym f p = (8 : ℝ) • f p := by
  have h₁ (q : ℝ × X) : D.sym₁ f q = (4 : ℝ) • f q := by
    obtain ⟨t, z⟩ := q
    simp only [sym₁, hf.map_A₀, hf.map_A₁, D.T₀_T₀, D.T₁_T₁, ← D.T₀_T₁]
    module
  obtain ⟨t, z⟩ := p
  rw [sym, h₁, h₁, hf.map_Aτ, map_smul, D.Tτ_Tτ]
  module

theorem sym_sub (f g : ℝ × X → Y) (p : ℝ × X) :
    D.sym (fun q => f q - g q) p = D.sym f p - D.sym g p := by
  simp only [sym, sym₁, map_sub, map_add]
  abel

/-- A bound for the norm of the symmetrization. -/
def K : ℝ := (1 + ‖D.Tτ‖) * (1 + ‖D.T₀‖ + ‖D.T₁‖ + ‖D.T₀‖ * ‖D.T₁‖)

theorem one_le_K : 1 ≤ D.K := by
  unfold K
  nlinarith [norm_nonneg D.Tτ, norm_nonneg D.T₀, norm_nonneg D.T₁,
    mul_nonneg (norm_nonneg D.T₀) (norm_nonneg D.T₁),
    mul_nonneg (norm_nonneg D.Tτ) (add_nonneg (add_nonneg (norm_nonneg D.T₀)
      (norm_nonneg D.T₁)) (mul_nonneg (norm_nonneg D.T₀) (norm_nonneg D.T₁)))]

theorem norm_sym₁_le {f : ℝ × X → Y} {δ : ℝ} (hf : ∀ q, ‖f q‖ ≤ δ) (p : ℝ × X) :
    ‖D.sym₁ f p‖ ≤ (1 + ‖D.T₀‖ + ‖D.T₁‖ + ‖D.T₀‖ * ‖D.T₁‖) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf p)
  have h0 := (D.T₀.le_opNorm (f (p.1, D.A₀ p.2))).trans
    (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))
  have h1 := (D.T₁.le_opNorm (f (p.1, D.A₁ p.2))).trans
    (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))
  have h01 : ‖D.T₀ (D.T₁ (f (p.1, D.A₀ (D.A₁ p.2))))‖ ≤ ‖D.T₀‖ * ‖D.T₁‖ * δ :=
    (D.T₀.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((D.T₁.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))) (norm_nonneg _))
  calc ‖D.sym₁ f p‖ ≤ ‖f p‖ + ‖D.T₀ (f (p.1, D.A₀ p.2))‖ + ‖D.T₁ (f (p.1, D.A₁ p.2))‖ +
        ‖D.T₀ (D.T₁ (f (p.1, D.A₀ (D.A₁ p.2))))‖ := norm_add₄_le
    _ ≤ δ + ‖D.T₀‖ * δ + ‖D.T₁‖ * δ + ‖D.T₀‖ * ‖D.T₁‖ * δ := by gcongr; exact hf p
    _ = _ := by ring

theorem norm_sym_le {f : ℝ × X → Y} {δ : ℝ} (hf : ∀ q, ‖f q‖ ≤ δ) (p : ℝ × X) :
    ‖D.sym f p‖ ≤ D.K * δ := by
  have h1 := D.norm_sym₁_le hf p
  have h2 := (D.Tτ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (D.norm_sym₁_le hf (p.1, D.Aτ p.2)) (norm_nonneg D.Tτ))
  calc ‖D.sym f p‖ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = D.K * δ := by unfold K; ring

theorem differentiable_sym {f : ℝ × X → Y} (hf : Differentiable ℝ f) :
    Differentiable ℝ (D.sym f) := by
  have hc (A : X →L[ℝ] X) : Differentiable ℝ fun p : ℝ × X => f (p.1, A p.2) :=
    hf.comp (differentiable_fst.prodMk (A.differentiable.comp differentiable_snd))
  have h₁ : Differentiable ℝ (D.sym₁ f) := by
    unfold sym₁
    exact ((hf.add (D.T₀.differentiable.comp (hc D.A₀))).add
      (D.T₁.differentiable.comp (hc D.A₁))).add
      (D.T₀.differentiable.comp (D.T₁.differentiable.comp (hc (D.A₀.comp D.A₁))))
  unfold sym
  exact h₁.add (D.Tτ.differentiable.comp (h₁.comp
    (differentiable_fst.prodMk (D.Aτ.differentiable.comp differentiable_snd))))

/-- No nontrivial element of the group fixes `z`. -/
def Free (z : X) : Prop :=
  D.A₀ z ≠ z ∧ D.A₁ z ≠ z ∧ D.A₀ (D.A₁ z) ≠ z ∧ D.Aτ z ≠ z ∧ D.A₀ (D.Aτ z) ≠ z ∧
    D.A₁ (D.Aτ z) ≠ z ∧ D.A₀ (D.A₁ (D.Aτ z)) ≠ z

/-- The ball `B(z₀, r)` is disjoint from its translates by the nontrivial elements. -/
def FreeBall (z₀ : X) (r : ℝ) : Prop :=
  ∀ z ∈ ball z₀ r, D.A₀ z ∉ ball z₀ r ∧ D.A₁ z ∉ ball z₀ r ∧ D.A₀ (D.A₁ z) ∉ ball z₀ r ∧
    D.Aτ z ∉ ball z₀ r ∧ D.A₀ (D.Aτ z) ∉ ball z₀ r ∧ D.A₁ (D.Aτ z) ∉ ball z₀ r ∧
    D.A₀ (D.A₁ (D.Aτ z)) ∉ ball z₀ r

omit [NormedSpace ℝ Y] in
theorem exists_ball_of_ne (g : X →L[ℝ] X) {z₀ : X} (h : g z₀ ≠ z₀) :
    ∃ r > 0, ∀ z ∈ ball z₀ r, r ≤ ‖g z - z₀‖ := by
  have hd : 0 < ‖g z₀ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hg : 0 < ‖g‖ + 1 := by positivity
  refine ⟨‖g z₀ - z₀‖ / (2 * (‖g‖ + 1)), by positivity, fun z hz => ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : ‖g z - g z₀‖ ≤ ‖g‖ * ‖z - z₀‖ := by rw [← map_sub]; exact g.le_opNorm _
  have h2 : ‖g z₀ - z₀‖ ≤ ‖g z - z₀‖ + ‖g z - g z₀‖ := by
    calc ‖g z₀ - z₀‖ = ‖(g z - z₀) - (g z - g z₀)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  set d := ‖g z₀ - z₀‖
  have h3 : (‖g‖ + 1) * (d / (2 * (‖g‖ + 1))) = d / 2 := by field_simp
  have h4 : ‖g‖ * ‖z - z₀‖ ≤ (‖g‖ + 1) * (d / (2 * (‖g‖ + 1))) := by
    nlinarith [norm_nonneg g, norm_nonneg (z - z₀)]
  have h5 : d / (2 * (‖g‖ + 1)) ≤ d / 2 := by
    apply div_le_div_of_nonneg_left hd.le (by norm_num); nlinarith [norm_nonneg g]
  linarith

omit [NormedSpace ℝ Y] in
theorem notMem_ball_of_le {g : X →L[ℝ] X} {z₀ z : X} {r r' : ℝ}
    (h : ∀ z ∈ ball z₀ r, r ≤ ‖g z - z₀‖) (hr' : r' ≤ r) (hz : z ∈ ball z₀ r') :
    g z ∉ ball z₀ r' := by
  intro hgz
  have := h z (ball_subset_ball hr' hz)
  rw [mem_ball, dist_eq_norm] at hgz
  linarith

theorem Free.exists_freeBall {z₀ : X} (hz : D.Free z₀) : ∃ r > 0, D.FreeBall z₀ r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hz
  obtain ⟨r₁, hr₁, k₁⟩ := exists_ball_of_ne D.A₀ h1
  obtain ⟨r₂, hr₂, k₂⟩ := exists_ball_of_ne D.A₁ h2
  obtain ⟨r₃, hr₃, k₃⟩ := exists_ball_of_ne (D.A₀.comp D.A₁) h3
  obtain ⟨r₄, hr₄, k₄⟩ := exists_ball_of_ne D.Aτ h4
  obtain ⟨r₅, hr₅, k₅⟩ := exists_ball_of_ne (D.A₀.comp D.Aτ) h5
  obtain ⟨r₆, hr₆, k₆⟩ := exists_ball_of_ne (D.A₁.comp D.Aτ) h6
  obtain ⟨r₇, hr₇, k₇⟩ := exists_ball_of_ne (D.A₀.comp (D.A₁.comp D.Aτ)) h7
  set r := min r₁ (min r₂ (min r₃ (min r₄ (min r₅ (min r₆ r₇)))))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun z hz => ⟨notMem_ball_of_le k₁ (by simp [r]) hz,
    notMem_ball_of_le k₂ (by simp [r]) hz,
    by simpa using notMem_ball_of_le k₃ (by simp [r]) hz,
    notMem_ball_of_le k₄ (by simp [r]) hz,
    by simpa using notMem_ball_of_le k₅ (by simp [r]) hz,
    by simpa using notMem_ball_of_le k₆ (by simp [r]) hz,
    by simpa using notMem_ball_of_le k₇ (by simp [r]) hz⟩⟩

/-- On a free ball, the symmetrization of a map supported in the ball is the map itself. -/
theorem sym_eq_self {f : ℝ × X → Y} {z₀ : X} {r : ℝ} (hB : D.FreeBall z₀ r)
    (hf : ∀ p : ℝ × X, p.2 ∉ ball z₀ r → f p = 0) {p : ℝ × X} (hp : p.2 ∈ ball z₀ r) :
    D.sym f p = f p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hB p.2 hp
  simp only [sym, sym₁, hf (p.1, _) h1, hf (p.1, _) h2, hf (p.1, _) h3, hf (p.1, _) h4,
    hf (p.1, _) h5, hf (p.1, _) h6, hf (p.1, _) h7, map_zero, add_zero]

/-- **Smoothing.** A continuous equivariant homotopy is uniformly approximated by differentiable
equivariant ones. -/
theorem exists_differentiable_equivariant_near [FiniteDimensional ℝ X] {H : ℝ × X → Y}
    (hH : Continuous H) (he : D.Equivariant H) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ × X → Y, Differentiable ℝ h ∧ D.Equivariant h ∧ ∀ p, ‖h p - H p‖ < η := by
  have hK := D.one_le_K
  obtain ⟨g, hg, hgH, -⟩ := hH.exists_contDiff_approx 1 (ε := fun _ => η / D.K)
    continuous_const fun _ => by positivity
  refine ⟨fun p => (8 : ℝ)⁻¹ • D.sym g p,
    (D.differentiable_sym (hg.differentiable one_ne_zero)).const_smul _, ⟨fun t z => ?_,
      fun t z => ?_, fun t z => ?_⟩, fun p => ?_⟩
  · rw [(D.sym_equivariant g).map_A₀, map_smul]
  · rw [(D.sym_equivariant g).map_A₁, map_smul]
  · rw [(D.sym_equivariant g).map_Aτ, map_smul]
  · have hb : ∀ q, ‖g q - H q‖ ≤ η / D.K := fun q => by
      rw [← dist_eq_norm]; exact (hgH q).le
    have := D.norm_sym_le hb p
    rw [D.sym_sub, D.sym_of_equivariant he] at this
    have h8 : (8 : ℝ)⁻¹ • D.sym g p - H p = (8 : ℝ)⁻¹ • (D.sym g p - (8 : ℝ) • H p) := by
      rw [smul_sub, smul_smul]; norm_num
    rw [h8, norm_smul, mul_div_cancel₀ _ (by positivity : D.K ≠ 0)] at *
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith

theorem equivariant_add {h g : ℝ × X → Y} (hh : D.Equivariant h) (hg : D.Equivariant g) :
    D.Equivariant fun p => h p + g p where
  map_A₀ t z := by simp only [hh.map_A₀, hg.map_A₀, map_add]
  map_A₁ t z := by simp only [hh.map_A₁, hg.map_A₁, map_add]
  map_Aτ t z := by simp only [hh.map_Aτ, hg.map_Aτ, map_add]

/-- The symmetrization data of the action, for the avoidance argument of `SymAvoid`. -/
def toSymAvoid : SymAvoid X Y where
  Equivariant := D.Equivariant
  sym := D.sym
  K := D.K
  FreeBall := D.FreeBall
  one_le_K := D.one_le_K
  sym_equivariant := D.sym_equivariant
  equivariant_add := D.equivariant_add
  norm_sym_le := D.norm_sym_le
  differentiable_sym := D.differentiable_sym
  sym_eq_self := D.sym_eq_self

/-- **One avoidance step**, on a free ball `B(z₀, r)`: an equivariant differentiable `h` with no
zeros on a compact set `C` is moved by less than `η` to one with no zeros on `C` and none on the
points of `R` over `closedBall z₀ (r / 2)`, provided `h '' R` has dense complement. -/
theorem avoid_step [FiniteDimensional ℝ X] {h : ℝ × X → Y} (hd : Differentiable ℝ h)
    (he : D.Equivariant h) {C : Set (ℝ × X)} (hC : IsCompact C) (hCh : ∀ p ∈ C, h p ≠ 0)
    {R : Set (ℝ × X)} (hR : Dense (h '' R)ᶜ) {z₀ : X} {r : ℝ} (hr : 0 < r)
    (hB : D.FreeBall z₀ r) {η : ℝ} (hη : 0 < η) :
    ∃ h' : ℝ × X → Y, Differentiable ℝ h' ∧ D.Equivariant h' ∧ (∀ p, ‖h' p - h p‖ < η) ∧
      (∀ p ∈ C, h' p ≠ 0) ∧ ∀ p ∈ R, p.2 ∈ closedBall z₀ (r / 2) → h' p ≠ 0 :=
  D.toSymAvoid.avoid_step hd he hC hCh hR hr hB hη

/-- **Iterated avoidance** over finitely many free balls. -/
theorem avoid_finset [FiniteDimensional ℝ X] {ι : Type*} (s : Finset ι) (z : ι → X) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) (hB : ∀ i ∈ s, D.FreeBall (z i) (r i)) {R : Set (ℝ × X)}
    (hR : ∀ g : ℝ × X → Y, Differentiable ℝ g → Dense (g '' R)ᶜ)
    (hRc : ∀ i ∈ s, IsCompact {p ∈ R | p.2 ∈ closedBall (z i) (r i / 2)}) :
    ∀ {h : ℝ × X → Y}, Differentiable ℝ h → D.Equivariant h → ∀ {C : Set (ℝ × X)},
      IsCompact C → (∀ p ∈ C, h p ≠ 0) → ∀ {η : ℝ}, 0 < η →
      ∃ h' : ℝ × X → Y, Differentiable ℝ h' ∧ D.Equivariant h' ∧ (∀ p, ‖h' p - h p‖ < η) ∧
        (∀ p ∈ C, h' p ≠ 0) ∧ ∀ i ∈ s, ∀ p ∈ R, p.2 ∈ closedBall (z i) (r i / 2) → h' p ≠ 0 :=
  D.toSymAvoid.avoid_finset s z r hr hB hR hRc

/-- **Equivariant avoidance.** Let `H` be a continuous equivariant homotopy, `S ⊆ X` compact with
free action, and suppose every differentiable `g : ℝ × X → Y` maps `[0, 1] × S` to a set with
dense complement. Then for every `η > 0` there is a continuous equivariant `H'` with
`‖H' − H‖ < η` and no zeros on `[0, 1] × S`. -/
theorem exists_avoid [FiniteDimensional ℝ X] {H : ℝ × X → Y} (hH : Continuous H)
    (he : D.Equivariant H) {S : Set X} (hS : IsCompact S) (hfree : ∀ z ∈ S, D.Free z)
    (hR : ∀ g : ℝ × X → Y, Differentiable ℝ g → Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H' : ℝ × X → Y, Continuous H' ∧ D.Equivariant H' ∧ (∀ p, ‖H' p - H p‖ < η) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H' (t, z) ≠ 0 :=
  D.toSymAvoid.exists_avoid (fun _ hη' => D.exists_differentiable_equivariant_near hH he hη') hS
    (fun z hz => (hfree z hz).exists_freeBall) hR hη

end D4Act

end TopComb.Dihedral
