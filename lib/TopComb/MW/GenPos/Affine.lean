module

public import TopComb.PLTop.Codim
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

@[expose] public section

/-!
# Generic vertex values relative to fixed vertices (`GenPosFamStmt`, part 1)

This file is the affine geometry of the proof of `TopComb.MW.GenPosFam.genPosFamStmt`: moving the
values of a simplexwise affine map at the *free* vertices, the values at the *fixed* vertices (on
the boundary) staying put, into a position that is generic relative to a finite set `𝓛` of affine
subspaces.

**The dichotomy.** For a simplex `t` write `A t = aff P(t)` and `B t = aff P(t ∩ Z)` (`Z` the
fixed vertices). The values are *good* relative to `𝓛` (`TopComb.MW.GenPosFam.Good`) if for every
`L ∈ 𝓛` and every simplex `t`:
* either `L ∩ A t ⊆ B t` (the intersection is carried by the fixed part),
* or `L ⊔ A t` is the whole space (then `dim (L ∩ A t) = dim L + dim (A t) - d` whenever the
  intersection is nonempty, `TopComb.MW.GenPosFam.finrank_inf_add_of_sup_eq_top`).

**Why it can be achieved** (`TopComb.MW.GenPosFam.exists_good`). Move the free vertices one at a time.
A new value `p` of the vertex `e` that avoids the finitely many proper subspaces `L ⊔ aff P(S)`
(`S` the fixed and the already moved vertices of a simplex) keeps the dichotomy: if
`p ∉ L ⊔ aff S` then `L ∩ aff (S ∪ {p}) ⊆ aff S` (`TopComb.MW.GenPosFam.inf_affineSpan_insert_le`).

**Why the fixed part does not matter.** In the application the fixed values of a simplex lie in
the boundary sphere of the sup-norm cube, and so does their convex hull. Then their affine span
lies in a facet hyperplane `{± x_j = 1}`, which misses the open cube
(`TopComb.MW.GenPosFam.not_mem_ball_of_mem_affineSpan`). So only the second case of the dichotomy
contributes interior multiple points, with the expected dimension.

No general position of the fixed values is needed: this is why the statement is about the
*interior* multiple points only.
-/

noncomputable section

open Set Metric Module Geometry

namespace TopComb.MW

namespace GenPosFam

section Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The step of the dichotomy.** If `p ∉ L ⊔ aff s`, then `L ∩ aff (s ∪ {p}) ⊆ aff s`. -/
theorem inf_affineSpan_insert_le {L : AffineSubspace ℝ V} {s : Set V} {p : V}
    (hp : p ∉ L ⊔ affineSpan ℝ s) : L ⊓ affineSpan ℝ (insert p s) ≤ affineSpan ℝ s := by
  intro x hx
  obtain ⟨hxL, hxA⟩ := (AffineSubspace.mem_inf_iff x L _).1 hx
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · rw [insert_empty_eq, AffineSubspace.mem_affineSpan_singleton] at hxA
    subst hxA
    exact (hp (le_sup_left (a := L) hxL)).elim
  · rw [← affineSpan_insert_affineSpan] at hxA
    obtain ⟨r, p0, hp0, rfl⟩ :=
      (AffineSubspace.mem_affineSpan_insert_iff (subset_affineSpan ℝ s hp₁) p x).1 hxA
    by_cases hr : r = 0
    · simpa [hr] using hp0
    · exfalso
      apply hp
      set M := L ⊔ affineSpan ℝ s
      have hxM : r • (p -ᵥ p₁) +ᵥ p0 ∈ M := le_sup_left (a := L) hxL
      have hp0M : p0 ∈ M := le_sup_right (b := affineSpan ℝ s) hp0
      have hp₁M : p₁ ∈ M := le_sup_right (b := affineSpan ℝ s) (subset_affineSpan ℝ s hp₁)
      have hdir : r⁻¹ • ((r • (p -ᵥ p₁) +ᵥ p0) -ᵥ p0) ∈ M.direction :=
        M.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hxM hp0M)
      have heq : r⁻¹ • ((r • (p -ᵥ p₁) +ᵥ p0) -ᵥ p0) +ᵥ p₁ = p := by
        rw [vadd_vsub, smul_smul, inv_mul_cancel₀ hr, one_smul, vsub_vadd]
      rw [← heq]
      exact AffineSubspace.vadd_mem_of_mem_direction hdir hp₁M

/-- **Dimension count.** If `L` and `A` meet and span the whole space, then
`dim (L ∩ A) + dim V = dim L + dim A`. -/
theorem finrank_inf_add_of_sup_eq_top [FiniteDimensional ℝ V] {L A : AffineSubspace ℝ V} {x : V}
    (hxL : x ∈ L) (hxA : x ∈ A) (htop : L ⊔ A = ⊤) :
    finrank ℝ (L ⊓ A).direction + finrank ℝ V = finrank ℝ L.direction + finrank ℝ A.direction := by
  have h1 : (L ⊓ A).direction = L.direction ⊓ A.direction :=
    AffineSubspace.direction_inf_of_mem_inf ((AffineSubspace.mem_inf_iff x L A).2 ⟨hxL, hxA⟩)
  have h2 : (L ⊔ A).direction = L.direction ⊔ A.direction := by
    rw [AffineSubspace.direction_sup hxL hxA, vsub_self, Submodule.span_singleton_eq_bot.2 rfl,
      sup_bot_eq]
  rw [htop, AffineSubspace.direction_top] at h2
  rw [h1, ← finrank_top ℝ V, h2, add_comm, Submodule.finrank_sup_add_finrank_inf_eq]

/-- **Avoiding finitely many proper affine subspaces** near a given point. -/
theorem exists_near_forall_not_mem [FiniteDimensional ℝ V] {𝓠 : Set (AffineSubspace ℝ V)}
    (h𝓠 : 𝓠.Finite) (htop : ∀ Q ∈ 𝓠, Q ≠ ⊤) (p₀ : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist p p₀ < ε ∧ ∀ Q ∈ 𝓠, p ∉ Q := by
  classical
  set 𝓠' := {Q ∈ 𝓠 | ¬ (⊤ : Submodule ℝ V) ≤ Q.direction}
  have h𝓠' : 𝓠'.Finite := h𝓠.subset fun Q hQ => hQ.1
  set S := h𝓠'.toFinset
  let Q : Fin S.card → AffineSubspace ℝ V := fun j => (S.equivFin.symm j).1
  have hQ : ∀ j, ¬ (⊤ : Submodule ℝ V) ≤ (Q j).direction := fun j =>
    ((Set.Finite.mem_toFinset h𝓠').1 (S.equivFin.symm j).2).2
  have hO : ∀ v ∈ (⊤ : Submodule ℝ V), ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      p₀ + t • v ∈ Metric.ball p₀ ε := by
    intro v _
    refine ⟨ε / (‖v‖ + 1), div_pos hε (by positivity), fun t ht => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    calc t * ‖v‖ ≤ ε / (‖v‖ + 1) * ‖v‖ := by gcongr; exact ht.2.le
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  obtain ⟨p, hpO, hpQ⟩ := TopComb.exists_mem_forall_not_mem hO Q hQ
  refine ⟨p, hpO, fun Q' hQ' hpQ' => ?_⟩
  by_cases hdir : (⊤ : Submodule ℝ V) ≤ Q'.direction
  · have hne : (Q' : Set V).Nonempty := ⟨p, hpQ'⟩
    exact htop Q' hQ' ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).1
      (top_le_iff.1 hdir))
  · have hmem : Q' ∈ S := (Set.Finite.mem_toFinset h𝓠').2 ⟨hQ', hdir⟩
    apply hpQ (S.equivFin ⟨Q', hmem⟩)
    simpa [Q] using hpQ'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Good vertex values.** `P` is *good* relative to the finite set `𝓛` of affine subspaces, for
the complex `K`, the fixed vertices `Z` and the processed vertices `S`, if for every `L ∈ 𝓛` and
every simplex `t`, either `L ∩ aff P(t ∩ S) ⊆ aff P(t ∩ Z)` or `L ⊔ aff P(t ∩ S)` is the whole
space. -/
def Good (𝓛 : Set (AffineSubspace ℝ V)) (K : SimplicialComplex ℝ E) (Z S : Set E) (P : E → V) :
    Prop :=
  ∀ L ∈ 𝓛, ∀ t ∈ K.faces,
    L ⊓ affineSpan ℝ (P '' ((t : Set E) ∩ S)) ≤ affineSpan ℝ (P '' ((t : Set E) ∩ Z)) ∨
      L ⊔ affineSpan ℝ (P '' ((t : Set E) ∩ S)) = ⊤

/-- **Generic values at the free vertices.** The values at the free vertices `T` (disjoint from
the fixed vertices `Z`) can be moved, each by less than `ε`, so that the values are good relative
to a finite set `𝓛` of affine subspaces. -/
theorem exists_good [FiniteDimensional ℝ V] {𝓛 : Set (AffineSubspace ℝ V)} (h𝓛 : 𝓛.Finite)
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (Z : Set E) (P₀ : E → V) (T : Finset E)
    (hTZ : ∀ v ∈ T, v ∉ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : E → V, (∀ v, dist (P v) (P₀ v) < ε) ∧ (∀ v ∉ T, P v = P₀ v) ∧
      Good 𝓛 K Z (Z ∪ (T : Set E)) P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨P₀, fun v => by simpa using hε, fun _ _ => rfl, fun L _ t _ => Or.inl ?_⟩
    simp only [Finset.coe_empty, union_empty]
    exact inf_le_right
  | @insert e T heT ih =>
    obtain ⟨P, hPd, hPout, hPgood⟩ :=
      ih fun v hv => hTZ v (Finset.mem_insert_of_mem hv)
    have heZ : e ∉ Z := hTZ e (Finset.mem_insert_self e T)
    -- the subspaces to avoid
    set 𝓠 : Set (AffineSubspace ℝ V) :=
      {Q | Q ≠ ⊤ ∧ ∃ L ∈ 𝓛, ∃ t ∈ K.faces,
        Q = L ⊔ affineSpan ℝ (P '' ((t : Set E) ∩ (Z ∪ (T : Set E))))}
    have h𝓠 : 𝓠.Finite := by
      refine ((h𝓛.prod hK).image fun q : AffineSubspace ℝ V × Finset E =>
        q.1 ⊔ affineSpan ℝ (P '' ((q.2 : Set E) ∩ (Z ∪ (T : Set E))))).subset ?_
      rintro Q ⟨-, L, hL, t, ht, rfl⟩
      exact ⟨(L, t), ⟨hL, ht⟩, rfl⟩
    obtain ⟨p, hpd, hp𝓠⟩ := exists_near_forall_not_mem h𝓠 (fun Q hQ => hQ.1) (P₀ e) hε
    refine ⟨Function.update P e p, fun v => ?_, fun v hv => ?_, ?_⟩
    · by_cases hve : v = e
      · subst hve
        simpa using hpd
      · rw [Function.update_of_ne hve]
        exact hPd v
    · have hve : v ≠ e := fun h => hv (h ▸ Finset.mem_insert_self e T)
      rw [Function.update_of_ne hve]
      exact hPout v fun h => hv (Finset.mem_insert_of_mem h)
    · intro L hL t ht
      set S0 : Set E := (t : Set E) ∩ (Z ∪ (T : Set E)) with hS0
      have heS0 : e ∉ S0 := fun h => h.2.elim heZ heT
      have hupd : ∀ X : Set E, e ∉ X → Function.update P e p '' X = P '' X := fun X hX =>
        image_congr fun v hv => Function.update_of_ne (by rintro rfl; exact hX hv) _ _
      have hZ : Function.update P e p '' ((t : Set E) ∩ Z) = P '' ((t : Set E) ∩ Z) :=
        hupd _ fun h => heZ h.2
      rw [hZ]
      have hold := hPgood L hL t ht
      by_cases het : e ∈ t
      · have hset : (t : Set E) ∩ (Z ∪ ↑(insert e T)) = insert e S0 := by
          ext v
          simp only [Finset.coe_insert, mem_inter_iff, Finset.mem_coe, mem_union, mem_insert_iff,
            hS0]
          constructor
          · rintro ⟨hvt, hv | rfl | hv⟩
            · exact Or.inr ⟨hvt, Or.inl hv⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvt, Or.inr hv⟩
          · rintro (rfl | ⟨hvt, hv | hv⟩)
            · exact ⟨het, Or.inr (Or.inl rfl)⟩
            · exact ⟨hvt, Or.inl hv⟩
            · exact ⟨hvt, Or.inr (Or.inr hv)⟩
        rw [hset, image_insert_eq, Function.update_self, hupd _ heS0]
        rcases hold with hle | htop
        · by_cases hQ : L ⊔ affineSpan ℝ (P '' S0) = ⊤
          · right
            exact top_le_iff.1 (hQ ▸ sup_le_sup_left
              (affineSpan_mono ℝ (subset_insert _ _)) L)
          · left
            have hpQ : p ∉ L ⊔ affineSpan ℝ (P '' S0) := hp𝓠 _ ⟨hQ, L, hL, t, ht, rfl⟩
            exact (le_inf inf_le_left (inf_affineSpan_insert_le hpQ)).trans hle
        · right
          exact top_le_iff.1 (htop ▸ sup_le_sup_left (affineSpan_mono ℝ (subset_insert _ _)) L)
      · have hset : (t : Set E) ∩ (Z ∪ ↑(insert e T)) = S0 := by
          ext v
          simp only [Finset.coe_insert, mem_inter_iff, Finset.mem_coe, mem_union, mem_insert_iff,
            hS0]
          constructor
          · rintro ⟨hvt, hv | rfl | hv⟩
            · exact ⟨hvt, Or.inl hv⟩
            · exact (het hvt).elim
            · exact ⟨hvt, Or.inr hv⟩
          · rintro ⟨hvt, hv | hv⟩
            · exact ⟨hvt, Or.inl hv⟩
            · exact ⟨hvt, Or.inr (Or.inr hv)⟩
        rw [hset, hupd _ heS0]
        exact hold

end Affine

section Facet

variable {d : ℕ}

/-- **Convex subsets of the boundary sphere lie in a facet hyperplane.** If the convex hull of a
finite set `s` lies in the unit sphere of the sup norm, then its affine span misses the open unit
ball: the centroid has a coordinate `c j = ±1`, every point of `s` has the same coordinate, and so
has every point of the affine span. -/
theorem not_mem_ball_of_mem_affineSpan {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (hsub : convexHull ℝ s ⊆ sphere 0 1) {x : Fin d → ℝ} (hx : x ∈ affineSpan ℝ s) :
    x ∉ ball (0 : Fin d → ℝ) 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [AffineSubspace.span_empty] at hx
    exact (AffineSubspace.notMem_bot ℝ _ x hx).elim
  set S := hs.toFinset
  have hSne : S.Nonempty := (Set.Finite.toFinset_nonempty hs).2 hne
  set c := S.centerMass (fun _ => (1 : ℝ)) id
  have hc : c ∈ convexHull ℝ s := by
    have := S.centerMass_mem_convexHull (s := s) (w := fun _ => (1 : ℝ)) (z := id)
      (fun _ _ => zero_le_one) (by simpa using hSne.card_pos)
      (fun i hi => (Set.Finite.mem_toFinset hs).1 hi)
    exact this
  have hc1 : ‖c‖ = 1 := by simpa using hsub hc
  -- a coordinate of norm one
  obtain ⟨j, hj⟩ : ∃ j, |c j| = 1 := by
    by_contra hcon
    push Not at hcon
    have hlt : ‖c‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro j
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (by simpa [Real.norm_eq_abs] using hc1 ▸ norm_le_pi_norm c j) (hcon j)
    exact hlt.ne hc1
  set σ := c j
  have hσ : σ * σ = 1 := by
    rw [← abs_mul_abs_self, hj, one_mul]
  have hle : ∀ v ∈ s, σ * v j ≤ 1 := by
    intro v hv
    have hv1 : ‖v‖ = 1 := by simpa using hsub (subset_convexHull ℝ s hv)
    calc σ * v j ≤ |σ * v j| := le_abs_self _
      _ = |v j| := by rw [abs_mul, hj, one_mul]
      _ ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      _ = 1 := hv1
  -- every point of `s` has `σ * v j = 1`
  have hcj : c j = (S.card : ℝ)⁻¹ * ∑ v ∈ S, v j := by
    simp only [c, Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, id, one_smul]
    rw [Finset.smul_sum]
    simp [Finset.sum_apply, Finset.mul_sum]
  have hall : ∀ v ∈ s, σ * v j = 1 := by
    have hsum : ∑ v ∈ S, (1 - σ * v j) = 0 := by
      have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hSne.card_pos.ne'
      have h1 : σ * c j = 1 := hσ
      rw [hcj, ← mul_assoc, mul_comm σ, mul_assoc, Finset.mul_sum] at h1
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ v ∈ S, σ * v j = S.card := by
        field_simp at h1
        linarith
      rw [h2, sub_self]
    have hnn : ∀ v ∈ S, 0 ≤ 1 - σ * v j := fun v hv =>
      sub_nonneg.2 (hle v ((Set.Finite.mem_toFinset hs).1 hv))
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum v ((Set.Finite.mem_toFinset hs).2 hv)
    linarith
  -- the facet hyperplane
  let ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ := σ • LinearMap.proj j
  let H : AffineSubspace ℝ (Fin d → ℝ) := AffineSubspace.mk' c (LinearMap.ker ψ)
  have hmemH : ∀ y, y ∈ H ↔ σ * y j = 1 := by
    intro y
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    simp only [ψ, LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, vsub_eq_sub,
      Pi.sub_apply, smul_eq_mul]
    constructor
    · intro h
      have : σ * y j - σ * c j = 0 := by rw [← mul_sub]; exact h
      linarith [hσ]
    · intro h
      rw [mul_sub, h]
      change 1 - σ * σ = 0
      rw [hσ, sub_self]
  have hsH : affineSpan ℝ s ≤ H := affineSpan_le.2 fun v hv => (hmemH v).2 (hall v hv)
  have hxj : σ * x j = 1 := (hmemH x).1 (hsH hx)
  intro hxb
  have hxn : ‖x‖ < 1 := by simpa using hxb
  have : |x j| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxn
  have h2 : |σ * x j| = 1 := by rw [hxj, abs_one]
  rw [abs_mul, hj, one_mul] at h2
  linarith

end Facet

end GenPosFam

end TopComb.MW
