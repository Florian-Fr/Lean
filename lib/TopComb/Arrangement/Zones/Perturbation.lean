module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Topology.Order.DenselyOrdered
public import TopComb.Arrangement.Zones.Basic

/-!
# Perturbation of the zone of a hyperplane

Let `f` be an arbitrary finite arrangement and let `G` be the hyperplane `g = 0`. The arrangement
and the hyperplane can be moved a little such that the hyperplanes and `G` together are in general
position, every cell that meets `G` corresponds to a cell with the same signs that meets the moved
hyperplane `G`, and every `k`-face of such a cell corresponds to a `k`-face of the moved cell.
Different faces correspond to different faces. So the largest numbers of faces occur for simple
arrangements.

The perturbation has two steps. First the hyperplanes are translated: `f i` is replaced by
`f i + t c i` with a small number `t > 0` and generic numbers `c i`. Let `F` be a face of a cell
`C`, and let `x` be a point of `F`. The forms through `x` give the polyhedral cone of `C` at `x`.
The translated forms through `x` give a polyhedron, and close to `x` this polyhedron is
`x + t P` for a polyhedron `P` that does not depend on `t`. The face of `F` in the moved arrangement
is given by a point `x + t w`, where `w` is a point of `P` on as many of the hyperplanes as
possible. After this step, the hyperplanes through any point have linearly independent equations.
Then every small perturbation has all sign vectors of the arrangement, and the second step is a
perturbation into general position.

## Main results

* `AffineArrangement.exists_simple_perturbation_cells`: the perturbation.
* `AffineArrangement.exists_simple_forall_ncard_facesOfCellsMeeting_le`: simple arrangements have
  the largest numbers of faces, and also the largest numbers of incidences of faces and cells, for
  the cells that meet a hyperplane.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.4.
-/

@[expose] public section

open Module Filter Topology
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {g : V →ᵃ[K] K} {σ τ ρ : ι → SignType} {x : V}

/-! ### A point of a polyhedron on many hyperplanes -/

/-- A polyhedron that is not empty contains a point `w` such that all forms are constant on the
intersection of the hyperplanes through `w`. -/
private theorem exists_mem_closedFace_forall_linear_eq_zero (h : (closedFace f τ).Nonempty) :
    ∃ w ∈ closedFace f τ, ∀ v, (∀ k, f k w = 0 → (f k).linear v = 0) →
      ∀ k, (f k).linear v = 0 := by
  classical
  obtain ⟨_, ⟨w, hw, rfl⟩, hmax⟩ := Set.exists_max_image (zeroIndices f '' closedFace f τ)
    Finset.card (Set.toFinite _) (h.image _)
  refine ⟨w, hw, fun v hv => ?_⟩
  by_contra! hne
  obtain ⟨k₀, hk₀⟩ := hne
  -- the hyperplane that is closest to `w` in the direction `v`
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun k => (f k).linear v ≠ 0).exists_min_image
    (fun k => |f k w / (f k).linear v|) ⟨k₀, by simpa using hk₀⟩
  have hk : (f k).linear v ≠ 0 := by simpa using hk
  have hkw : f k w ≠ 0 := fun h0 => hk (hv k h0)
  set s := -(f k w / (f k).linear v) with hs
  have h1 : ∀ j, f j w = 0 → f j (w + s • v) = 0 := fun j hj => by
    rw [map_add_smul, hj, hv j hj, mul_zero, add_zero]
  have h2 : f k (w + s • v) = 0 := by
    rw [map_add_smul, hs, neg_mul, div_mul_cancel₀ _ hk, add_neg_cancel]
  have h3 : w + s • v ∈ closedFace f τ := by
    rw [mem_closedFace_iff] at hw ⊢
    intro j hj
    have hjw : f j w ≠ 0 := fun h0 => hj (h1 j h0)
    rw [← hw j hjw]
    by_cases hjv : (f j).linear v = 0
    · rw [map_add_smul, hjv, mul_zero, add_zero]
    · have h4 := hmin j (by simpa using hjv)
      have h5 : f j (w + s • v) = f j w * (1 + s / (f j w / (f j).linear v)) := by
        rw [map_add_smul]
        field_simp
      have h6 : |s / (f j w / (f j).linear v)| ≤ 1 := by
        rw [abs_div, hs, abs_neg]
        exact div_le_one_of_le₀ h4 (abs_nonneg _)
      have h7 : 0 < 1 + s / (f j w / (f j).linear v) := by
        refine lt_of_le_of_ne (by linarith [neg_abs_le (s / (f j w / (f j).linear v))]) fun h0 => ?_
        rw [h5, ← h0, mul_zero] at hj
        exact hj rfl
      rw [h5, sign_mul, sign_pos h7, mul_one]
  have h4 : zeroIndices f w ⊂ zeroIndices f (w + s • v) := by
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2
      ⟨k, mem_zeroIndices.2 h2, fun h => hkw (mem_zeroIndices.1 h)⟩
    exact mem_zeroIndices.2 (h1 j (mem_zeroIndices.1 hj))
  exact absurd (hmax _ ⟨_, h3, rfl⟩) (not_le.2 (Finset.card_lt_card h4))

/-! ### Translations -/

/-- The arrangement with the translated hyperplanes `f i + t c i = 0`. -/
private def translate (f : ι → V →ᵃ[K] K) (c : ι → K) (t : K) : ι → V →ᵃ[K] K :=
  fun i => f i + AffineMap.const K V (t * c i)

variable {c : ι → K} {t : K}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem translate_apply (i : ι) (x : V) : translate f c t i x = f i x + t * c i := by
  simp [translate]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem translate_linear (i : ι) : (translate f c t i).linear = (f i).linear := by
  simp [translate]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The dimension of a face is determined by the linear parts of the forms that vanish on it. -/
private theorem faceDim_eq_of_linear {f' : ι → V →ᵃ[K] K} {y : V} (hx : x ∈ faceSpan f σ)
    (hy : y ∈ faceSpan f' ρ) (h : ∀ v, (∀ i, σ i = 0 → (f i).linear v = 0) ↔
      ∀ i, ρ i = 0 → (f' i).linear v = 0) : faceDim f' ρ = faceDim f σ := by
  have h1 : (faceSpan f' ρ).direction = (faceSpan f σ).direction := by
    ext v
    rw [faceSpan, faceSpan, mem_direction_flat hx, mem_direction_flat hy]
    simpa using (h v).symm
  rw [faceDim, faceDim, h1]

section Topology

variable [TopologicalSpace K] [OrderTopology K]

private theorem eventually_sign_add' {a : K} (ha : a ≠ 0) (b : K) :
    ∀ᶠ t in 𝓝[>] (0 : K), SignType.sign (a + t * b) = SignType.sign a := by
  obtain ⟨ε, hε, h⟩ := exists_pos_sign_add ha b
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  exact h t (by rw [abs_of_pos ht.1]; exact ht.2)

/-- **Faces of a cell after a translation**: if the hyperplanes are moved in fixed directions by
sufficiently small amounts, then every face of a cell has a lift of the same dimension among the
faces of the moved cell. -/
private theorem eventually_exists_translate (f : ι → V →ᵃ[K] K) (c : ι → K) (hσ : σ ∈ faces f)
    (hτ : τ ∈ regions f) (h : σ ≤ₛ τ) : ∀ᶠ t in 𝓝[>] (0 : K), ∃ ρ ∈ faces (translate f c t),
      ρ ≤ₛ τ ∧ IsFaceLift f σ ρ ∧ faceDim (translate f c t) ρ = faceDim f σ := by
  classical
  obtain ⟨x, hx⟩ := hσ
  obtain ⟨p, hp0, hp⟩ := hτ
  have hp : ∀ i, SignType.sign (f i p) = τ i := fun i => congrFun hp i
  have hx0 : ∀ i, σ i = 0 ↔ f i x = 0 := fun i => by rw [← hx, signVector_eq_zero_iff]
  -- the forms through `x`, in coordinates that are scaled by `t`
  let a : {i // f i x = 0} → V →ᵃ[K] K := fun i =>
    (f i).linear.toAffineMap + AffineMap.const K V (c i)
  have ha : ∀ i u, a i u = (f i).linear u + c i := fun i u => by simp [a]
  have hal : ∀ i, (a i).linear = (f i).linear := fun i => by simp [a]
  have hne : (closedFace a fun i => τ i).Nonempty := by
    have h1 : ∀ i : {i // f i x = 0}, (f i).linear (p - x) = f i p := fun i => by
      rw [linear_sub, i.2, sub_zero]
    have h2 : ∀ᶠ r in 𝓝[>] (0 : K), ∀ i : {i // f i x = 0},
        SignType.sign (f i p + r * c i) = SignType.sign (f i p) :=
      eventually_all.2 fun i => eventually_sign_add' (hp0 i) (c i)
    obtain ⟨r, h3, hr : 0 < r⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨r⁻¹ • (p - x), mem_closedFace_iff.2 fun i _ => ?_⟩
    have h4 : a i (r⁻¹ • (p - x)) = r⁻¹ * (f i p + r * c i) := by
      rw [ha, map_smul, h1, smul_eq_mul, mul_add, inv_mul_cancel_left₀ hr.ne']
    rw [h4, sign_mul, sign_pos (inv_pos.2 hr), one_mul, h3, hp]
  obtain ⟨w, hw, hw'⟩ := exists_mem_closedFace_forall_linear_eq_zero hne
  rw [mem_closedFace_iff] at hw
  have h1 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ i, f i x ≠ 0 →
      SignType.sign (f i x + t * ((f i).linear w + c i)) = SignType.sign (f i x) :=
    eventually_all.2 fun i => by
      by_cases h0 : f i x = 0
      · exact Eventually.of_forall fun _ h => absurd h0 h
      · exact (eventually_sign_add' h0 _).mono fun _ h _ => h
  filter_upwards [h1, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
  have h2 : ∀ i, translate f c t i (x + t • w) = f i x + t * ((f i).linear w + c i) := fun i => by
    rw [translate_apply, map_add_smul]
    ring
  set ρ := signVector (translate f c t) (x + t • w) with hρ
  have h3 : ∀ i, f i x ≠ 0 → ρ i = σ i := fun i hi => by
    rw [hρ, signVector, h2, h1 i hi, ← hx, signVector]
  have h4 : ∀ i (hi : f i x = 0), ρ i = SignType.sign (a ⟨i, hi⟩ w) := fun i hi => by
    rw [hρ, signVector, h2, hi, zero_add, sign_mul, sign_pos ht, one_mul, ha]
  -- the hyperplanes through the point `x + t • w`
  have h5 : ∀ i, ρ i = 0 → f i x = 0 := fun i h0 => by
    by_contra hi
    rw [h3 i hi, hx0] at h0
    exact hi h0
  have h6 : ∀ v, (∀ i, σ i = 0 → (f i).linear v = 0) ↔ ∀ i, ρ i = 0 → (f i).linear v = 0 :=
    fun v => by
      refine ⟨fun hv i hi => hv i ((hx0 i).2 (h5 i hi)), fun hv i hi => ?_⟩
      have h7 := hw' v (fun k hk => ?_) ⟨i, (hx0 i).1 hi⟩
      · rwa [hal] at h7
      · rw [hal]
        refine hv k ?_
        rw [h4 k k.2, sign_eq_zero_iff]
        exact hk
  refine ⟨ρ, ⟨_, rfl⟩, fun i hi => ?_, ⟨fun i hi => h3 i fun h0 => hi ((hx0 i).2 h0), ?_⟩, ?_⟩
  · by_cases h0 : f i x = 0
    · rw [h4 i h0] at hi ⊢
      exact hw ⟨i, h0⟩ (sign_ne_zero.1 hi)
    · rw [h3 i h0]
      exact h i fun h7 => h0 ((hx0 i).1 h7)
  · ext y
    rw [mem_faceSpan, mem_faceSpan]
    have h8 : ∀ i, f i x = 0 → ((f i).linear (y - x) = 0 ↔ f i y = 0) := fun i hi => by
      rw [linear_sub, hi, sub_zero]
    have h9 := h6 (y - x)
    constructor
    · exact fun hy i hi => (h8 i ((hx0 i).1 hi)).1
        (h9.2 (fun j hj => (h8 j (h5 j hj)).2 (hy j hj)) i hi)
    · exact fun hy i hi => hy i ((hx0 i).2 (h5 i hi))
  · refine faceDim_eq_of_linear (x := x) (y := x + t • w) (mem_faceSpan.2 fun i hi => (hx0 i).1 hi)
      (mem_faceSpan.2 fun i hi => signVector_eq_zero_iff.1 hi) fun v => ?_
    simp only [translate_linear]
    exact h6 v

/-- For generic numbers `c i` and all small `t > 0`, the translated hyperplanes through any point
have linearly independent equations. -/
private theorem exists_generic_translation (f : ι → V →ᵃ[K] K) : ∃ c : ι → K,
    ∀ᶠ t in 𝓝[>] (0 : K), ∀ x, LinearIndepOn K (fun i => (translate f c t i).linear)
      (zeroIndices (translate f c t) x : Set ι) := by
  classical
  have h1 : ∀ D : {D : Finset ι // ¬LinearIndepOn K (fun i => (f i).linear) (D : Set ι)},
      ∃ γ : ι → K, γ ≠ 0 ∧ (∀ i ∉ D.1, γ i = 0) ∧ ∑ i ∈ D.1, γ i • (f i).linear = 0 := by
    rintro ⟨D, hD⟩
    rw [linearIndepOn_finset_iff] at hD
    push Not at hD
    obtain ⟨γ, h2, i, hi, h3⟩ := hD
    refine ⟨fun j => if j ∈ D then γ j else 0, fun h0 => h3 ?_, fun j hj => ite_eq_right hj, ?_⟩
    · have := congrFun h0 i
      rwa [ite_eq_left hi] at this
    · rw [← h2]
      exact Finset.sum_congr rfl fun j hj => congrArg (· • _) (ite_eq_left hj)
  choose γ hγ0 hγ1 hγ2 using h1
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) γ hγ0
  refine ⟨fun i => φ (Pi.single i 1), ?_⟩
  have h2 : ∀ D, φ (γ D) = ∑ i ∈ D.1, γ D i * φ (Pi.single i 1) := fun D => by
    conv_lhs => rw [← Finset.univ_sum_single (γ D)]
    rw [map_sum, ← Finset.sum_subset (Finset.subset_univ D.1) fun i _ hi => by
      rw [hγ1 D i hi, Pi.single_zero, map_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h3 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ D, (∑ i ∈ D.1, γ D i * f i 0) + t * φ (γ D) ≠ 0 :=
    eventually_all.2 fun D => by
      by_cases h0 : (∑ i ∈ D.1, γ D i * f i 0) = 0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [h0, zero_add]
        exact mul_ne_zero ht.ne' (hφ D)
      · filter_upwards [eventually_sign_add' h0 (φ (γ D))] with t ht
        rwa [← sign_ne_zero, ht, sign_ne_zero]
  filter_upwards [h3] with t h3 x
  simp only [translate_linear]
  by_contra hD
  refine h3 ⟨_, hD⟩ ?_
  set D : {D : Finset ι // ¬LinearIndepOn K (fun i => (f i).linear) (D : Set ι)} := ⟨_, hD⟩ with hDd
  have h4 : ∀ i ∈ D.1, f i 0 + (f i).linear x + t * φ (Pi.single i 1) = 0 := fun i hi => by
    have h5 := mem_zeroIndices.1 hi
    have h6 := map_add_smul (f i) 0 x 1
    rw [one_smul, zero_add, one_mul] at h6
    rwa [translate_apply, h6] at h5
  have h5 := LinearMap.congr_fun (hγ2 D) x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h5
  have h6 : ∑ i ∈ D.1, γ D i * (f i 0 + (f i).linear x + t * φ (Pi.single i 1)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h4 i hi, mul_zero]
  have h7 : ∑ i ∈ D.1, γ D i * (f i 0 + (f i).linear x + t * φ (Pi.single i 1)) =
      ∑ i ∈ D.1, γ D i * f i 0 + t * φ (γ D) + ∑ i ∈ D.1, γ D i * (f i).linear x := by
    rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [h6, h5, add_zero, eq_comm] at h7

end Topology

/-! ### The perturbation -/

omit [IsStrictOrderedRing K] in
/-- If the hyperplanes through a face have linearly independent equations, then every lift of the
face has the same signs as the face. -/
private theorem eq_of_isFaceLift [FiniteDimensional K V] (h : IsFaceLift f σ ρ)
    (hx : signVector f x = σ)
    (hi : LinearIndepOn K (fun i => (f i).linear) (zeroIndices f x : Set ι)) : ρ = σ := by
  classical
  have hx0 : ∀ i, σ i = 0 ↔ f i x = 0 := fun i => by rw [← hx, signVector_eq_zero_iff]
  funext i
  by_cases hσ : σ i = 0
  swap
  · exact h.eq_of_ne_zero i hσ
  rw [hσ]
  by_contra hρ
  obtain ⟨v, hv⟩ := exists_forall_linear_eq hi (Pi.single i 1)
  have h1 : x + (1 : K) • v ∈ faceSpan f ρ := mem_faceSpan.2 fun j hj => by
    have h2 : σ j = 0 := by
      by_contra h3
      exact h3 ((h.eq_of_ne_zero j h3).symm.trans hj)
    have h3 : j ≠ i := fun h4 => hρ (h4 ▸ hj)
    rw [map_add_smul, (hx0 j).1 h2, hv j (mem_zeroIndices.2 ((hx0 j).1 h2)),
      Pi.single_eq_of_ne h3, mul_zero, add_zero]
  rw [h.faceSpan_eq, mem_faceSpan] at h1
  have h2 := h1 i hσ
  rw [map_add_smul, (hx0 i).1 hσ, hv i (mem_zeroIndices.2 ((hx0 i).1 hσ)), Pi.single_eq_same,
    mul_one, zero_add] at h2
  exact one_ne_zero h2

/-- **Perturbation of an arrangement together with a hyperplane.** For every arrangement `f` and
every hyperplane `g = 0` there is a family `F` in general position with the following properties,
where `F none` corresponds to `g`. Every cell of `f` that meets the hyperplane `g = 0` is, with the
same signs, a cell of the arrangement `F (some i)` that meets the hyperplane `F none = 0`. Every
face of a cell of `f` has a lift, of the same dimension, among the faces of the cell of
`F (some i)` with the same signs. -/
theorem exists_simple_perturbation_cells [FiniteDimensional K V] (f : ι → V →ᵃ[K] K)
    (hg : g.linear ≠ 0) : ∃ F : Option ι → V →ᵃ[K] K, IsGeneralPosition F ∧
      cellsMeeting f (hyperplane g) ⊆
        cellsMeeting (fun i => F (some i)) (hyperplane (F none)) ∧
      ∀ τ ∈ regions f, ∀ σ ∈ faces f, σ ≤ₛ τ → ∃ ρ ∈ faces (fun i => F (some i)), ρ ≤ₛ τ ∧
        IsFaceLift f σ ρ ∧ faceDim (fun i => F (some i)) ρ = faceDim f σ := by
  classical
  let _ : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  obtain ⟨c, hc⟩ := exists_generic_translation f
  have h1 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ p ∈ {p : (ι → SignType) × (ι → SignType) |
      p.1 ∈ faces f ∧ p.2 ∈ regions f ∧ p.1 ≤ₛ p.2}, ∃ ρ ∈ faces (translate f c t),
        ρ ≤ₛ p.2 ∧ IsFaceLift f p.1 ρ ∧ faceDim (translate f c t) ρ = faceDim f p.1 :=
    (Set.toFinite _).eventually_all.2 fun p hp =>
      eventually_exists_translate f c hp.1 hp.2.1 hp.2.2
  have h2 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ τ ∈ cellsMeeting f (hyperplane g),
      ∃ y, g y = 0 ∧ signVector (translate f c t) y = τ := by
    refine (Set.toFinite _).eventually_all.2 fun τ hτ => ?_
    obtain ⟨h0, y, hy, rfl⟩ := mem_cellsMeeting_iff.1 hτ
    have h3 : ∀ᶠ t in 𝓝[>] (0 : K), ∀ i, SignType.sign (f i y + t * c i) = SignType.sign (f i y) :=
      eventually_all.2 fun i =>
        eventually_sign_add' (fun h4 => h0 i (signVector_eq_zero_iff.2 h4)) (c i)
    filter_upwards [h3] with t h3
    exact ⟨y, mem_hyperplane.1 hy, funext fun i => by rw [signVector, translate_apply, h3 i]; rfl⟩
  obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and hc)).exists
  set f' := translate f c t
  -- the family `f'` together with `g`
  let F₀ : Option ι → V →ᵃ[K] K := fun o => o.elim g f'
  obtain ⟨h, hh⟩ := exists_isGeneralPosition (Option ι) K V
  obtain ⟨δ₁, hδ₁, h4⟩ := exists_simple_perturbation hh F₀
  obtain ⟨δ₂, hδ₂, h5⟩ := exists_simple_perturbation hh.comp_some f'
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨h6, h7⟩ := h4 (min δ₁ δ₂ / 2) (half_pos hδ)
    ((half_lt_self hδ).trans_le (min_le_left _ _))
  obtain ⟨-, h8⟩ := h5 (min δ₁ δ₂ / 2) (half_pos hδ)
    ((half_lt_self hδ).trans_le (min_le_right _ _))
  refine ⟨_, h6, fun τ hτ => ?_, fun τ hτ σ hσ hστ => ?_⟩
  · -- the point of the cell on the hyperplane lies on no other hyperplane
    have hτ0 := (mem_cellsMeeting_iff.1 hτ).1
    obtain ⟨y, hy, hyτ⟩ := h2 τ hτ
    obtain ⟨ρ, hρ, h9, -⟩ := h7 (signVector F₀ y) ⟨y, rfl⟩
    have h10 : zeroIndices F₀ y = {none} := by
      ext o
      rw [mem_zeroIndices, Finset.mem_singleton]
      cases o with
      | none => exact iff_of_true hy rfl
      | some i =>
        refine iff_of_false (fun h => hτ0 i ?_) (by simp)
        rw [← hyτ]
        exact signVector_eq_zero_iff.2 h
    rw [eq_of_isFaceLift h9 rfl (by
      rw [h10, Finset.coe_singleton]
      exact LinearIndepOn.singleton hg)] at hρ
    obtain ⟨z, hz⟩ := hρ
    refine mem_cellsMeeting_iff.2 ⟨hτ0, z, mem_hyperplane.2 (signVector_eq_zero_iff.1
      ((congrFun hz none).trans (signVector_eq_zero_iff.2 hy))), ?_⟩
    rw [← hyτ]
    exact funext fun i => congrFun hz (some i)
  · obtain ⟨ρ, ⟨y, hy⟩, h9, h10, h11⟩ := h1 (σ, τ) ⟨hσ, hτ, hστ⟩
    obtain ⟨ρ', hρ', h12, h13⟩ := h8 ρ ⟨y, hy⟩
    rw [eq_of_isFaceLift h12 hy (h3 y)] at hρ' h13
    exact ⟨ρ, hρ', h9, h10, h13.trans h11⟩

/-- **Simple arrangements have the largest zones.** For every arrangement `f` and every hyperplane
`g = 0` there are a simple arrangement `F (some i)` of the same number of hyperplanes and a
hyperplane `F none = 0` in general position with it, such that for every property `p` of the
dimension the following numbers are at least as large for `F` as for `f`: the number of the faces of
the cells that meet the hyperplane, and the number of the pairs of such a cell and one of its
faces. -/
theorem exists_simple_forall_ncard_facesOfCellsMeeting_le [FiniteDimensional K V]
    (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) : ∃ F : Option ι → V →ᵃ[K] K, IsGeneralPosition F ∧
      ∀ p : ℕ → Prop,
        {σ ∈ facesOfCellsMeeting f (hyperplane g) | p (faceDim f σ)}.ncard ≤
          {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
            p (faceDim (fun i => F (some i)) σ)}.ncard ∧
        {q : (ι → SignType) × (ι → SignType) | q.1 ∈ cellsMeeting f (hyperplane g) ∧
          q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧ p (faceDim f q.2)}.ncard ≤
          {q : (ι → SignType) × (ι → SignType) |
            q.1 ∈ cellsMeeting (fun i => F (some i)) (hyperplane (F none)) ∧
              q.2 ∈ faces (fun i => F (some i)) ∧ q.2 ≤ₛ q.1 ∧
                p (faceDim (fun i => F (some i)) q.2)}.ncard := by
  classical
  obtain ⟨F, hF, h1, h2⟩ := exists_simple_perturbation_cells f hg
  refine ⟨F, hF, fun p => ?_⟩
  choose! Φ h3 h4 h5 h6 using h2
  constructor
  · have h7 : ∀ σ ∈ facesOfCellsMeeting f (hyperplane g), ∃ τ ∈ cellsMeeting f (hyperplane g),
        σ ≤ₛ τ := fun σ hσ => hσ.2
    choose! T h8 h9 using h7
    have h10 : ∀ σ ∈ facesOfCellsMeeting f (hyperplane g), T σ ∈ regions f := fun σ hσ =>
      (h8 σ hσ).1
    refine Set.ncard_le_ncard_of_injOn (fun σ => Φ (T σ) σ) (fun σ hσ => ?_)
      (fun σ hσ σ' hσ' h => ?_) (Set.toFinite _)
    · obtain ⟨hσ, hp⟩ := hσ
      refine ⟨⟨h3 _ (h10 σ hσ) σ hσ.1 (h9 σ hσ), T σ, h1 (h8 σ hσ),
        h4 _ (h10 σ hσ) σ hσ.1 (h9 σ hσ)⟩, ?_⟩
      rwa [h6 _ (h10 σ hσ) σ hσ.1 (h9 σ hσ)]
    · have h11 := h5 _ (h10 σ hσ.1) σ hσ.1.1 (h9 σ hσ.1)
      have h12 := h5 _ (h10 σ' hσ'.1) σ' hσ'.1.1 (h9 σ' hσ'.1)
      change Φ (T σ) σ = Φ (T σ') σ' at h
      rw [h] at h11
      exact h11.eq h12 hσ.1.1 hσ'.1.1
  · refine Set.ncard_le_ncard_of_injOn (fun q => (q.1, Φ q.1 q.2)) (fun q hq => ?_)
      (fun q hq q' hq' h => ?_) (Set.toFinite _)
    · obtain ⟨h7, h8, h9, hp⟩ := hq
      refine ⟨h1 h7, h3 _ h7.1 _ h8 h9, h4 _ h7.1 _ h8 h9, ?_⟩
      rwa [h6 _ h7.1 _ h8 h9]
    · obtain ⟨h7, h8, h9, -⟩ := hq
      obtain ⟨h7', h8', h9', -⟩ := hq'
      obtain ⟨h10, h11⟩ := Prod.mk.inj h
      have h12 := h5 _ h7.1 _ h8 h9
      have h13 := h5 _ h7'.1 _ h8' h9'
      rw [h11] at h12
      exact Prod.ext h10 (h12.eq h13 h8 h8')

end TopComb.AffineArrangement
