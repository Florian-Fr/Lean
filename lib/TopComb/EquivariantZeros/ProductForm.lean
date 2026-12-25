module

public import TopComb.Index.OrbitDegree.TubeExtension

/-!
# Zeros of equivariant homotopies with a product form

A finite group `G` acts on `M` and by linear isometries on `V`, and `F : M × [0, 1] → V` is
equivariant. Let `a` be a point of `M` with isotropy group `K`, with a linear tube `e : T → M` and a
normal model, that is, with a `K`-equivariant map `c` from the normal directions of `T^K` to the
orthogonal complement of `V^K` which vanishes only at `0`. The map `F` has *product form* at
`(a, s₀)` if `F (e (u + v), s) = F (e u, s) + c v` for `u ∈ T^K`, `v` orthogonal to `T^K`, and
`(u + v, s)` near `(0, s₀)`.

An equivariant map can be changed near the orbit of an isolated zero of the restriction to the fixed
set of `K` so that it has product form at this zero. This is used for the condition (iii) of
Lemma 3.8 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 63).

* `TopComb.EquivariantZeros.NormalDatum`: a linear tube with a normal model;
* `TopComb.EquivariantZeros.NormalDatum.ProductForm`: the product form;
* `TopComb.EquivariantZeros.Settled`: a point is not a zero, or it is an isolated zero with product
  form;
* `TopComb.EquivariantZeros.exists_productForm`: the change near one orbit.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module Filter MulAction TopComb.OrbitDegree
open scoped unitInterval

namespace TopComb.EquivariantZeros

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

variable (ρ) in
/-- **A linear tube with a normal model** at a point `a`, for the isotropy group `K` of `a`: an open
embedding of an orthogonal representation `T` of `K` onto a neighbourhood of `a`, and a
`K`-equivariant map from the normal directions of `T^K` to the orthogonal complement of `V^K`
without zeros outside `0`. The dimension of `V^K` is `dim T^K + 1`. -/
structure NormalDatum (a : M) where
  /-- The representation of the isotropy group near the point. -/
  T : Type
  [normedAddCommGroup : NormedAddCommGroup T]
  [innerProductSpace : InnerProductSpace ℝ T]
  [finiteDimensional : FiniteDimensional ℝ T]
  /-- The tube. -/
  tube : LinearTube M T (stabilizer G a) a
  isTube : tube.IsTube
  /-- The isomorphism along the fixed set and the map of the normal directions. -/
  model : NormalModel tube ρ

attribute [instance] NormalDatum.normedAddCommGroup NormalDatum.innerProductSpace
  NormalDatum.finiteDimensional

/-- **Product form on a set.** The map `F` is, near `(a, s₀)` and over the points of the set `S`,
the sum of its restriction to the fixed directions and of the map of the normal directions. -/
def NormalDatum.ProductFormOn {a : M} (N : NormalDatum ρ a) (S : Set M) (F : C(M × I, V)) (s₀ : I) :
    Prop :=
  ∀ᶠ p : N.T × I in 𝓝 (0, s₀), N.tube.e p.1 ∈ S →
    F (N.tube.e p.1, p.2) = F (N.tube.e (N.tube.proj p.1), p.2) + N.model.c p.1

/-- **Product form.** The map `F` is near `(a, s₀)` the sum of its restriction to the fixed
directions and of the map of the normal directions. -/
def NormalDatum.ProductForm {a : M} (N : NormalDatum ρ a) (F : C(M × I, V)) (s₀ : I) : Prop :=
  ∀ᶠ p : N.T × I in 𝓝 (0, s₀),
    F (N.tube.e p.1, p.2) = F (N.tube.e (N.tube.proj p.1), p.2) + N.model.c p.1

theorem NormalDatum.ProductForm.on {a : M} {N : NormalDatum ρ a} {F : C(M × I, V)} {s₀ : I}
    (h : N.ProductForm F s₀) (S : Set M) : N.ProductFormOn S F s₀ :=
  h.mono fun _ hp _ => hp

/-- The sum of a vector fixed by `K` and of a value of the map of the normal directions vanishes
only if both do. -/
theorem NormalDatum.eq_zero_of_add {a : M} (N : NormalDatum ρ a) {v : V} {t : N.T}
    (hv : v ∈ fixedVec ρ (stabilizer G a)) (h : v + N.model.c t = 0) : v = 0 ∧ t ∈ N.tube.fix := by
  have h1 : v = 0 := by
    refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint
      (fixedVec ρ (stabilizer G a))) _ hv ?_
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (N.model.c_mem t)
  exact ⟨h1, N.model.mem_of_c_eq_zero t (by rwa [h1, zero_add] at h)⟩

/-- **Settled points.** Let `P` be a condition on tubes with normal models. A point `p = (x, s)` of
the cylinder is settled for `F` if it is not a zero of `F`, or if it is an isolated zero and `F` has
product form at a point of its orbit for a normal model with the condition `P`. -/
def Settled (P : ∀ a : M, NormalDatum ρ a → Prop) (F : C(M × I, V)) (p : M × I) : Prop :=
  F p = 0 → (∀ᶠ q in 𝓝 p, F q = 0 → q = p) ∧
    ∃ (y : M) (N : NormalDatum ρ y), y ∈ orbit G p.1 ∧ P y N ∧ N.ProductForm F p.2

variable {P : ∀ a : M, NormalDatum ρ a → Prop} {F F' : C(M × I, V)} {p : M × I}

theorem settled_of_ne_zero (h : F p ≠ 0) : Settled P F p := fun h' => (h h').elim

/-- The settled points form a neighbourhood of each settled point. -/
theorem Settled.eventually (h : Settled P F p) : ∀ᶠ q in 𝓝 p, Settled P F q := by
  by_cases h0 : F p = 0
  · filter_upwards [(h h0).1] with q hq hq0
    exact hq hq0 ▸ h h0
  · filter_upwards [F.continuous.continuousAt.eventually_ne h0] with q hq
    exact settled_of_ne_zero hq

/-- Two equivariant maps which agree near a point agree near all points of its orbit. -/
theorem eventuallyEq_smul [ContinuousConstSMul G M]
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s)))
    (hF' : ∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) (h : F' =ᶠ[𝓝 p] F) (g : G) :
    F' =ᶠ[𝓝 (g • p.1, p.2)] F := by
  have hc : Continuous fun q : M × I => (g⁻¹ • q.1, q.2) := by fun_prop
  have h1 : Tendsto (fun q : M × I => (g⁻¹ • q.1, q.2)) (𝓝 (g • p.1, p.2)) (𝓝 p) := by
    have := hc.tendsto (g • p.1, p.2)
    rwa [inv_smul_smul] at this
  filter_upwards [h1.eventually h] with q hq
  have h2 (y : M) : g • g⁻¹ • y = y := smul_inv_smul g y
  rw [← Prod.mk.eta (p := q), ← h2 q.1, hF, hF', hq]

theorem NormalDatum.tendsto_e {a : M} (N : NormalDatum ρ a) (s₀ : I) :
    Tendsto (fun p : N.T × I => (N.tube.e p.1, p.2)) (𝓝 (0, s₀)) (𝓝 (a, s₀)) := by
  have hc : Continuous fun p : N.T × I => (N.tube.e p.1, p.2) := by fun_prop
  have := hc.tendsto (0, s₀)
  rwa [N.tube.apply_zero] at this

theorem NormalDatum.tendsto_e_proj {a : M} (N : NormalDatum ρ a) (s₀ : I) :
    Tendsto (fun p : N.T × I => (N.tube.e (N.tube.proj p.1), p.2)) (𝓝 (0, s₀)) (𝓝 (a, s₀)) := by
  have hc : Continuous fun p : N.T × I => (N.tube.e (N.tube.proj p.1), p.2) := by fun_prop
  have := hc.tendsto (0, s₀)
  rwa [map_zero, ZeroMemClass.coe_zero, N.tube.apply_zero] at this

/-- Settled points remain settled if the map is not changed near them. -/
theorem Settled.congr [ContinuousConstSMul G M]
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s)))
    (hF' : ∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) (h : Settled P F p)
    (he : F' =ᶠ[𝓝 p] F) : Settled P F' p := by
  intro h0
  obtain ⟨h1, y, N, ⟨g, rfl⟩, hPN, hN⟩ := h (he.eq_of_nhds ▸ h0)
  have h2 := eventuallyEq_smul hF hF' he g
  refine ⟨?_, _, N, ⟨g, rfl⟩, hPN, ?_⟩
  · filter_upwards [h1, he] with q hq hq'
    rwa [hq']
  · filter_upwards [hN, (N.tendsto_e p.2).eventually h2, (N.tendsto_e_proj p.2).eventually h2]
      with q h3 h4 h5
    rw [h4, h5, h3]

/-- The set of the settled points is invariant. -/
theorem Settled.smul [ContinuousConstSMul G M]
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) (h : Settled P F p) (g : G) :
    Settled P F (g • p.1, p.2) := by
  intro h0
  rw [hF, map_eq_zero_iff _ (ρ g).injective] at h0
  obtain ⟨h1, y, N, hy, hPN, hN⟩ := h h0
  refine ⟨?_, y, N, ?_, hPN, hN⟩
  · have hc : Continuous fun q : M × I => (g⁻¹ • q.1, q.2) := by fun_prop
    have h2 : Tendsto (fun q : M × I => (g⁻¹ • q.1, q.2)) (𝓝 (g • p.1, p.2)) (𝓝 p) := by
      have := hc.tendsto (g • p.1, p.2)
      rwa [inv_smul_smul] at this
    filter_upwards [h2.eventually h1] with q hq hq0
    have h3 := hq (by rw [hF]; exact (map_eq_zero_iff _ (ρ g⁻¹).injective).2 hq0)
    refine Prod.ext ?_ (congrArg (fun z => z.2) h3)
    change q.1 = g • p.1
    rw [← congrArg Prod.fst h3, smul_inv_smul]
  · rwa [show orbit G (g • p.1) = orbit G p.1 from orbit_eq_iff.2 ⟨g, rfl⟩]

variable [Finite G] [T2Space M] [ContinuousConstSMul G M]

/-- **Product form near one orbit.** Let `F` be equivariant, let `Q` be a closed invariant set, and
let `(a, s₀)` be a zero of `F` outside `Q` which is isolated among the zeros over the fixed
directions of the tube. There is an equivariant map which agrees with `F` near `Q`, for which
`(a, s₀)` is an isolated zero with the product form given by the normal model at `a`. It differs
from `F` only in the translates of a prescribed neighbourhood of `(a, s₀)`, and only where `F` does
not have the product form. -/
theorem exists_productForm (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) {Q : Set (M × I)}
    (hQ : IsClosed Q) (hQi : ∀ (g : G) x s, (x, s) ∈ Q → (g • x, s) ∈ Q) {a : M}
    (N : NormalDatum ρ a) (hPN : P a N) {s₀ : I} (hpQ : (a, s₀) ∉ Q)
    (hiso : ∀ᶠ p : N.tube.fix × I in 𝓝 (0, s₀), F (N.tube.e p.1, p.2) = 0 → p = (0, s₀))
    {O : Set (N.T × I)} (hO : O ∈ 𝓝 (0, s₀)) :
    ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
      (∀ p ∈ Q, F' =ᶠ[𝓝 p] F) ∧
      (∀ x s, F' (x, s) ≠ F (x, s) → ∃ (g : G) (t : N.T), (t, s) ∈ O ∧ x = g • N.tube.e t ∧
        F (N.tube.e t, s) ≠ F (N.tube.e (N.tube.proj t), s) + N.model.c t) ∧
      Settled P F' (a, s₀) := by
  -- the size of the change
  obtain ⟨r, hr, hrO, hrQ, hriso⟩ : ∃ r : ℝ, 0 < r ∧
      (∀ t s, ‖t‖ ≤ 2 * r → dist s s₀ ≤ 2 * r → (t, s) ∈ O) ∧
      (∀ t s, ‖t‖ ≤ 2 * r → dist s s₀ ≤ 2 * r → (N.tube.e t, s) ∉ Q) ∧
      ∀ (u : N.tube.fix) s, ‖u‖ < r → dist s s₀ < r → F (N.tube.e u, s) = 0 →
        (u, s) = (0, s₀) := by
    have h1 : ∀ᶠ p : N.T × I in 𝓝 (0, s₀), (N.tube.e p.1, p.2) ∉ Q :=
      (N.tendsto_e s₀).eventually (hQ.isOpen_compl.eventually_mem hpQ)
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 (inter_mem hO h1)
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1 hiso
    have hr : 0 < min (r₁ / 3) r₂ := lt_min (by positivity) hr₂
    have h3 (t : N.T) (s : I) (ht : ‖t‖ ≤ 2 * min (r₁ / 3) r₂)
        (hs : dist s s₀ ≤ 2 * min (r₁ / 3) r₂) : (t, s) ∈ ball ((0 : N.T), s₀) r₁ := by
      have := min_le_left (r₁ / 3) r₂
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      exact ⟨by linarith, by linarith⟩
    refine ⟨_, hr, fun t s ht hs => (h₁ (h3 t s ht hs)).1, fun t s ht hs => (h₁ (h3 t s ht hs)).2,
      fun u s hu hs h => h₂ ?_ h⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hu.trans_le (min_le_right _ _), hs.trans_le (min_le_right _ _)⟩
  let χ (p : N.T × I) : ℝ := max 0 (min 1 (2 - max ‖p.1‖ (dist p.2 s₀) / r))
  have hχ0 (p : N.T × I) (hp : 2 * r ≤ max ‖p.1‖ (dist p.2 s₀)) : χ p = 0 := by
    have : 2 ≤ max ‖p.1‖ (dist p.2 s₀) / r := (le_div_iff₀ hr).2 hp
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ1 (p : N.T × I) (h1 : ‖p.1‖ < r) (h2 : dist p.2 s₀ < r) : χ p = 1 := by
    have : max ‖p.1‖ (dist p.2 s₀) / r ≤ 1 := (div_le_one hr).2 (max_lt h1 h2).le
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let δ : C(N.T × I, V) := ⟨fun p => χ p • (F (N.tube.e (N.tube.proj p.1), p.2) + N.model.c p.1 -
    F (N.tube.e p.1, p.2)), by fun_prop⟩
  have hδ (t : N.T) (s : I) : δ (t, s) = χ (t, s) •
    (F (N.tube.e (N.tube.proj t), s) + N.model.c t - F (N.tube.e t, s)) := rfl
  obtain ⟨Δ, hΔ, hΔe, hΔ0⟩ := N.isTube.exists_extension (ρ := ρ) δ (fun k t s => by
      change χ _ • (F (N.tube.e (N.tube.proj _), s) + N.model.c _ - F (N.tube.e _, s)) =
        ρ k (χ (t, s) • (F (N.tube.e (N.tube.proj t), s) + N.model.c t - F (N.tube.e t, s)))
      rw [N.tube.proj_rep, N.model.c_smul, N.tube.apply_smul, hF, map_smul, map_sub, map_add,
        (N.tube.apply_e_mem hF (N.tube.proj t) s) k k.2]
      simp only [χ, LinearIsometryEquiv.norm_map])
    (isCompact_closedBall (0 : N.T) (2 * r)) fun t ht s => by
      rw [mem_closedBall_zero_iff, not_le] at ht
      rw [hδ, hχ0 _ (ht.le.trans (le_max_left _ _)), zero_smul]
  have hsupp (x : M) (s : I) (h : Δ (x, s) ≠ 0) : ∃ (g : G) (t : N.T), ‖t‖ ≤ 2 * r ∧
      dist s s₀ ≤ 2 * r ∧ x = g • N.tube.e t ∧ δ (t, s) ≠ 0 := by
    have h1 : ¬ ∀ g : G, ∀ t ∈ closedBall (0 : N.T) (2 * r), x ≠ g • N.tube.e t :=
      fun h' => h (hΔ0 x s h')
    push Not at h1
    obtain ⟨g, t, ht, rfl⟩ := h1
    rw [hΔ, hΔe, ne_eq, map_eq_zero_iff _ (ρ g).injective] at h
    refine ⟨g, t, mem_closedBall_zero_iff.1 ht, le_of_not_ge fun h' => h ?_, rfl, h⟩
    rw [hδ, hχ0 _ (h'.trans (le_max_right _ _)), zero_smul]
  have hnear (t : N.T) (s : I) (ht : ‖t‖ < r) (hs : dist s s₀ < r) :
      (F + Δ) (N.tube.e t, s) = F (N.tube.e (N.tube.proj t), s) + N.model.c t := by
    rw [ContinuousMap.add_apply, hΔe, hδ, hχ1 _ ht hs, one_smul, add_sub_cancel]
  have hmem : ∀ᶠ p : N.T × I in 𝓝 (0, s₀), ‖p.1‖ < r ∧ dist p.2 s₀ < r := by
    filter_upwards [ball_mem_nhds ((0 : N.T), s₀) hr] with p hp
    rwa [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hp
  refine ⟨F + Δ, fun g x s => ?_, fun p hp => ?_, fun x s h => ?_, fun _ => ⟨?_, a, N,
    mem_orbit_self a, hPN, ?_⟩⟩
  · rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hF, hΔ, map_add]
  · -- the support is closed and misses `Q`
    let B : Set (M × I) := ⋃ g : G, (fun q : N.T × I => (g • N.tube.e q.1, q.2)) ''
      (closedBall 0 (2 * r) ×ˢ closedBall s₀ (2 * r))
    have hB : IsClosed B := isClosed_iUnion_of_finite fun g =>
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image (by fun_prop)).isClosed
    have hpB : p ∉ B := by
      intro h
      obtain ⟨g, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 h
      refine hrQ t s (mem_closedBall_zero_iff.1 ht) hs ?_
      simpa using hQi g⁻¹ _ _ hp
    filter_upwards [hB.isOpen_compl.mem_nhds hpB] with q hq
    rw [ContinuousMap.add_apply, add_eq_left]
    by_contra h
    obtain ⟨g, t, ht, hs, hx, -⟩ := hsupp q.1 q.2 h
    exact hq (mem_iUnion.2 ⟨g, (t, q.2), ⟨mem_closedBall_zero_iff.2 ht, hs⟩, Prod.ext hx.symm rfl⟩)
  · rw [ContinuousMap.add_apply, ne_eq, add_eq_left] at h
    obtain ⟨g, t, ht, hs, hx, hd⟩ := hsupp x s h
    refine ⟨g, t, hrO t s ht hs, hx, fun h' => hd ?_⟩
    rw [hδ, ← h', sub_self, smul_zero]
  · have ho : IsOpenEmbedding fun p : N.T × I => (N.tube.e p.1, p.2) :=
      N.tube.isOpenEmbedding.prodMap .id
    have h1 := ho.map_nhds_eq (0, s₀)
    rw [N.tube.apply_zero] at h1
    change ∀ᶠ q in 𝓝 (a, s₀), _
    rw [← h1, eventually_map]
    filter_upwards [hmem] with q hq hq0
    rw [hnear _ _ hq.1 hq.2] at hq0
    obtain ⟨h2, h3⟩ := N.eq_zero_of_add (N.tube.apply_e_mem hF _ _) hq0
    have h4 : N.tube.proj q.1 = ⟨q.1, h3⟩ := N.tube.proj_coe ⟨q.1, h3⟩
    rw [h4] at h2
    have h5 := hriso ⟨q.1, h3⟩ q.2 hq.1 hq.2 h2
    refine Prod.ext ?_ (congrArg (fun z => z.2) h5)
    change N.tube.e q.1 = a
    rw [show q.1 = 0 from congrArg (fun z => (z.1 : N.T)) h5, N.tube.apply_zero]
  · filter_upwards [hmem] with q hq
    have h1 : ‖(N.tube.proj q.1 : N.T)‖ < r := (N.tube.norm_proj_le q.1).trans_lt hq.1
    rw [hnear _ _ hq.1 hq.2, hnear _ _ h1 hq.2, N.tube.proj_coe,
      N.model.c_eq_zero_iff.2 (N.tube.proj q.1).2, add_zero]

end TopComb.EquivariantZeros
