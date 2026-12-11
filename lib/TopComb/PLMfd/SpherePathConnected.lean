module

public import TopComb.PLMfd.PLEquiv
public import TopComb.PLMfd.Sphere
public import TopComb.PLTop.Codim
public import TauCeti.Topology.PL.Compact

@[expose] public section

/-!
# A PL sphere minus a set of codimension two is PL path-connected (lemma (C))

**Main result** (`TopComb.IsPLSphere.joinedPL_diff`). Let `S` be a PL `n`-sphere, `n ≥ 1`, in a
finite-dimensional real normed space. Let `B` be covered by finitely many affine subspaces of
dimension `≤ n - 2` (`DimLE B (n - 2)`). Then any two points of `S ∖ B` are joined by a PL path
`γ : [0,1] → S ∖ B` (`TopComb.SpherePath.JoinedPL`).

This is lemma (C), the connectivity input for the vertex sectors of `PushOffStmt 1`.

**Proof.**
1. Transport by the PL homeomorphism `S ≅ ∂[0,1]^{n+1}`. Its inverse is piecewise affine on the
   compact `S`, so the bad set stays `DimLE (n - 2)`.
2. Walk on the cube boundary (`TopComb.SpherePath.joinedPL_frontier`):
   * inside a facet, two points are joined through a generic third point `a`. If
     `x + t (a - x) ∈ Q` with `t > 0`, then `a ∈ Q ⊔ {x}`, which has dimension `≤ n - 1`, less
     than the dimension `n` of the facet;
   * two adjacent facets are crossed at a generic point of their common ridge (dimension
     `n - 1 > n - 2`);
   * opposite facets are joined through a third facet.
3. Pull the path back. It stays PL by composition and compactness.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb

namespace SpherePath

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `a` and `b` are joined by a path `[0,1] → T` that is piecewise affine. -/
def JoinedPL (T : Set V) (a b : V) : Prop :=
  ∃ γ : ℝ → V, TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
    MapsTo γ (Icc 0 1) T

/-- The affine map `t ↦ a + t • (b - a)` from `ℝ`. -/
def lineCAM (a b : V) : ℝ →ᴬ[ℝ] V where
  toAffineMap := AffineMap.lineMap a b
  cont := AffineMap.lineMap_continuous

theorem lineCAM_apply (a b : V) (t : ℝ) : lineCAM a b t = AffineMap.lineMap a b t := rfl

theorem JoinedPL.of_segment {T : Set V} {a b : V} (h : segment ℝ a b ⊆ T) : JoinedPL T a b := by
  refine ⟨lineCAM a b, TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _, by simp [lineCAM_apply],
    by simp [lineCAM_apply], fun t ht => h ?_⟩
  rw [segment_eq_image_lineMap]
  exact ⟨t, ht, rfl⟩

theorem JoinedPL.mono {T T' : Set V} {a b : V} (h : JoinedPL T a b) (hT : T ⊆ T') :
    JoinedPL T' a b := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  exact ⟨γ, h1, h2, h3, h4.mono_right hT⟩

theorem JoinedPL.symm {T : Set V} {a b : V} (h : JoinedPL T a b) : JoinedPL T b a := by
  obtain ⟨γ, hpl, h0, h1, hT⟩ := h
  have hφ : MapsTo (lineCAM (1 : ℝ) 0) (Icc 0 1) (Icc 0 1) := fun t ht => by
    rw [lineCAM_apply, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, mem_Icc]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨γ ∘ lineCAM (1 : ℝ) 0, hpl.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _) hφ,
    ?_, ?_, hT.comp hφ⟩
  · simp [lineCAM_apply, h1]
  · simp [lineCAM_apply, h0]

/-- **Concatenation.** -/
theorem JoinedPL.trans {T : Set V} {a b c : V} (h : JoinedPL T a b) (h' : JoinedPL T b c) :
    JoinedPL T a c := by
  obtain ⟨γ, hpl, h0, h1, hT⟩ := h
  obtain ⟨γ', hpl', h0', h1', hT'⟩ := h'
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hpl
  obtain ⟨n', C', A', hC', hcov', heq'⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hpl'
  -- `t ↦ 2t` and `t ↦ 2t - 1`
  let φ₁ : ℝ →ᴬ[ℝ] ℝ := lineCAM 0 2
  let φ₂ : ℝ →ᴬ[ℝ] ℝ := lineCAM (-1) 1
  have hφ₁ : ∀ t, φ₁ t = 2 * t := fun t => by
    simp only [φ₁, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  have hφ₂ : ∀ t, φ₂ t = 2 * t - 1 := fun t => by
    simp only [φ₂, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  -- `t ≤ 1/2` and `t ≥ 1/2`
  let g : ℝ →ᴬ[ℝ] ℝ := lineCAM (-(1 / 2)) (1 / 2)
  have hg : ∀ t, g t = t - 1 / 2 := fun t => by
    simp only [g, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  let L : Set ℝ := {t | g t ≤ 0}
  let R : Set ℝ := {t | (-g) t ≤ 0}
  have hL : TauCeti.IsConvexPolyhedron L := TauCeti.isConvexPolyhedron_setOf_le g
  have hR : TauCeti.IsConvexPolyhedron R := TauCeti.isConvexPolyhedron_setOf_le (-g)
  have hmemL : ∀ t, t ∈ L ↔ t ≤ 1 / 2 := fun t => by
    simp only [L, mem_ofPred_eq, hg]; constructor <;> intro h <;> linarith
  have hmemR : ∀ t, t ∈ R ↔ 1 / 2 ≤ t := fun t => by
    simp only [R, mem_ofPred_eq, ContinuousAffineMap.neg_apply, hg]
    constructor <;> intro h <;> linarith
  set δ : ℝ → V := fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)
  refine ⟨δ, TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n ⊕ Fin n')
    (C := Sum.elim (fun k => L ∩ φ₁ ⁻¹' C k) (fun k => R ∩ φ₂ ⁻¹' C' k))
    (A := Sum.elim (fun k => (A k).comp φ₁) (fun k => (A' k).comp φ₂))
    (fun k => ?_) (fun t ht => ?_) (fun k t ht => ?_), ?_, ?_, fun t ht => ?_⟩
  · rcases k with k | k
    exacts [hL.inter ((hC k).preimage φ₁), hR.inter ((hC' k).preimage φ₂)]
  · by_cases h2 : t ≤ 1 / 2
    · have hmem : φ₁ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₁]; exact ⟨by linarith [ht.1], by linarith⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hmem)
      exact mem_iUnion.2 ⟨.inl k, (hmemL t).2 h2, hk⟩
    · have hmem : φ₂ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₂]; exact ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hmem)
      exact mem_iUnion.2 ⟨.inr k, (hmemR t).2 (by linarith), hk⟩
  · obtain ⟨ht, hk⟩ := ht
    rcases k with k | k
    · obtain ⟨htL, htC⟩ := hk
      have h2 := (hmemL t).1 htL
      have hmem : φ₁ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₁]; exact ⟨by linarith [ht.1], by linarith⟩
      simp only [δ, h2, ↓reduceIte, Sum.elim_inl, ContinuousAffineMap.comp_apply]
      rw [← heq k ⟨hmem, htC⟩, hφ₁]
    · obtain ⟨htR, htC⟩ := hk
      have h2 := (hmemR t).1 htR
      have hmem : φ₂ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₂]; exact ⟨by linarith, by linarith [ht.2]⟩
      simp only [Sum.elim_inr, ContinuousAffineMap.comp_apply]
      rw [← heq' k ⟨hmem, htC⟩, hφ₂]
      by_cases h3 : t ≤ 1 / 2
      · have : t = 1 / 2 := le_antisymm h3 h2
        simp only [δ, this]
        norm_num
        rw [h1, h0']
      · simp only [δ, h3, ↓reduceIte]
  · simp [δ, h0]
  · simp only [δ]
    norm_num
    exact h1'
  · simp only [δ]
    split_ifs with h2
    · exact hT ⟨by linarith [ht.1], by linarith⟩
    · exact hT' ⟨by linarith, by linarith [ht.2]⟩

/-! ### Generic points -/

/-- The join of an affine subspace with a point has dimension at most one more. -/
theorem finrank_sup_affineSpan_singleton_le [FiniteDimensional ℝ V] (Q : AffineSubspace ℝ V)
    (y : V) : finrank ℝ (Q ⊔ affineSpan ℝ {y}).direction ≤ finrank ℝ Q.direction + 1 := by
  rcases (Q : Set V).eq_empty_or_nonempty with hQ | ⟨p, hp⟩
  · rw [(AffineSubspace.coe_eq_bot_iff Q).1 hQ, bot_sup_eq, direction_affineSpan,
      vectorSpan_singleton, finrank_bot]
    omega
  · rw [AffineSubspace.direction_sup hp (mem_affineSpan ℝ (mem_singleton y)),
      direction_affineSpan, vectorSpan_singleton, sup_bot_eq]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    have := finrank_span_le_card (R := ℝ) ({y -ᵥ p} : Set V)
    simpa using this

/-- **The cone trick.** If `a ∉ Q ⊔ {x}`, the segment `[x, a]` meets `Q` at most in `x`. -/
theorem segment_disjoint {Q : AffineSubspace ℝ V} {x a : V} (ha : a ∉ Q ⊔ affineSpan ℝ {x}) :
    ∀ p ∈ segment ℝ x a, p ≠ x → p ∉ Q := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩ hne hmem
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, AffineMap.lineMap_apply_zero] at hne
    exact hne rfl
  · apply ha
    set M' := Q ⊔ affineSpan ℝ {x}
    have hxM : x ∈ M' := le_sup_right (a := Q) (mem_affineSpan ℝ (mem_singleton x))
    have hpM : AffineMap.lineMap x a t ∈ M' := le_sup_left (b := affineSpan ℝ {x}) hmem
    have hdir : t⁻¹ • (AffineMap.lineMap x a t -ᵥ x) ∈ M'.direction :=
      M'.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hpM hxM)
    have heq : t⁻¹ • (AffineMap.lineMap x a t -ᵥ x) +ᵥ x = a := by
      rw [AffineMap.lineMap_vsub_left, smul_smul, inv_mul_cancel₀ h.ne', one_smul, vsub_vadd]
    rw [← heq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hxM

/-! ### The boundary of the cube -/

variable {N : ℕ}

/-- The facet `{x ∈ [0,1]^N | x i = b}`. -/
def facet (i : Fin N) (b : ℝ) : Set (Fin N → ℝ) := {x | x ∈ unitCube N ∧ x i = b}

theorem convex_facet (i : Fin N) (b : ℝ) : Convex ℝ (facet i b) := by
  intro x hx y hy s t hs ht hst
  refine ⟨(convex_Icc (0 : Fin N → ℝ) 1) hx.1 hy.1 hs ht hst, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2]
  rw [← add_mul, hst, one_mul]

theorem facet_subset_frontier {i : Fin N} {b : ℝ} (hb : b = 0 ∨ b = 1) :
    facet i b ⊆ frontier (unitCube N) := fun x hx => by
  rw [frontier_unitCube]
  exact ⟨hx.1, i, hb.imp (fun h => hx.2.trans h) fun h => hx.2.trans h⟩

/-- A generic point of the face `{x ∈ [0,1]^N | x j = b j for j ∈ J}`: one that avoids finitely
many affine subspaces of dimension `< N - |J|`. -/
theorem exists_generic_face (J : Finset (Fin N)) (b : Fin N → ℝ) (hb : ∀ j ∈ J, b j = 0 ∨ b j = 1)
    {n : ℕ} (Q : Fin n → AffineSubspace ℝ (Fin N → ℝ))
    (hQ : ∀ k, finrank ℝ (Q k).direction + J.card < N) :
    ∃ c : Fin N → ℝ, c ∈ unitCube N ∧ (∀ j ∈ J, c j = b j) ∧ ∀ k, c ∉ Q k := by
  classical
  let c₀ : Fin N → ℝ := fun j => if j ∈ J then b j else 1 / 2
  let W : Submodule ℝ (Fin N → ℝ) := ⨅ j ∈ J, LinearMap.ker (LinearMap.proj j)
  have hW : ∀ v, v ∈ W ↔ ∀ j ∈ J, v j = 0 := fun v => by
    simp [W, Submodule.mem_iInf]
  let O : Set (Fin N → ℝ) := {c | c ∈ unitCube N ∧ ∀ j ∈ J, c j = b j}
  have hO : ∀ v ∈ W, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, c₀ + t • v ∈ O := by
    intro v hv
    refine ⟨1 / (2 * (‖v‖ + 1)), by positivity, fun t ht => ⟨⟨fun j => ?_, fun j => ?_⟩,
      fun j hj => ?_⟩⟩
    all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.one_apply, c₀]
    · have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      have htv : t * |v j| ≤ 1 / 2 := by
        calc t * |v j| ≤ 1 / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by
              gcongr
              · exact ht.2.le
              · linarith
          _ = 1 / 2 := by field_simp
      split_ifs with hj
      · rw [(hW v).1 hv j hj, mul_zero, add_zero]
        rcases hb j hj with h | h <;> rw [h]; norm_num
      · have := neg_abs_le (v j)
        nlinarith [ht.1]
    · have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      have htv : t * |v j| ≤ 1 / 2 := by
        calc t * |v j| ≤ 1 / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by
              gcongr
              · exact ht.2.le
              · linarith
          _ = 1 / 2 := by field_simp
      split_ifs with hj
      · rw [(hW v).1 hv j hj, mul_zero, add_zero]
        rcases hb j hj with h | h <;> rw [h]; norm_num
      · have := le_abs_self (v j)
        nlinarith [ht.1]
    · simp only [hj, ↓reduceIte]
      rw [(hW v).1 hv j hj, mul_zero, add_zero]
  have hfinW : finrank ℝ W + J.card = N := by
    -- `W` is the kernel of the restriction to the coordinates in `J`
    let π : (Fin N → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun j => LinearMap.proj (j : Fin N)
    have hker : LinearMap.ker π = W := by
      ext v
      rw [LinearMap.mem_ker, hW]
      constructor
      · intro h j hj
        exact congrFun h ⟨j, hj⟩
      · intro h
        funext j
        exact h j j.2
    have hsurj : LinearMap.range π = ⊤ := by
      refine LinearMap.range_eq_top.2 fun w => ⟨fun i => if hi : i ∈ J then w ⟨i, hi⟩ else 0, ?_⟩
      funext j
      simp [π, j.2]
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_fin_fun] at this
    omega
  have hQ' : ∀ k, ¬ W ≤ (Q k).direction := fun k hle => by
    have := Submodule.finrank_mono hle
    have := hQ k
    omega
  obtain ⟨c, ⟨hc, hcJ⟩, hcQ⟩ := exists_mem_forall_not_mem hO Q hQ'
  exact ⟨c, hc, hcJ, hcQ⟩

/-- **Within a facet.** Two points of a facet off `B` are joined in the facet off `B`, for `B`
covered by affine subspaces of dimension `≤ N - 3`. -/
theorem joinedPL_facet {i : Fin N} {b : ℝ} (hb : b = 0 ∨ b = 1) {n : ℕ}
    {Q : Fin n → AffineSubspace ℝ (Fin N → ℝ)} (hQ : ∀ k, finrank ℝ (Q k).direction + 3 ≤ N)
    {B : Set (Fin N → ℝ)} (hBQ : B ⊆ ⋃ k, (Q k : Set (Fin N → ℝ)))
    {x y : Fin N → ℝ} (hx : x ∈ facet i b) (hy : y ∈ facet i b) (hxB : x ∉ B)
    (hyB : y ∉ B) : JoinedPL (facet i b \ B) x y := by
  -- a generic point `a` of the facet off `Q k ⊔ {x}` and `Q k ⊔ {y}`
  let Q' : Fin n ⊕ Fin n → AffineSubspace ℝ (Fin N → ℝ) :=
    Sum.elim (fun k => Q k ⊔ affineSpan ℝ {x}) (fun k => Q k ⊔ affineSpan ℝ {y})
  let e := finSumFinEquiv (m := n) (n := n)
  have hdim : ∀ (z : Fin N → ℝ) (q : Fin n),
      finrank ℝ (Q q ⊔ affineSpan ℝ {z}).direction + ({i} : Finset (Fin N)).card < N := by
    intro z q
    have h1 := finrank_sup_affineSpan_singleton_le (Q q) z
    have h2 := hQ q
    rw [Finset.card_singleton]
    omega
  obtain ⟨a, ha, haJ, haQ⟩ := exists_generic_face {i} (fun _ => b) (by simpa using hb)
    (fun k => Q' (e.symm k)) (fun k => by
      generalize e.symm k = q
      rcases q with q | q
      · exact hdim x q
      · exact hdim y q)
  have haF : a ∈ facet i b := ⟨ha, haJ i (Finset.mem_singleton_self i)⟩
  have hseg : ∀ z ∈ facet i b, z ∉ B → (∀ k, a ∉ Q k ⊔ affineSpan ℝ {z}) →
      segment ℝ z a ⊆ facet i b \ B := fun z hz hzB hza p hp =>
    ⟨(convex_facet i b).segment_subset hz haF hp, fun hpB => by
      by_cases hpz : p = z
      · exact hzB (hpz ▸ hpB)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hBQ hpB)
        exact segment_disjoint (hza k) p hp hpz hk⟩
  have hxa := hseg x hx hxB fun k h => haQ (e (.inl k)) (by simpa [Q'] using h)
  have hya := hseg y hy hyB fun k h => haQ (e (.inr k)) (by simpa [Q'] using h)
  exact (JoinedPL.of_segment hxa).trans (JoinedPL.of_segment hya).symm

/-- **Walking on the boundary of the cube.** For `N ≥ 2`, two points of `∂[0,1]^N` off finitely
many affine subspaces of dimension `≤ N - 3` are joined in `∂[0,1]^N` off them. -/
theorem joinedPL_frontier (hN : 2 ≤ N) {n : ℕ} {Q : Fin n → AffineSubspace ℝ (Fin N → ℝ)}
    (hQ : ∀ k, finrank ℝ (Q k).direction + 3 ≤ N) {B : Set (Fin N → ℝ)}
    (hBQ : B ⊆ ⋃ k, (Q k : Set (Fin N → ℝ))) {x y : Fin N → ℝ}
    (hx : x ∈ frontier (unitCube N)) (hy : y ∈ frontier (unitCube N)) (hxQ : x ∉ B)
    (hyQ : y ∉ B) : JoinedPL (frontier (unitCube N) \ B) x y := by
  classical
  set T := frontier (unitCube N) \ B
  have hQ2 := hQ
  have hfacetT : ∀ {i : Fin N} {b : ℝ}, (b = 0 ∨ b = 1) → facet i b \ B ⊆ T := fun hb =>
    sdiff_subset_sdiff_left (facet_subset_frontier hb)
  -- points of the frontier lie on facets
  have hon : ∀ z ∈ frontier (unitCube N), ∃ i, ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ z ∈ facet i b := by
    intro z hz
    rw [frontier_unitCube] at hz
    obtain ⟨hz, i, hi⟩ := hz
    rcases hi with h | h
    · exact ⟨i, 0, Or.inl rfl, hz, h⟩
    · exact ⟨i, 1, Or.inr rfl, hz, h⟩
  -- a ridge point off `Q`
  have hridge : ∀ i j : Fin N, i ≠ j → ∀ b b' : ℝ, (b = 0 ∨ b = 1) → (b' = 0 ∨ b' = 1) →
      ∃ c, c ∈ facet i b ∧ c ∈ facet j b' ∧ c ∉ B := by
    intro i j hij b b' hb hb'
    obtain ⟨c, hc, hcJ, hcQ⟩ := exists_generic_face {i, j} (fun l => if l = i then b else b')
      (by
        intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · simpa using hb
        · rw [Finset.mem_singleton.1 hl]; simp only [hij.symm, ↓reduceIte]; exact hb')
      Q (fun k => by
        rw [Finset.card_pair hij]
        have := hQ k
        omega)
    refine ⟨c, ⟨hc, ?_⟩, ⟨hc, ?_⟩, fun hcB => ?_⟩
    · simpa using hcJ i (by simp)
    · simpa [hij.symm] using hcJ j (by simp)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hBQ hcB)
      exact hcQ k hk
  -- two points on facets `F i b`, `F j b'` with `i ≠ j`
  have hadj : ∀ {u v : Fin N → ℝ} {i j : Fin N} {b b' : ℝ}, i ≠ j → (b = 0 ∨ b = 1) →
      (b' = 0 ∨ b' = 1) → u ∈ facet i b → v ∈ facet j b' → u ∉ B →
      v ∉ B → JoinedPL T u v := by
    intro u v i j b b' hij hb hb' hu hv huQ hvQ
    obtain ⟨c, hci, hcj, hcQ⟩ := hridge i j hij b b' hb hb'
    exact ((joinedPL_facet hb hQ2 hBQ hu hci huQ hcQ).mono (hfacetT hb)).trans
      ((joinedPL_facet hb' hQ2 hBQ hcj hv hcQ hvQ).mono (hfacetT hb'))
  obtain ⟨i, b, hb, hxi⟩ := hon x hx
  obtain ⟨j, b', hb', hyj⟩ := hon y hy
  by_cases hij : i = j
  · subst hij
    by_cases hbb : b = b'
    · subst hbb
      exact (joinedPL_facet hb hQ2 hBQ hxi hyj hxQ hyQ).mono (hfacetT hb)
    · -- opposite facets: through a third facet
      obtain ⟨l, hl⟩ : ∃ l : Fin N, l ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; simp [Fin.ext_iff] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
      obtain ⟨c, hci, hcl, hcQ⟩ := hridge i l hl.symm b 0 hb (Or.inl rfl)
      exact (hadj hl.symm hb (Or.inl rfl) hxi hcl hxQ hcQ).trans
        (hadj (Ne.symm hl.symm) (Or.inl rfl) hb' hcl hyj hcQ hyQ |>.mono le_rfl)
  · exact hadj hij hb hb' hxi hyj hxQ hyQ

/-- The image of a set of dimension `≤ k` under a map piecewise affine on a superset. -/
theorem dimLE_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {W S : Set E}
    (hg : TauCeti.IsPiecewiseAffineOn g W) (hSW : S ⊆ W) {k : ℤ} (hS : DimLE S k) :
    DimLE (g '' S) k := by
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  have hsub : g '' S ⊆ ⋃ i ∈ (univ : Set (Fin n)), (A i).toAffineMap '' S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSW hx))
    exact mem_biUnion (mem_univ i) ⟨x, hx, (heq i ⟨hSW hx, hi⟩).symm⟩
  exact (DimLE.biUnion finite_univ fun i _ => hS.image (A i).toAffineMap).mono hsub le_rfl

end SpherePath

open SpherePath in
/-- **Lemma (C).** A PL `n`-sphere (`n ≥ 1`) minus a set of dimension `≤ n - 2` is PL
path-connected. -/
theorem IsPLSphere.joinedPL_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {S B : Set E} (hS : IsPLSphere n S) (hn : 1 ≤ n)
    (hB : DimLE B ((n : ℤ) - 2)) {p q : E} (hp : p ∈ S \ B) (hq : q ∈ S \ B) :
    JoinedPL (S \ B) p q := by
  set X := frontier (unitCube (n + 1))
  obtain ⟨e⟩ := hS
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hXc : IsCompact X := (isCompact_unitCube _).of_isClosed_subset isClosed_frontier
    (isCompact_unitCube _).isClosed.frontier_subset
  have hfX : MapsTo f X S := fun x hx => by rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hgS : MapsTo g S X := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  have hfg : ∀ y ∈ S, f (g y) = y := fun y hy => by
    rw [hge ⟨y, hy⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]; simp
  have hSc : IsCompact S := by
    have hsurj : f '' X = S := by
      refine Subset.antisymm (image_subset_iff.2 hfX) fun y hy => ⟨g y, hgS hy, hfg y hy⟩
    exact hsurj ▸ hXc.image_of_continuousOn hf.continuousOn
  have hgpa : TauCeti.IsPiecewiseAffineOn g S :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hSc
  -- the bad set in the model
  have hginj : InjOn g S := fun y hy y' hy' h => by
    rw [← hfg y hy, ← hfg y' hy', h]
  obtain ⟨m, Q, hBQ, hQ⟩ := dimLE_image hgpa inter_subset_left
    (hB.mono inter_subset_right le_rfl)
  have hQ3 : ∀ k, finrank ℝ (Q k).direction + 3 ≤ n + 1 := fun k => by have := hQ k; omega
  have hoff : ∀ y ∈ S \ B, g y ∉ g '' (S ∩ B) := by
    rintro y hy ⟨z, hz, hzy⟩
    exact hy.2 (hginj hz.1 hy.1 hzy ▸ hz.2)
  obtain ⟨γ, hγ, hγ0, hγ1, hγT⟩ := joinedPL_frontier (by omega) hQ3 hBQ (hgS hp.1) (hgS hq.1)
    (hoff p hp) (hoff q hq)
  have hγX : MapsTo γ (Icc 0 1) X := fun t ht => (hγT ht).1
  refine ⟨f ∘ γ, (hf.comp hγ.isPLOn hγX).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    isCompact_Icc, by simp [hγ0, hfg p hp.1], by simp [hγ1, hfg q hq.1], fun t ht => ?_⟩
  refine ⟨hfX (hγX ht), fun hB' => (hγT ht).2 ?_⟩
  have hX' := hγX ht
  refine ⟨f (γ t), ⟨hfX hX', hB'⟩, ?_⟩
  rw [hge ⟨_, hfX hX'⟩]
  have := hfe ⟨γ t, hX'⟩
  simp only [this]
  simp

end TopComb
