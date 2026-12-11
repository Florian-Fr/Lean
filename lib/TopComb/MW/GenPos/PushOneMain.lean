module

public import TopComb.MW.GenPos.PushOneTools
public import TopComb.MW.LinearFrame.Bridge.PushOff

@[expose] public section

/-!
# The push-off for loops

`TopComb.MW.LinearFrame.pushOffStmt_one : PushOffStmt 1`.

The loop `u ∘ P` is triangulated as a polygon of vertices `W i` of a triangulation `K` of `M ∩ C`
(`exists_setup`). In a fat face `ρ i` along each edge, generic spokes (`exists_spoke`) give the ends
of sector paths in the links of the vertices (`exists_sector`), refined to common breakpoints
(`exists_breaks`). Generic middle points of the bridges (`exists_mid`) complete the data of the
annulus (`exists_core`, `Geo.annulus`).
-/

noncomputable section

open Set Metric Module Geometry Topology TopComb TopComb.RegNbhd

namespace TopComb.MW

namespace PushOne

variable {s : ℕ}

local notation "𝔼" => Fin s → ℝ

/-- The loop `u ∘ P` of the push-off. -/
theorem loop_facts {Ξ : Set 𝔼} {u : (Fin 2 → ℝ) → 𝔼}
    (hu : TauCeti.IsPiecewiseAffineOn u (CubeBd 2)) (huinj : InjOn u (CubeBd 2))
    (huΞ : MapsTo u (CubeBd 2) Ξ) :
    TauCeti.IsPiecewiseAffineOn (u ∘ Perimeter.P) (Icc 0 8) ∧ InjOn (u ∘ Perimeter.P) (Ico 0 8) ∧
      (u ∘ Perimeter.P) 8 = (u ∘ Perimeter.P) 0 ∧ MapsTo (u ∘ Perimeter.P) (Icc 0 8) Ξ := by
  refine ⟨hu.comp Perimeter.isPiecewiseAffineOn_P fun t ht => Perimeter.P_mem ht, ?_, ?_,
    fun t ht => huΞ (Perimeter.P_mem ht)⟩
  · intro a ha b hb h
    have h1 := huinj (Perimeter.P_mem ⟨ha.1, ha.2.le⟩) (Perimeter.P_mem ⟨hb.1, hb.2.le⟩) h
    rw [← Perimeter.θ_P ha, ← Perimeter.θ_P hb, h1]
  · simp [Perimeter.P_zero, Perimeter.P_eight]


/-- The polygon of the setup, indexed periodically. -/
structure Poly (K : SimplicialComplex ℝ 𝔼) (N : ℕ) (W : ℕ → 𝔼) (Ξ : Set 𝔼) : Prop where
  N4 : 4 ≤ N
  per : ∀ j, W (j + N) = W j
  vert : ∀ j, W j ∈ K.vertices
  edge : ∀ j, ({W j, W (j + 1)} : Finset 𝔼) ∈ K.faces
  ne : ∀ a k, 0 < k → k < N → W (a + k) ≠ W a
  shift : ∀ a b, W a = W b → W (a + 1) = W (b + 1)
  seg : ∀ j, segment ℝ (W j) (W (j + 1)) ⊆ Ξ

theorem poly_of_setup {K : SimplicialComplex ℝ 𝔼} {N : ℕ} {θ : ℕ → ℝ} {γ0 : ℝ → 𝔼} {Ξ : Set 𝔼}
    (hN : 4 ≤ N) (hmono : StrictMonoOn θ (Iic N)) (hθ0 : θ 0 = 0) (hθN : θ N = 8)
    (hinj : InjOn γ0 (Ico 0 8)) (h8 : γ0 8 = γ0 0) (hΞ : MapsTo γ0 (Icc 0 8) Ξ)
    (hlin : ∀ i < N, ∀ t ∈ Icc (θ i) (θ (i + 1)),
      γ0 t = AffineMap.lineMap (γ0 (θ i)) (γ0 (θ (i + 1))) ((t - θ i) / (θ (i + 1) - θ i)))
    (hvert : ∀ i ≤ N, γ0 (θ i) ∈ K.vertices)
    (hedge : ∀ i < N, ({γ0 (θ i), γ0 (θ (i + 1))} : Finset 𝔼) ∈ K.faces) :
    Poly K N (fun j => γ0 (θ (j % N))) Ξ ∧
      ∀ j, γ0 (θ ((j + 1) % N)) = γ0 (θ (j % N + 1)) := by
  have hNpos : 0 < N := by omega
  have hθI : ∀ i ≤ N, θ i ∈ Icc (0 : ℝ) 8 := fun i hi => by
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [hθ0]
      · rw [← hθ0]; exact (hmono (by simp) (by simpa using hi) h).le
    · rcases eq_or_lt_of_le hi with rfl | h
      · rw [hθN]
      · rw [← hθN]; exact (hmono (by simpa using hi) (by simp) h).le
  have hθlt : ∀ i < N, θ i < 8 := fun i hi => by
    rw [← hθN]; exact hmono (by simpa using hi.le) (by simp) hi
  have hsucc : ∀ j, γ0 (θ ((j + 1) % N)) = γ0 (θ (j % N + 1)) := fun j => by
    have hj := Nat.mod_lt j hNpos
    rcases Nat.lt_or_ge (j % N + 1) N with h | h
    · rw [show (j + 1) % N = j % N + 1 by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega),
        Nat.mod_eq_of_lt h]]
    · have h1 : j % N + 1 = N := by omega
      rw [h1, hθN, h8, ← hθ0, show (j + 1) % N = 0 by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), h1, Nat.mod_self]]
  have hWinj : ∀ a b, γ0 (θ (a % N)) = γ0 (θ (b % N)) → a % N = b % N := fun a b h => by
    have ha := Nat.mod_lt a hNpos
    have hb := Nat.mod_lt b hNpos
    have := hinj ⟨(hθI _ ha.le).1, hθlt _ ha⟩ ⟨(hθI _ hb.le).1, hθlt _ hb⟩ h
    exact hmono.injOn (by simpa using ha.le) (by simpa using hb.le) this
  refine ⟨⟨hN, fun j => by simp, fun j => hvert _ (Nat.mod_lt j hNpos).le, fun j => ?_,
    fun a k hk hkN h => ?_, fun a b h => ?_, fun j => ?_⟩, hsucc⟩
  · rw [hsucc]; exact hedge _ (Nat.mod_lt j hNpos)
  · have := hWinj _ _ h
    have h2 : (a + k) % N = (a % N + k) % N := by
      rw [Nat.add_mod a k, Nat.add_mod (a % N) k, Nat.mod_mod]
    rw [h2] at this
    have ha := Nat.mod_lt a hNpos
    rcases Nat.lt_or_ge (a % N + k) N with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at this; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have := hWinj _ _ h
    rw [hsucc, hsucc, this]
  · rw [hsucc]
    have hj := Nat.mod_lt j hNpos
    intro y hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨l, hl, rfl⟩ := hy
    have hlt : θ (j % N) < θ (j % N + 1) := hmono (by simpa using hj.le) (by simpa using hj)
      (by omega)
    set τ := θ (j % N) + l * (θ (j % N + 1) - θ (j % N))
    have hτ : τ ∈ Icc (θ (j % N)) (θ (j % N + 1)) := ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    have := hlin _ hj τ hτ
    have hτ' : (τ - θ (j % N)) / (θ (j % N + 1) - θ (j % N)) = l := by
      field_simp [sub_ne_zero.2 hlt.ne']; ring
    rw [hτ'] at this
    rw [← this]
    exact hΞ ⟨(hθI _ hj.le).1.trans hτ.1, hτ.2.trans (hθI _ hj).2⟩

theorem per_mod {α : Type*} {N : ℕ} {f : ℕ → α} (h : ∀ j, f (j + N) = f j) (j : ℕ) :
    f (j % N) = f j := by
  have : ∀ q, f (j % N + N * q) = f (j % N) := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, h, ih]
  conv_rhs => rw [← Nat.mod_add_div j N]
  exact (this _).symm

/-- Coordinates of a vertex. -/
theorem coord_vert {σ : Finset 𝔼} (hs : AffineIndependent ℝ ((↑) : σ → 𝔼)) (j : σ) {v : 𝔼}
    (hv : v ∈ σ) : simplexCoord hs j v = if (j : 𝔼) = v then 1 else 0 := by
  by_cases h : (j : 𝔼) = v
  · rw [ite_eq_left h]
    have : j = ⟨v, hv⟩ := Subtype.ext h
    subst this; exact simplexCoord_self hs _
  · rw [ite_eq_right h]
    exact simplexCoord_ne hs (j := ⟨v, hv⟩) fun h' => h (by rw [h'])

/-- The dimension of the span of a face. -/
theorem finrank_face {σ : Finset 𝔼} (hs : AffineIndependent ℝ ((↑) : σ → 𝔼)) (hne : σ.Nonempty) :
    finrank ℝ (affineSpan ℝ (σ : Set 𝔼)).direction + 1 = σ.card := by
  have := hne.card_pos
  rw [direction_affineSpan, ← range_coe_finset σ, hs.finrank_vectorSpan (n := σ.card - 1)]
  · omega
  · simp; omega

/-- **Generic points in a face**, with all coordinates positive. -/
theorem exists_gen {σ : Finset 𝔼} (hs : AffineIndependent ℝ ((↑) : σ → 𝔼)) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ affineSpan ℝ (σ : Set 𝔼)) (h0 : ∀ j, 0 < simplexCoord hs j x₀) {ι : Type*}
    [Finite ι] (g : ι → 𝔼 →ᴬ[ℝ] ℝ) (hg : ∀ k, 0 < g k x₀) (𝓐 : Set (AffineSubspace ℝ 𝔼))
    (h𝓐 : 𝓐.Finite) (hne : σ.Nonempty) (hdim : ∀ A ∈ 𝓐, finrank ℝ A.direction + 1 < σ.card) :
    ∃ z ∈ affineSpan ℝ (σ : Set 𝔼), (∀ j, 0 < simplexCoord hs j z) ∧ (∀ k, 0 < g k z) ∧
      ∀ A ∈ 𝓐, z ∉ A := by
  obtain ⟨z, hz, hpos, hA⟩ := exists_generic hx₀ (Sum.elim (simplexCoord hs) g)
    (fun k => by cases k <;> simp [h0, hg]) 𝓐 h𝓐 fun A hA => by
      have := hdim A hA; have := finrank_face hs hne; omega
  exact ⟨z, hz, fun j => hpos (Sum.inl j), fun k => hpos (Sum.inr k), hA⟩


/-- Coordinates of a point of an edge of a face. -/
theorem coord_lineMap {σ : Finset 𝔼} (hs : AffineIndependent ℝ ((↑) : σ → 𝔼)) (j : σ) {v w : 𝔼}
    (hv : v ∈ σ) (hw : w ∈ σ) (t : ℝ) :
    simplexCoord hs j (AffineMap.lineMap v w t) = (if (j : 𝔼) = v then 1 else 0) +
      t * ((if (j : 𝔼) = w then 1 else 0) - (if (j : 𝔼) = v then 1 else 0)) := by
  rw [simplexCoord_lineMap, coord_vert hs j hv, coord_vert hs j hw]

theorem Poly.W_mod {K : SimplicialComplex ℝ 𝔼} {N : ℕ} {W : ℕ → 𝔼} {Ξ : Set 𝔼}
    (hP : Poly K N W Ξ) (i k : ℕ) : W (i % N + k) = W (i + k) :=
  per_mod (f := fun j => W (j + k)) (fun j => by rw [add_right_comm, hP.per]) i

/-- **Fat faces along the polygon.** -/
theorem exists_faces {m N : ℕ} {M C Ξ : Set 𝔼} (hM : IsPLManifold m M)
    {K : SimplicialComplex ℝ 𝔼} (hK : Triangulates K (M ∩ C)) (hC : ∀ x ∈ Ξ, C ∈ 𝓝 x)
    (hΞM : Ξ ⊆ M) {W : ℕ → 𝔼} (hP : Poly K N W Ξ) :
    ∃ ρ : ℕ → Finset 𝔼, ∀ i, ρ i ∈ K.faces ∧ W i ∈ ρ i ∧ W (i + 1) ∈ ρ i ∧
      m + 1 ≤ (ρ i).card ∧ ρ (i + N) = ρ i := by
  have h : ∀ i, ∃ ρ ∈ K.faces, ({W i, W (i + 1)} : Finset 𝔼) ⊆ ρ ∧ m + 1 ≤ ρ.card := fun i => by
    have hne : W i ≠ W (i + 1) := (hP.ne i 1 one_pos (by have := hP.N4; omega)).symm
    have hy : AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ) ∈ Ξ :=
      hP.seg i (by rw [segment_eq_image_lineMap]; exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
    refine exists_fat_face hM hK (hP.edge i) ?_ (fun j => ?_) (hΞM hy) (hC _ hy)
    · have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (1 / 2 : ℝ) (W i) (W (i + 1))
      simpa using this
    · rw [coord_lineMap _ j (by simp) (by simp)]
      obtain ⟨j, hj⟩ := j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [hne]; norm_num
      · simp [hne.symm]
  choose ρ hρ hsub hcard using h
  refine ⟨fun i => ρ (i % N), fun i => ⟨hρ _, ?_, ?_, hcard _, by simp⟩⟩
  · have := hsub (i % N) (by simp : W (i % N) ∈ _)
    rwa [show W (i % N) = W i by simpa using hP.W_mod i 0] at this
  · have := hsub (i % N) (by simp : W (i % N + 1) ∈ _)
    rwa [hP.W_mod i 1] at this

/-- **A spoke.** In a fat face `ρ` with vertices `w ≠ u`, a generic point `a` of the face opposite
`w`, close to `u`: the cone from `w` over `(u, a]` avoids the subspaces of `𝓡`, and so does the
half-way point `w + (a - w) / 2` relative to the midpoint of `[w, u]`. -/
theorem exists_spoke {m : ℕ} (hm : 2 ≤ m) {K : SimplicialComplex ℝ 𝔼} {ρ : Finset 𝔼} (hρ : ρ ∈ K.faces)
    (hcard : m + 1 ≤ ρ.card) {w u : 𝔼} (hw : w ∈ ρ) (hu : u ∈ ρ) (huw : u ≠ w)
    {𝓡 : Set (AffineSubspace ℝ 𝔼)} (h𝓡 : 𝓡.Finite) (h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 3 ≤ m)
    {𝓑 : Set (AffineSubspace ℝ 𝔼)} (h𝓑 : 𝓑.Finite) (h𝓑d : ∀ A ∈ 𝓑, finrank ℝ A.direction < m) :
    ∃ a ∈ convexHull ℝ ((ρ.erase w : Finset 𝔼) : Set 𝔼),
      3 / 4 ≤ simplexCoord (K.indep hρ) ⟨u, hu⟩ a ∧ simplexCoord (K.indep hρ) ⟨u, hu⟩ a < 1 ∧
      (∀ x ∈ segment ℝ u a, x ≠ u → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
        AffineMap.lineMap w x s ∉ Q) ∧
      (∀ Q ∈ 𝓡, AffineMap.lineMap w a (1 / 2 : ℝ) ∉
        Q ⊔ affineSpan ℝ {AffineMap.lineMap w u (1 / 2 : ℝ)}) ∧
      (∀ A ∈ 𝓑, w ∈ A → a ∉ A) := by
  classical
  set hs := K.indep hρ
  have hne : ρ.Nonempty := ⟨w, hw⟩
  obtain ⟨c, hc, hcc⟩ := centroid_coord hs hne
  have hcpos : (0 : ℝ) < ρ.card := by exact_mod_cast hne.card_pos
  set x₀ := AffineMap.lineMap u c (1 / 4 : ℝ)
  have hx₀ : x₀ ∈ affineSpan ℝ (ρ : Set 𝔼) :=
    AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ hu) hc
  have hx₀c : ∀ j, simplexCoord hs j x₀ = (if (j : 𝔼) = u then 1 else 0) +
      1 / 4 * (1 / ρ.card - if (j : 𝔼) = u then 1 else 0) := fun j => by
    rw [simplexCoord_lineMap, coord_vert hs j hu, hcc]
  set mm := AffineMap.lineMap w u (1 / 2 : ℝ)
  set 𝓐 := ((fun Q => Q ⊔ affineSpan ℝ {u, w}) '' 𝓡 ∪
    (fun Q => (Q ⊔ affineSpan ℝ {mm}) ⊔ affineSpan ℝ {w}) '' 𝓡) ∪ 𝓑
  have h𝓐 : 𝓐.Finite := ((h𝓡.image _).union (h𝓡.image _)).union h𝓑
  obtain ⟨z, hz, hzpos, hzg, hzA⟩ := exists_gen hs hx₀ (fun j => by
      rw [hx₀c]; split_ifs
      · have : 0 < 1 / (ρ.card : ℝ) := by positivity
        linarith
      · have : 0 < 1 / (ρ.card : ℝ) := by positivity
        linarith)
    (fun _ : Unit => simplexCoord hs ⟨u, hu⟩ - ContinuousAffineMap.const ℝ 𝔼 (3 / 4 : ℝ))
    (fun _ => by
      change 0 < simplexCoord hs ⟨u, hu⟩ x₀ - 3 / 4
      rw [hx₀c, ite_eq_left rfl]
      have : 0 < 1 / (ρ.card : ℝ) := by positivity
      linarith) 𝓐 h𝓐 hne (fun A hA => by
      rcases hA with (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) | hA
      · dsimp only; have := finrank_sup_pair_le Q u w; have := h𝓡d Q hQ; omega
      · dsimp only
        have := SpherePath.finrank_sup_affineSpan_singleton_le (Q ⊔ affineSpan ℝ {mm}) w
        have := SpherePath.finrank_sup_affineSpan_singleton_le Q mm
        have := h𝓡d Q hQ; omega
      · have := h𝓑d A hA; omega)
  have hzu : 3 / 4 < simplexCoord hs ⟨u, hu⟩ z := by
    have := hzg (); change 0 < simplexCoord hs ⟨u, hu⟩ z - 3 / 4 at this; linarith
  obtain ⟨κ, hκ, ha, hacoord⟩ := radial hs hw hz hzpos ⟨⟨u, hu⟩, huw⟩
  set a := AffineMap.lineMap w z κ
  have hκ0 : κ ≠ 0 := by linarith
  have hwmem : ∀ A : AffineSubspace ℝ 𝔼, w ∈ A → a ∈ A → z ∈ A := fun A hwA haA =>
    mem_of_lineMap_mem hwA haA hκ0
  have hau : simplexCoord hs ⟨u, hu⟩ a = κ * simplexCoord hs ⟨u, hu⟩ z := hacoord _ huw
  -- a third vertex
  obtain ⟨v, hv, hvu, hvw⟩ : ∃ v ∈ ρ, v ≠ u ∧ v ≠ w := by
    by_contra hcon
    push Not at hcon
    have : ρ ⊆ {u, w} := fun v hv => by
      by_cases h : v = u
      · simp [h]
      · simp [hcon v hv h]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := u) (b := w)
    omega
  refine ⟨a, ha, ?_, ?_, ?_, ?_, fun A hA hwA haA => hzA A (Or.inr hA) (hwmem A hwA haA)⟩
  · rw [hau]; nlinarith
  · have hsum := (eq_affineCombination_simplexCoord hs
      (convexHull_subset_affineSpan _ (convexHull_mono (by simp) ha))).1
    have hav : 0 < simplexCoord hs ⟨v, hv⟩ a := by
      rw [hacoord _ hvw]; exact mul_pos (by linarith) (hzpos _)
    have hnn : ∀ j, 0 ≤ simplexCoord hs j a := fun j =>
      simplexCoord_nonneg hs (convexHull_mono (by simp) ha) j
    have := Finset.add_le_sum (f := fun j => simplexCoord hs j a) (s := Finset.univ)
      (fun j _ => hnn j) (Finset.mem_univ ⟨u, hu⟩) (Finset.mem_univ ⟨v, hv⟩)
      (fun h => hvu (congrArg Subtype.val h).symm)
    rw [hsum] at this
    linarith
  · intro x hx hxu s' hs' Q hQ hP
    set A := Q ⊔ affineSpan ℝ {u, w}
    have huA : u ∈ A := le_sup_right (a := Q) (subset_affineSpan ℝ _ (by simp))
    have hwA : w ∈ A := le_sup_right (a := Q) (subset_affineSpan ℝ _ (by simp))
    have hxA : x ∈ A := mem_of_lineMap_mem hwA (le_sup_left (b := affineSpan ℝ {u, w}) hP)
      hs'.1.ne'
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨σ, -, rfl⟩ := hx
    have hσ : σ ≠ 0 := fun h => hxu (by rw [h, AffineMap.lineMap_apply_zero])
    exact hzA A (Or.inl (Or.inl ⟨Q, hQ, rfl⟩)) (hwmem A hwA (mem_of_lineMap_mem huA hxA hσ))
  · intro Q hQ hq
    set A := (Q ⊔ affineSpan ℝ {mm}) ⊔ affineSpan ℝ {w}
    have hwA : w ∈ A := le_sup_right (a := Q ⊔ affineSpan ℝ {mm}) (mem_affineSpan ℝ (by simp))
    exact hzA A (Or.inl (Or.inr ⟨Q, hQ, rfl⟩)) (hwmem A hwA
      (mem_of_lineMap_mem hwA (le_sup_left (b := affineSpan ℝ {w}) hq) (by norm_num)))

section Sector

/-- The face of a fat face opposite `w` lies in the link of `w`. -/
theorem erase_mem_link {K : SimplicialComplex ℝ 𝔼} {w : 𝔼} {ρ : Finset 𝔼} (hρ : ρ ∈ K.faces) (hw : w ∈ ρ) {u : 𝔼} (hu : u ∈ ρ)
    (huw : u ≠ w) : ρ.erase w ∈ (faceLink K {w}).faces := by
  classical
  refine ⟨K.down_closed hρ (Finset.erase_subset _ _) ⟨u, Finset.mem_erase.2 ⟨huw, hu⟩⟩,
    Finset.disjoint_singleton_right.2 (Finset.notMem_erase w ρ), by
      rw [Finset.union_singleton, Finset.insert_erase hw]; exact hρ⟩

theorem conv_erase_sub_link {K : SimplicialComplex ℝ 𝔼} {w : 𝔼} {ρ : Finset 𝔼} (hρ : ρ ∈ K.faces) (hw : w ∈ ρ) {u : 𝔼} (hu : u ∈ ρ)
    (huw : u ≠ w) : convexHull ℝ ((ρ.erase w : Finset 𝔼) : Set 𝔼) ⊆ (faceLink K {w}).space :=
  fun _ hx => SimplicialComplex.mem_space_iff.2 ⟨_, erase_mem_link hρ hw hu huw, hx⟩

/-- The cone from `w` over its link lies in `|K|`. -/
theorem cone_mem_space {K : SimplicialComplex ℝ 𝔼} {w : 𝔼} {ℓ : 𝔼} (hℓ : ℓ ∈ (faceLink K {w}).space) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap w ℓ s ∈ K.space := by
  classical
  obtain ⟨τ, hτ, hℓτ⟩ := SimplicialComplex.mem_space_iff.1 hℓ
  refine SimplicialComplex.mem_space_iff.2 ⟨_, hτ.2.2, ?_⟩
  refine (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (by simp)) ?_ hs
  exact convexHull_mono (by simp) hℓτ

/-- **The sector path at a polygon vertex.** -/
theorem exists_sector {m : ℕ} (hm : 5 ≤ m) {K : SimplicialComplex ℝ 𝔼} {w : 𝔼} {M C : Set 𝔼}
    (hK : Triangulates K (M ∩ C))
    (hwK : w ∈ K.vertices) (hC : C ∈ 𝓝 w) (hwM : w ∈ M) (hint : IsPLInteriorPoint m M w)
    {𝓡 : Set (AffineSubspace ℝ 𝔼)} (h𝓡 : 𝓡.Finite) (h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 3 ≤ m)
    {u₁ u₂ a b : 𝔼} (hu₁Q : ∃ Q ∈ 𝓡, u₁ ∈ Q) (hu₂Q : ∃ Q ∈ 𝓡, u₂ ∈ Q)
    {ρa ρb : Finset 𝔼} (hρa : ρa ∈ K.faces) (hwa : w ∈ ρa) (hua : u₁ ∈ ρa) (hu₁w : u₁ ≠ w)
    (hρb : ρb ∈ K.faces) (hwb : w ∈ ρb) (hub : u₂ ∈ ρb) (hu₂w : u₂ ≠ w)
    (ha : a ∈ convexHull ℝ ((ρa.erase w : Finset 𝔼) : Set 𝔼)) (hau : a ≠ u₁)
    (hb : b ∈ convexHull ℝ ((ρb.erase w : Finset 𝔼) : Set 𝔼)) (hbu : b ≠ u₂)
    (hga : ∀ x ∈ segment ℝ u₁ a, x ≠ u₁ → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
      AffineMap.lineMap w x s ∉ Q)
    (hgb : ∀ x ∈ segment ℝ b u₂, x ≠ u₂ → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
      AffineMap.lineMap w x s ∉ Q)
    (hdisj : Disjoint (segment ℝ u₁ a) (segment ℝ b u₂)) :
    ∃ γ : ℝ → 𝔼, TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = u₁ ∧
      γ 1 = u₂ ∧ MapsTo γ (Icc 0 1) (faceLink K {w}).space ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡, AffineMap.lineMap w (γ τ) s ∉ Q) ∧
      MapsTo γ (Icc 0 (1 / 2)) (segment ℝ u₁ a) ∧ MapsTo γ (Icc (3 / 4) 1) (segment ℝ b u₂) := by
  classical
  set S := (faceLink K {w}).space
  set B := {ℓ ∈ S | ∃ s ∈ Ioc (0 : ℝ) 1, ∃ Q ∈ 𝓡, AffineMap.lineMap w ℓ s ∈ Q}
  have hB : DimLE B (((m - 1 : ℕ) : ℤ) - 2) :=
    (dimLE_bad hK.1 w h𝓡 (d := m - 3) fun Q hQ => by have := h𝓡d Q hQ; omega).mono subset_rfl
      (by omega)
  have hSa := conv_erase_sub_link hρa hwa hua hu₁w
  have hSb := conv_erase_sub_link hρb hwb hub hu₂w
  have hu₁S : u₁ ∈ S := hSa (subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hu₁w, hua⟩))
  have hu₂S : u₂ ∈ S := hSb (subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hu₂w, hub⟩))
  have hS : IsPLSphere (m - 1) S := isPLSphere_link (m := m - 1) hK hwK hC hwM
    (by rwa [Nat.sub_add_cancel (by omega)]) ⟨u₁, hu₁S⟩
  have hbad : ∀ {u}, u ∈ S → (∃ Q ∈ 𝓡, u ∈ Q) → u ∈ B := fun hu ⟨Q, hQ, huQ⟩ =>
    ⟨hu, 1, ⟨one_pos, le_rfl⟩, Q, hQ, by rwa [AffineMap.lineMap_apply_one]⟩
  have hsa : segment ℝ u₁ a ⊆ S := ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hu₁w, hua⟩)) ha).trans hSa
  have hsb : segment ℝ b u₂ ⊆ S := ((convex_convexHull ℝ _).segment_subset hb
    (subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hu₂w, hub⟩))).trans hSb
  have hga' : ∀ x ∈ segment ℝ u₁ a, x ≠ u₁ → x ∉ B := fun x hx hxu ⟨_, s, hs, Q, hQ, h⟩ =>
    hga x hx hxu s hs Q hQ h
  have hgb' : ∀ x ∈ segment ℝ b u₂, x ≠ u₂ → x ∉ B := fun x hx hxu ⟨_, s, hs, Q, hQ, h⟩ =>
    hgb x hx hxu s hs Q hQ h
  obtain ⟨γ, hPL, hinj, h0, h1, hS', hgood, hA, hB'⟩ := SectorPath.exists_sectorPath hS (by omega) hB
    (hbad hu₁S hu₁Q) (hbad hu₂S hu₂Q)
    ⟨hsa (right_mem_segment ℝ _ _), hga' a (right_mem_segment ℝ _ _) hau⟩
    ⟨hsb (left_mem_segment ℝ _ _), hgb' b (left_mem_segment ℝ _ _) hbu⟩
    (fun hab => Set.disjoint_left.1 hdisj (right_mem_segment ℝ _ _)
      (by rw [hab]; exact left_mem_segment ℝ _ _)) hsa hsb hga' hgb' hdisj
  refine ⟨γ, hPL, hinj, h0, h1, hS', fun τ hτ s hs Q hQ h => hgood τ hτ
    ⟨hS' (Ioo_subset_Icc_self hτ), s, hs, Q, hQ, h⟩, hA, hB'⟩

end Sector

/-- **Periodic choice.** -/
theorem periodic_choice {α β : Type*} {N : ℕ} (d : ℕ → β) (hd : ∀ i, d (i + N) = d i)
    (Q : β → α → Prop) (h : ∀ i, ∃ x, Q (d i) x) :
    ∃ f : ℕ → α, (∀ i, f (i + N) = f i) ∧ ∀ i, Q (d i) (f i) := by
  choose g hg using h
  refine ⟨fun i => g (i % N), fun i => by simp, fun i => ?_⟩
  have := hg (i % N)
  rwa [per_mod hd] at this

section Lam

open HalfStar

theorem lam_vert {K : SimplicialComplex ℝ 𝔼} [Fintype K.vertices] [DecidableEq K.vertices] {σ : Finset 𝔼} (hσ : σ ∈ K.faces) {v y : 𝔼} (hv : v ∈ σ) (hy : y ∈ σ) :
    lam K v y = if y = v then 1 else 0 := by
  rw [← simplexCoord_eq_lam hσ (subset_convexHull ℝ _ hv) ⟨y, hy⟩, coord_vert _ _ hv]

/-- **Coordinates of a sector point near an edge.** -/
theorem lamq_of {K : SimplicialComplex ℝ 𝔼} [Fintype K.vertices] [DecidableEq K.vertices]
    {σ : Finset 𝔼} (hσ : σ ∈ K.faces) {w u b y : 𝔼} (hw : w ∈ σ) (hu : u ∈ σ)
    (hwu : w ≠ u) (hb : b ∈ convexHull ℝ ((σ.erase w : Finset 𝔼) : Set 𝔼))
    (hb34 : 3 / 4 ≤ lam K b u) (hb1 : lam K b u < 1) (hy : y ∈ segment ℝ b u) (hyu : y ≠ u) :
    lam K (AffineMap.lineMap w y (1 / 2 : ℝ)) u < 1 / 2 ∧
      7 / 8 ≤ lam K (AffineMap.lineMap w y (1 / 2 : ℝ)) w +
        lam K (AffineMap.lineMap w y (1 / 2 : ℝ)) u := by
  classical
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨σ', hσ', rfl⟩ := hy
  have hσ1 : σ' < 1 := lt_of_le_of_ne hσ'.2 fun h => hyu (by rw [h, AffineMap.lineMap_apply_one])
  have hbσ : b ∈ convexHull ℝ (σ : Set 𝔼) := convexHull_mono (by simp) hb
  have heq : AffineMap.lineMap w (AffineMap.lineMap b u σ') (1 / 2 : ℝ) =
      (1 / 2 : ℝ) • w + ((1 - σ') / 2) • b + (σ' / 2) • u := by
    simp only [AffineMap.lineMap_apply_module]; module
  have hw' := subset_convexHull ℝ (σ : Set 𝔼) hw
  have hu' := subset_convexHull ℝ (σ : Set 𝔼) hu
  have hs : (1 / 2 : ℝ) + (1 - σ') / 2 + σ' / 2 = 1 := by ring
  obtain ⟨hlu, -⟩ := lam_comb hσ hw' hbσ hu' (by norm_num) (by linarith) (by linarith [hσ'.1]) hs hu
  obtain ⟨hlw, -⟩ := lam_comb hσ hw' hbσ hu' (by norm_num) (by linarith) (by linarith [hσ'.1]) hs hw
  have hbw : lam K b w = 0 := lam_eq_zero_of_notMem (K.down_closed hσ (Finset.erase_subset _ _)
    ⟨u, Finset.mem_erase.2 ⟨hwu.symm, hu⟩⟩) hb (Finset.notMem_erase w σ)
  rw [heq, hlu, hlw, lam_vert hσ hw hu, lam_vert hσ hu hu, lam_vert hσ hw hw, lam_vert hσ hu hw,
    hbw, ite_eq_right hwu.symm, ite_eq_left rfl, ite_eq_right hwu, ite_eq_left rfl]
  constructor <;> nlinarith [hσ'.1]

end Lam

/-- **Bridge triangles meet a subspace only at the midpoint.** -/
theorem br_avoid {Q : AffineSubspace ℝ 𝔼} {w u b y p : 𝔼}
    (hq : AffineMap.lineMap w b (1 / 2 : ℝ) ∉ Q ⊔ affineSpan ℝ {AffineMap.lineMap w u (1 / 2 : ℝ)})
    (hp : p ∉ Q ⊔ affineSpan ℝ {AffineMap.lineMap w u (1 / 2 : ℝ),
      AffineMap.lineMap w b (1 / 2 : ℝ)})
    (hy : y ∈ segment ℝ b u) {x : 𝔼}
    (hx : x ∈ convexHull ℝ ({AffineMap.lineMap w u (1 / 2 : ℝ),
      AffineMap.lineMap w y (1 / 2 : ℝ), p} : Set 𝔼)) (hxQ : x ∈ Q) :
    x = AffineMap.lineMap w u (1 / 2 : ℝ) := by
  refine tri_avoid hq hp ?_ hxQ
  refine convexHull_min ?_ (convex_convexHull ℝ _) hx
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · rw [segment_eq_image_lineMap] at hy
    obtain ⟨σ', hσ', rfl⟩ := hy
    have : AffineMap.lineMap w (AffineMap.lineMap b u σ') (1 / 2 : ℝ) =
        AffineMap.lineMap (AffineMap.lineMap w b (1 / 2 : ℝ))
          (AffineMap.lineMap w u (1 / 2 : ℝ)) σ' := by
      simp only [AffineMap.lineMap_apply_module]; module
    rw [this]
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hσ'
  · exact subset_convexHull ℝ _ (by simp)

/-- **Disjoint spokes.** -/
theorem disj_of {𝓡 : Set (AffineSubspace ℝ 𝔼)} {w u₁ u₂ a b : 𝔼} (hu : u₁ ≠ u₂)
    (hu₁Q : ∃ Q ∈ 𝓡, u₁ ∈ Q) (hu₂Q : ∃ Q ∈ 𝓡, u₂ ∈ Q)
    (hga : ∀ x ∈ segment ℝ u₁ a, x ≠ u₁ → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
      AffineMap.lineMap w x s ∉ Q)
    (hgb : ∀ x ∈ segment ℝ b u₂, x ≠ u₂ → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
      AffineMap.lineMap w x s ∉ Q)
    (hb : b ∉ affineSpan ℝ {u₁, a, u₂, w}) :
    Disjoint (segment ℝ u₁ a) (segment ℝ b u₂) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  by_cases hx1 : x = u₁
  · subst hx1
    obtain ⟨Q, hQ, hxQ⟩ := hu₁Q
    exact hgb x hxb hu 1 ⟨one_pos, le_rfl⟩ Q hQ (by rwa [AffineMap.lineMap_apply_one])
  by_cases hx2 : x = u₂
  · subst hx2
    obtain ⟨Q, hQ, hxQ⟩ := hu₂Q
    exact hga x hxa hx1 1 ⟨one_pos, le_rfl⟩ Q hQ (by rwa [AffineMap.lineMap_apply_one])
  set A := affineSpan ℝ ({u₁, a, u₂, w} : Set 𝔼)
  have hxA : x ∈ A := by
    rw [segment_eq_image_lineMap] at hxa
    obtain ⟨σ, -, rfl⟩ := hxa
    exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ (by simp))
      (subset_affineSpan ℝ _ (by simp))
  rw [segment_symm, segment_eq_image_lineMap] at hxb
  obtain ⟨σ, -, rfl⟩ := hxb
  have hσ : σ ≠ 0 := fun h => hx2 (by rw [h, AffineMap.lineMap_apply_zero])
  exact hb (mem_of_lineMap_mem (subset_affineSpan ℝ _ (by simp)) hxA hσ)

/-- **The middle points of the bridges.** -/
theorem exists_mid {m : ℕ} (hm : 5 ≤ m) {K : SimplicialComplex ℝ 𝔼} [Fintype K.vertices]
    [DecidableEq K.vertices] {ρ : Finset 𝔼} (hρ : ρ ∈ K.faces) (hcard : m + 1 ≤ ρ.card)
    {v w : 𝔼} (hv : v ∈ ρ) (hw : w ∈ ρ) (hvw : v ≠ w) {𝓐 : Set (AffineSubspace ℝ 𝔼)}
    (h𝓐 : 𝓐.Finite) (hdim : ∀ A ∈ 𝓐, finrank ℝ A.direction < m) :
    ∃ p ∈ convexHull ℝ (ρ : Set 𝔼), HalfStar.lam K p v < 1 / 2 ∧ HalfStar.lam K p w < 1 / 2 ∧
      7 / 8 ≤ HalfStar.lam K p v + HalfStar.lam K p w ∧ ∀ A ∈ 𝓐, p ∉ A := by
  classical
  set hs := K.indep hρ
  have hne : ρ.Nonempty := ⟨w, hw⟩
  obtain ⟨c, hc, hcc⟩ := centroid_coord hs hne
  have hcard' : (m + 1 : ℝ) ≤ ρ.card := by exact_mod_cast hcard
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < 1 / (ρ.card : ℝ) := by positivity
  have hk' : 1 / (ρ.card : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  set mm := AffineMap.lineMap v w (1 / 2 : ℝ)
  set x₀ := AffineMap.lineMap mm c (1 / 8 : ℝ)
  have hmm : mm ∈ affineSpan ℝ (ρ : Set 𝔼) :=
    AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ hv) (subset_affineSpan ℝ _ hw)
  have hx₀ : x₀ ∈ affineSpan ℝ (ρ : Set 𝔼) := AffineMap.lineMap_mem _ hmm hc
  have hx₀c : ∀ j, simplexCoord hs j x₀ = simplexCoord hs j mm +
      1 / 8 * (1 / ρ.card - simplexCoord hs j mm) := fun j => by
    rw [simplexCoord_lineMap, hcc]
  have hmc : ∀ j, simplexCoord hs j mm = (if (j : 𝔼) = v then 1 else 0) +
      1 / 2 * ((if (j : 𝔼) = w then 1 else 0) - (if (j : 𝔼) = v then 1 else 0)) := fun j =>
    coord_lineMap hs j hv hw _
  have hmv : simplexCoord hs ⟨v, hv⟩ mm = 1 / 2 := by
    rw [hmc]; simp [hvw]; norm_num
  have hmw : simplexCoord hs ⟨w, hw⟩ mm = 1 / 2 := by
    rw [hmc]; simp [hvw.symm]
  have hm0 : ∀ j, 0 ≤ simplexCoord hs j mm := fun j => by
    rw [hmc]; split_ifs <;> norm_num
  set cv := simplexCoord hs ⟨v, hv⟩
  set cw := simplexCoord hs ⟨w, hw⟩
  set h2 := ContinuousAffineMap.const ℝ 𝔼 (1 / 2 : ℝ)
  obtain ⟨p, hp, hppos, hpg, hpA⟩ := exists_gen hs hx₀ (fun j => by
      rw [hx₀c]; nlinarith [hm0 j])
    ![h2 - cv, h2 - cw, cv + cw - ContinuousAffineMap.const ℝ 𝔼 (7 / 8 : ℝ)]
    (fun k => by
      fin_cases k
      · change 0 < 1 / 2 - cv x₀; simp only [cv]; rw [hx₀c, hmv]; linarith
      · change 0 < 1 / 2 - cw x₀; simp only [cw]; rw [hx₀c, hmw]; linarith
      · change 0 < cv x₀ + cw x₀ - 7 / 8; simp only [cv, cw]; rw [hx₀c, hx₀c, hmv, hmw]
        linarith) 𝓐 h𝓐 hne (fun A hA => by have := hdim A hA; omega)
  have hpc : p ∈ convexHull ℝ (ρ : Set 𝔼) :=
    (mem_convexHull_iff_simplexCoord hs).2 ⟨hp, fun j => (hppos j).le⟩
  have h0 := hpg 0
  have h1 := hpg 1
  have h2' := hpg 2
  change 0 < 1 / 2 - cv p at h0
  change 0 < 1 / 2 - cw p at h1
  change 0 < cv p + cw p - 7 / 8 at h2'
  have ev : cv p = HalfStar.lam K p v := HalfStar.simplexCoord_eq_lam hρ hpc ⟨v, hv⟩
  have ew : cw p = HalfStar.lam K p w := HalfStar.simplexCoord_eq_lam hρ hpc ⟨w, hw⟩
  exact ⟨p, hpc, by linarith, by linarith, by linarith, hpA⟩

open SectorPath in
/-- **Common breakpoints** of finitely many link paths. -/
theorem exists_breaks {N : ℕ} (γ : ℕ → ℝ → 𝔼) (𝓕 : ℕ → Set (Finset 𝔼))
    (h𝓕 : ∀ j, (𝓕 j).Finite) (hPL : ∀ j < N, TauCeti.IsPiecewiseAffineOn (γ j) (Icc 0 1))
    (hcov : ∀ j < N, MapsTo (γ j) (Icc 0 1) (⋃ τ ∈ 𝓕 j, convexHull ℝ (τ : Set 𝔼))) :
    ∃ (R : ℕ) (t : ℕ → ℝ), 2 ≤ R ∧ StrictMonoOn t (Iic (R + 1)) ∧ t 0 = 0 ∧ t (R + 1) = 1 ∧
      t 1 ≤ 1 / 2 ∧ 3 / 4 ≤ t R ∧ ∀ j < N, ∀ r ≤ R,
        (∃ A : ℝ →ᴬ[ℝ] 𝔼, EqOn (γ j) A (Icc (t r) (t (r + 1)))) ∧
        ∃ τ ∈ 𝓕 j, γ j '' Icc (t r) (t (r + 1)) ⊆ convexHull ℝ (τ : Set 𝔼) := by
  classical
  have hex : ∀ j, ∃ T : Finset ℝ, j < N → (T : Set ℝ) ⊆ Icc 0 1 ∧ ∀ T' : Finset ℝ, T ⊆ T' →
      (T' : Set ℝ) ⊆ Icc 0 1 → ∀ a b, Consec T' a b →
        (∃ A : ℝ →ᴬ[ℝ] 𝔼, EqOn (γ j) A (Icc a b)) ∧
        ∃ τ ∈ 𝓕 j, MapsTo (γ j) (Icc a b) (convexHull ℝ (τ : Set 𝔼)) := fun j => by
    by_cases hj : j < N
    · have : Finite (𝓕 j) := (h𝓕 j).to_subtype
      obtain ⟨T, -, -, hT, h⟩ := exists_breakpoints zero_le_one (hPL j hj)
        (fun τ : 𝓕 j => convexHull ℝ ((τ : Finset 𝔼) : Set 𝔼))
        (fun _ => convex_convexHull ℝ _)
        (fun τ => ((τ : Finset 𝔼).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
        (fun x hx => by
          obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (hcov j hj hx)
          exact mem_iUnion.2 ⟨⟨τ, hτ⟩, hxτ⟩)
      refine ⟨T, fun _ => ⟨hT, fun T' h1 h2 a b hab => ?_⟩⟩
      obtain ⟨hA, τ, hτ⟩ := h T' h1 h2 a b hab
      exact ⟨hA, τ.1, τ.2, hτ⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose T hT using hex
  set T₀ : Finset ℝ := {0, 1 / 2, 3 / 4, 1} ∪ (Finset.range N).biUnion T
  have hT₀ : (T₀ : Set ℝ) ⊆ Icc 0 1 := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
      exact ((hT j (Finset.mem_range.1 hj)).1) hxj
  have hsub : ∀ j < N, T j ⊆ T₀ := fun j hj =>
    (Finset.subset_biUnion_of_mem T (Finset.mem_range.2 hj)).trans Finset.subset_union_right
  have h4 : ({0, 1 / 2, 3 / 4, 1} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_pair (by norm_num)]
  have hcard : 4 ≤ T₀.card := h4 ▸ Finset.card_le_card Finset.subset_union_left
  have hmem : ∀ x ∈ ({0, 1 / 2, 3 / 4, 1} : Finset ℝ), x ∈ T₀ := fun x hx =>
    Finset.mem_union_left _ hx
  set e := T₀.orderEmbOfFin rfl
  set t : ℕ → ℝ := fun r => if h : r < T₀.card then e ⟨r, h⟩ else 1
  have ht : ∀ r (h : r < T₀.card), t r = e ⟨r, h⟩ := fun r h => by simp [t, h]
  set R := T₀.card - 2
  have he0 : e ⟨0, by omega⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (Finset.min'_le _ _ (hmem 0 (by simp)))
      (Finset.le_min' _ _ _ fun x hx => (hT₀ hx).1)
  have he1 : e ⟨T₀.card - 1, by omega⟩ = 1 := by
    rw [Finset.orderEmbOfFin_last rfl (by omega)]
    exact le_antisymm (Finset.max'_le _ _ _ fun x hx => (hT₀ hx).2)
      (Finset.le_max' _ _ (hmem 1 (by simp)))
  have hrange : ∀ x ∈ T₀, ∃ k : Fin T₀.card, e k = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine ⟨R, t, by omega, fun r hr r' hr' hlt => ?_, ?_, ?_, ?_, ?_, fun j hj r hr => ?_⟩
  · simp only [mem_Iic] at hr hr'
    rw [ht r (by omega), ht r' (by omega)]
    exact e.strictMono (by rw [Fin.lt_def]; exact hlt)
  · rw [ht 0 (by omega)]; exact he0
  · rw [ht _ (by omega)]; convert he1 using 3; omega
  · obtain ⟨k, hk⟩ := hrange (1 / 2) (hmem _ (by simp))
    have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by rw [h, he0] at hk; norm_num at hk
    rw [ht 1 (by omega), ← hk]
    refine e.monotone ?_
    rw [Fin.le_def]
    have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    simp only; omega
  · obtain ⟨k, hk⟩ := hrange (3 / 4) (hmem _ (by simp))
    have hk1 : k ≠ ⟨T₀.card - 1, by omega⟩ := fun h => by rw [h, he1] at hk; norm_num at hk
    rw [ht R (by omega), ← hk]
    refine e.monotone ?_
    rw [Fin.le_def]
    have : k.val ≠ T₀.card - 1 := fun h => hk1 (Fin.ext h)
    have := k.2
    simp only; omega
  · have hc := consec_orderEmbOfFin T₀ (k := r) (by omega)
    rw [← ht r (by omega), ← ht (r + 1) (by omega)] at hc
    obtain ⟨hA, τ, hτ, hmaps⟩ := (hT j hj).2 T₀ (hsub j hj) hT₀ _ _ hc
    exact ⟨hA, τ, hτ, hmaps.image_subset⟩

/-- The properties of a spoke, in global coordinates. -/
structure SpokeP (K : SimplicialComplex ℝ 𝔼) [Fintype K.vertices] [DecidableEq K.vertices]
    (𝓡 𝓑 : Set (AffineSubspace ℝ 𝔼)) (ρ : Finset 𝔼) (w u a : 𝔼) : Prop where
  mem : a ∈ convexHull ℝ ((ρ.erase w : Finset 𝔼) : Set 𝔼)
  ge : 3 / 4 ≤ HalfStar.lam K a u
  lt : HalfStar.lam K a u < 1
  ne : a ≠ u
  good : ∀ x ∈ segment ℝ u a, x ≠ u → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡, AffineMap.lineMap w x s ∉ Q
  qav : ∀ Q ∈ 𝓡, AffineMap.lineMap w a (1 / 2 : ℝ) ∉
    Q ⊔ affineSpan ℝ {AffineMap.lineMap w u (1 / 2 : ℝ)}
  av : ∀ A ∈ 𝓑, w ∈ A → a ∉ A

theorem exists_spokeP {m : ℕ} (hm : 2 ≤ m) {K : SimplicialComplex ℝ 𝔼} [Fintype K.vertices]
    [DecidableEq K.vertices] {ρ : Finset 𝔼} (hρ : ρ ∈ K.faces) (hcard : m + 1 ≤ ρ.card)
    {w u : 𝔼} (hw : w ∈ ρ) (hu : u ∈ ρ) (huw : u ≠ w)
    {𝓡 : Set (AffineSubspace ℝ 𝔼)} (h𝓡 : 𝓡.Finite) (h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 3 ≤ m)
    {𝓑 : Set (AffineSubspace ℝ 𝔼)} (h𝓑 : 𝓑.Finite) (h𝓑d : ∀ A ∈ 𝓑, finrank ℝ A.direction < m) :
    ∃ a, SpokeP K 𝓡 𝓑 ρ w u a := by
  obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := exists_spoke hm hρ hcard hw hu huw h𝓡 h𝓡d h𝓑 h𝓑d
  have hac : a ∈ convexHull ℝ (ρ : Set 𝔼) := convexHull_mono (by simp) ha
  rw [HalfStar.simplexCoord_eq_lam hρ hac ⟨u, hu⟩] at h1 h2
  have hne : a ≠ u := by
    rintro rfl
    have h2' : HalfStar.lam K a a < 1 := h2
    rw [lam_vert hρ hu hu, ite_eq_left rfl] at h2'
    exact lt_irrefl _ h2'
  exact ⟨a, ha, h1, h2, hne, h3, h4, h5⟩

theorem Poly.mod_eq {K : SimplicialComplex ℝ 𝔼} {N : ℕ} {W : ℕ → 𝔼} {Ξ : Set 𝔼}
    (hP : Poly K N W Ξ) {a b : ℕ} (h : W a = W b) : a % N = b % N := by
  have hN := hP.N4
  have ha := hP.W_mod a 0
  have hb := hP.W_mod b 0
  simp only [add_zero] at ha hb
  have h' : W (a % N) = W (b % N) := by rw [ha, hb, h]
  have hla := Nat.mod_lt a (show 0 < N by omega)
  have hlb := Nat.mod_lt b (show 0 < N by omega)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hP.ne (a % N) (b % N - a % N) (by omega) (by omega)
      (by rw [show a % N + (b % N - a % N) = b % N by omega]; exact h'.symm)
  · exact hP.ne (b % N) (a % N - b % N) (by omega) (by omega)
      (by rw [show b % N + (a % N - b % N) = a % N by omega]; exact h')

open HalfStar in
/-- **The core construction.** -/
theorem exists_core {m N : ℕ} (hm : 5 ≤ m) {M C Ξ X : Set 𝔼} (hM : IsPLManifold m M)
    {K : SimplicialComplex ℝ 𝔼} [Fintype K.vertices] [DecidableEq K.vertices]
    (hK : Triangulates K (M ∩ C)) (hC : ∀ x ∈ Ξ, C ∈ 𝓝 x) (hΞM : Ξ ⊆ M)
    (hint : ∀ x ∈ Ξ, IsPLInteriorPoint m M x) (hΞX : Ξ ⊆ X)
    {𝓡 : Set (AffineSubspace ℝ 𝔼)} (h𝓡 : 𝓡.Finite) (h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 3 ≤ m)
    (hcov : ∀ y ∈ M, y ∈ X → ∃ Q ∈ 𝓡, y ∈ Q) {W : ℕ → 𝔼} (hP : Poly K N W Ξ)
    {θ : ℕ → ℝ} (hmono : ∀ i < N, θ i < θ (i + 1)) (hθ0 : θ 0 = 0) (hθN : θ N = 8)
    {u : (Fin 2 → ℝ) → 𝔼}
    (hbot : ∀ i < N, ∀ τ ∈ Icc (θ i) (θ (i + 1)), u (Perimeter.P τ) =
      AffineMap.lineMap (W i) (W (i + 1)) ((τ - θ i) / (θ (i + 1) - θ i))) :
    ∃ A : (Fin 2 → ℝ) × ℝ → 𝔼,
      TauCeti.IsPiecewiseAffineOn A (CubeBd 2 ×ˢ Icc 0 1) ∧ InjOn A (CubeBd 2 ×ˢ Icc 0 1) ∧
      (∀ x ∈ CubeBd 2, A (x, 0) = u x) ∧ MapsTo A (CubeBd 2 ×ˢ Icc 0 1) K.space ∧
      A '' (CubeBd 2 ×ˢ Icc 0 1) ∩ X ⊆ u '' CubeBd 2 := by
  classical
  have hN := hP.N4
  have hWΞ : ∀ j, W j ∈ Ξ := fun j => hP.seg j (left_mem_segment ℝ _ _)
  have hWQ : ∀ j, ∃ Q ∈ 𝓡, W j ∈ Q := fun j => hcov _ (hΞM (hWΞ j)) (hΞX (hWΞ j))
  have hspace : ∀ {y}, y ∈ K.space → y ∈ M := fun hy => by rw [hK.2] at hy; exact hy.1
  have hWsucc : ∀ j, W (j + (N - 1) + 1) = W j := fun j => by
    rw [show j + (N - 1) + 1 = j + N by omega, hP.per]
  have hne1 : ∀ j, W (j + 1) ≠ W j := fun j => hP.ne j 1 one_pos (by omega)
  -- faces
  obtain ⟨ρ, hρ⟩ := exists_faces hM hK hC hΞM hP
  -- spokes from `W (i + 1)` towards `W i`
  obtain ⟨aA, hAper, hA⟩ := periodic_choice (fun i => (ρ i, W (i + 1), W i))
    (fun i => by rw [(hρ i).2.2.2.2, add_right_comm, hP.per, hP.per])
    (fun d a => SpokeP K 𝓡 ∅ d.1 d.2.1 d.2.2 a)
    (fun i => exists_spokeP (by omega) (hρ i).1 (hρ i).2.2.2.1 (hρ i).2.2.1 (hρ i).2.1
      (hne1 i).symm h𝓡 h𝓡d finite_empty (fun _ h => absurd h (notMem_empty _)))
  replace hA : ∀ i, SpokeP K 𝓡 ∅ (ρ i) (W (i + 1)) (W i) (aA i) := hA
  -- spokes from `W i` towards `W (i + 1)`
  set Bsp : ℕ → AffineSubspace ℝ 𝔼 := fun i =>
    affineSpan ℝ {W (i + (N - 1)), aA (i + (N - 1)), W (i + 1), W i}
  have hBsp : ∀ i, Bsp (i + N) = Bsp i := fun i => by
    simp only [Bsp]
    rw [show i + N + (N - 1) = i + (N - 1) + N by omega, hP.per, hAper, add_right_comm, hP.per,
      hP.per]
  obtain ⟨bB, hBper, hB⟩ := periodic_choice (fun i => (ρ i, W i, W (i + 1), Bsp i))
    (fun i => by rw [(hρ i).2.2.2.2, add_right_comm, hP.per, hP.per, hBsp])
    (fun d b => SpokeP K 𝓡 {d.2.2.2} d.1 d.2.1 d.2.2.1 b)
    (fun i => exists_spokeP (by omega) (hρ i).1 (hρ i).2.2.2.1 (hρ i).2.1 (hρ i).2.2.1
      (hne1 i) h𝓡 h𝓡d (finite_singleton _) (fun A hA => by
        rw [mem_singleton_iff.1 hA]; dsimp only [Bsp]; have := finrank_span4_le (W (i + (N - 1)))
          (aA (i + (N - 1))) (W (i + 1)) (W i); omega))
  replace hB : ∀ i, SpokeP K 𝓡 {Bsp i} (ρ i) (W i) (W (i + 1)) (bB i) := hB
  -- sector paths
  have hW2 : ∀ j, W (j + 1) ≠ W (j + (N - 1)) := fun j => by
    have := hP.ne (j + (N - 1)) 2 (by norm_num) (by omega)
    rwa [show j + (N - 1) + 2 = j + 1 + N by omega, hP.per] at this
  obtain ⟨γ, hγper, hγ⟩ := periodic_choice
    (fun j => (W j, W (j + (N - 1)), W (j + 1), aA (j + (N - 1)), bB j))
    (fun j => by
      rw [hP.per, show j + N + (N - 1) = j + (N - 1) + N by omega, hP.per, hAper,
        add_right_comm, hP.per, hBper])
    (fun d γ => TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = d.2.1 ∧
      γ 1 = d.2.2.1 ∧ MapsTo γ (Icc 0 1) (faceLink K {d.1}).space ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
        AffineMap.lineMap d.1 (γ τ) s ∉ Q) ∧
      MapsTo γ (Icc 0 (1 / 2)) (segment ℝ d.2.1 d.2.2.2.1) ∧
      MapsTo γ (Icc (3 / 4) 1) (segment ℝ d.2.2.2.2 d.2.2.1))
    (fun j => by
      have hAj := hA (j + (N - 1))
      rw [hWsucc] at hAj
      have hwa := (hρ (j + (N - 1))).2.2.1
      rw [hWsucc] at hwa
      have hu₁w : W (j + (N - 1)) ≠ W j := by
        have := hne1 (j + (N - 1)); rw [hWsucc] at this; exact this.symm
      have hgb : ∀ x ∈ segment ℝ (bB j) (W (j + 1)), x ≠ W (j + 1) → ∀ s ∈ Ioc (0 : ℝ) 1,
          ∀ Q ∈ 𝓡, AffineMap.lineMap (W j) x s ∉ Q := fun x hx =>
        (hB j).good x (by rwa [segment_symm])
      exact exists_sector hm hK (hP.vert j) (hC _ (hWΞ j)) (hΞM (hWΞ j)) (hint _ (hWΞ j)) h𝓡
        h𝓡d (hWQ _) (hWQ _) (hρ _).1 hwa (hρ _).2.1 hu₁w (hρ j).1 (hρ j).2.1 (hρ j).2.2.1
        (hne1 j) hAj.mem hAj.ne (hB j).mem (hB j).ne hAj.good hgb
        (disj_of (hW2 j).symm (hWQ _) (hWQ _) hAj.good hgb
          ((hB j).av _ rfl (subset_affineSpan ℝ _ (by simp)))))
  replace hγ : ∀ j, TauCeti.IsPiecewiseAffineOn (γ j) (Icc 0 1) ∧ InjOn (γ j) (Icc 0 1) ∧
      γ j 0 = W (j + (N - 1)) ∧ γ j 1 = W (j + 1) ∧
      MapsTo (γ j) (Icc 0 1) (faceLink K {W j}).space ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ∈ 𝓡,
        AffineMap.lineMap (W j) (γ j τ) s ∉ Q) ∧
      MapsTo (γ j) (Icc 0 (1 / 2)) (segment ℝ (W (j + (N - 1))) (aA (j + (N - 1)))) ∧
      MapsTo (γ j) (Icc (3 / 4) 1) (segment ℝ (bB j) (W (j + 1))) := hγ
  -- breakpoints
  obtain ⟨R, t, hR, htmono, ht0, ht1, ht12, ht34, hbrk⟩ := exists_breaks γ
    (fun j => (faceLink K {W j}).faces) (fun j => finite_faces_faceLink hK.1 _)
    (fun j _ => (hγ j).1) (fun j _ x hx => by
      obtain ⟨τ, hτ, hxτ⟩ := SimplicialComplex.mem_space_iff.1 ((hγ j).2.2.2.2.1 hx)
      exact mem_iUnion₂.2 ⟨τ, hτ, hxτ⟩)
  have hsec : ∀ j, Sector.Hyp K (W j) (γ j) t R := fun j => by
    have h := fun r hr => hbrk (j % N) (Nat.mod_lt _ (by omega)) r hr
    simp only [per_mod hγper, per_mod hP.per] at h
    exact ⟨htmono, ht0, ht1, (hγ j).2.1, fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  have htR1 : t R < 1 := ht1 ▸ (hsec 0).t_mono (lt_add_one R) le_rfl
  have ht10 : 0 < t 1 := ht0 ▸ (hsec 0).t_mono one_pos (by omega)
  have htRI : t R ∈ Icc (0 : ℝ) 1 := (hsec 0).t_mem (by omega)
  have ht1I : t 1 ∈ Icc (0 : ℝ) 1 := (hsec 0).t_mem (by omega)
  have hyR : ∀ i, γ i (t R) ∈ segment ℝ (bB i) (W (i + 1)) := fun i =>
    (hγ i).2.2.2.2.2.2.2 ⟨ht34, htR1.le⟩
  have hy1 : ∀ i, γ (i + 1) (t 1) ∈ segment ℝ (W i) (aA i) := fun i => by
    have := (hγ (i + 1)).2.2.2.2.2.2.1 ⟨ht10.le, ht12⟩
    rwa [show i + 1 + (N - 1) = i + N by omega, hP.per, hAper] at this
  have hyRne : ∀ i, γ i (t R) ≠ W (i + 1) := fun i h => by
    have := (hγ i).2.1 htRI ⟨zero_le_one, le_rfl⟩ (h.trans (hγ i).2.2.2.1.symm)
    linarith
  have hy1ne : ∀ i, γ (i + 1) (t 1) ≠ W i := fun i h => by
    have h0 := (hγ (i + 1)).2.2.1
    rw [show i + 1 + (N - 1) = i + N by omega, hP.per] at h0
    have := (hγ (i + 1)).2.1 ht1I ⟨le_rfl, zero_le_one⟩ (h.trans h0.symm)
    linarith
  have hconv : ∀ i, segment ℝ (bB i) (W (i + 1)) ⊆ convexHull ℝ (ρ i : Set 𝔼) := fun i =>
    (convex_convexHull ℝ _).segment_subset (convexHull_mono (by simp) (hB i).mem)
      (subset_convexHull ℝ _ (hρ i).2.2.1)
  have hconv' : ∀ i, segment ℝ (W i) (aA i) ⊆ convexHull ℝ (ρ i : Set 𝔼) := fun i =>
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (hρ i).2.1)
      (convexHull_mono (by simp) (hA i).mem)
  set H : ℕ → ℕ → 𝔼 := fun j r => AffineMap.lineMap (W j) (γ j (t r)) (1 / 2 : ℝ)
  have hHR : ∀ i, H i R ∈ convexHull ℝ (ρ i : Set 𝔼) := fun i =>
    (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (hρ i).2.1) (hconv i (hyR i))
      half_mem
  have hH1 : ∀ i, H (i + 1) 1 ∈ convexHull ℝ (ρ i : Set 𝔼) := fun i =>
    (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (hρ i).2.2.1) (hconv' i (hy1 i))
      half_mem
  have hmρ : ∀ i, AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ) ∈
      convexHull ℝ (ρ i : Set 𝔼) := fun i =>
    (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (hρ i).2.1)
      (subset_convexHull ℝ _ (hρ i).2.2.1) half_mem
  -- the middle points of the bridges
  set 𝓐 : ℕ → Set (AffineSubspace ℝ 𝔼) := fun i =>
    ((fun Q => Q ⊔ affineSpan ℝ {AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ),
        AffineMap.lineMap (W i) (bB i) (1 / 2 : ℝ)}) '' 𝓡 ∪
      (fun Q => Q ⊔ affineSpan ℝ {AffineMap.lineMap (W (i + 1)) (W i) (1 / 2 : ℝ),
        AffineMap.lineMap (W (i + 1)) (aA i) (1 / 2 : ℝ)}) '' 𝓡) ∪
      {affineSpan ℝ {AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ), H i R, H (i + 1) 1}}
  have hp : ∀ i, ∃ p ∈ convexHull ℝ (ρ i : Set 𝔼), lam K p (W i) < 1 / 2 ∧
      lam K p (W (i + 1)) < 1 / 2 ∧ 7 / 8 ≤ lam K p (W i) + lam K p (W (i + 1)) ∧
      ∀ A ∈ 𝓐 i, p ∉ A := fun i =>
    exists_mid hm (hρ i).1 (hρ i).2.2.2.1 (hρ i).2.1 (hρ i).2.2.1 (hne1 i).symm
      (((h𝓡.image _).union (h𝓡.image _)).union (finite_singleton _)) fun A hA => by
        rcases hA with (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) | hA
        · dsimp only; have := finrank_sup_pair_le Q (AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ))
            (AffineMap.lineMap (W i) (bB i) (1 / 2 : ℝ)); have := h𝓡d Q hQ; omega
        · dsimp only; have := finrank_sup_pair_le Q (AffineMap.lineMap (W (i + 1)) (W i) (1 / 2 : ℝ))
            (AffineMap.lineMap (W (i + 1)) (aA i) (1 / 2 : ℝ)); have := h𝓡d Q hQ; omega
        · rw [mem_singleton_iff.1 hA]
          have := finrank_span3_le (AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ)) (H i R)
            (H (i + 1) 1)
          omega
  choose p hpρ hpl1 hpl2 hpl3 hpA using hp
  set D : Blocks 𝔼 := ⟨N, R, θ, W, H, p⟩
  have G : Geo K D γ t ρ X :=
    { N3 := show 3 ≤ N by omega
      Wper := hP.per
      Wne := hP.ne
      Wshift := hP.shift
      γcongr := fun a b h => by rw [← per_mod hγper a, ← per_mod hγper b, hP.mod_eq h]
      Hdef := fun j r => rfl
      sec := hsec
      γ0 := fun j => (hγ j).2.2.1
      γ1 := fun j => (hγ j).2.2.2.1
      good := fun j τ hτ s hs hX => by
        have hy : AffineMap.lineMap (W j) (γ j τ) s ∈ K.space :=
          cone_mem_space ((hγ j).2.2.2.2.1 (Set.Ioo_subset_Icc_self hτ))
            (Set.Ioc_subset_Icc_self hs)
        obtain ⟨Q, hQ, hyQ⟩ := hcov _ (hspace hy) hX
        exact (hγ j).2.2.2.2.2.1 τ hτ s hs Q hQ hyQ
      WX := fun j => hΞX (hWΞ j)
      ρK := fun i => (hρ i).1
      ρW := fun i => ⟨(hρ i).2.1, (hρ i).2.2.1⟩
      ρpts := fun i => ⟨hmρ i, hHR i, hpρ i, hH1 i⟩
      lamp := fun i => ⟨hpl1 i, hpl2 i, hpl3 i⟩
      lamq := fun i => lamq_of (hρ i).1 (hρ i).2.1 (hρ i).2.2.1 (hne1 i).symm (hB i).mem
        (hB i).ge (hB i).lt (hyR i) (hyRne i)
      lamq' := fun i => by
        obtain ⟨h1, h2⟩ := lamq_of (hρ i).1 (hρ i).2.2.1 (hρ i).2.1 (hne1 i) (hA i).mem
          (hA i).ge (hA i).lt (by rw [segment_symm]; exact hy1 i) (hy1ne i)
        exact ⟨h1, by linarith⟩
      pgen := fun i => hpA i _ (Or.inr rfl) }
  have hPar : D.Params := ⟨hR, hmono⟩
  refine G.annulus hPar hθ0 hθN hbot fun i y hy hyX => ?_
  have hsub : ∀ {a b c : 𝔼}, a ∈ convexHull ℝ (ρ i : Set 𝔼) → b ∈ convexHull ℝ (ρ i : Set 𝔼) →
      c ∈ convexHull ℝ (ρ i : Set 𝔼) →
      convexHull ℝ ({a, b, c} : Set 𝔼) ⊆ convexHull ℝ (ρ i : Set 𝔼) := fun ha hb hc =>
    convexHull_min (by
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) (convex_convexHull ℝ _)
  have hyρ : y ∈ convexHull ℝ (ρ i : Set 𝔼) := by
    rcases hy with hy | hy
    · exact hsub (hmρ i) (hHR i) (hpρ i) hy
    · exact hsub (hmρ i) (hpρ i) (hH1 i) hy
  obtain ⟨Q, hQ, hyQ⟩ := hcov y (hspace (K.convexHull_subset_space (hρ i).1 hyρ)) hyX
  rcases hy with hy | hy
  · exact br_avoid ((hB i).qav Q hQ) (hpA i _ (Or.inl (Or.inl ⟨Q, hQ, rfl⟩))) (hyR i) hy hyQ
  · have heq : D.m i = AffineMap.lineMap (W (i + 1)) (W i) (1 / 2 : ℝ) := by
      show AffineMap.lineMap (W i) (W (i + 1)) (1 / 2 : ℝ) = _
      simp only [AffineMap.lineMap_apply_module]; module
    have hy' : y ∈ convexHull ℝ ({AffineMap.lineMap (W (i + 1)) (W i) (1 / 2 : ℝ),
        AffineMap.lineMap (W (i + 1)) (γ (i + 1) (t 1)) (1 / 2 : ℝ), p i} : Set 𝔼) := by
      have : D.Br1 i = convexHull ℝ ({D.m i, D.p i, D.H (i + 1) 1} : Set 𝔼) := rfl
      rw [this, heq, Set.pair_comm (D.p i)] at hy
      exact hy
    rw [heq]
    exact br_avoid ((hA i).qav Q hQ) (hpA i _ (Or.inl (Or.inr ⟨Q, hQ, rfl⟩)))
      (by rw [segment_symm]; exact hy1 i) hy' hyQ

end PushOne

namespace LinearFrame

open PushOne

/-- **The push-off for loops** (`k = 1`). -/
theorem pushOffStmt_one : PushOffStmt 1 := by
  intro s m w M Ξ O hM hk hkw hΞp hΞdim hΞM hΞball hint hOdim u hu huinj huΞ
  classical
  have hm : 5 ≤ m := by omega
  obtain ⟨hγ, hinj, h8, hγΞ⟩ := loop_facts hu huinj huΞ
  obtain ⟨C, K, N, θ, hCball, hCnhds, hKtri, hN4, hθmono, hθ0, hθN, hlin, hvert, hedge⟩ :=
    exists_setup hM hΞM hΞball hΞp.isCompact hγ hinj h8 hγΞ
  obtain ⟨hP, hsucc⟩ := poly_of_setup hN4 hθmono hθ0 hθN hinj h8 hγΞ hlin hvert hedge
  let : Fintype K.vertices := (finite_vertices hKtri.1).fintype
  obtain ⟨n₁, P₁, hc₁, hd₁⟩ := hΞdim
  obtain ⟨n₂, P₂, hc₂, hd₂⟩ := hOdim
  set 𝓡 := range P₁ ∪ range P₂
  have h𝓡 : 𝓡.Finite := (finite_range _).union (finite_range _)
  have h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction + 3 ≤ m := by
    rintro Q (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := hd₁ i; omega
    · have := hd₂ i; omega
  have hcov : ∀ y ∈ M, y ∈ Ξ ∪ O → ∃ Q ∈ 𝓡, y ∈ Q := by
    rintro y hyM (hy | hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc₁ hy)
      exact ⟨P₁ i, Or.inl ⟨i, rfl⟩, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc₂ ⟨hy, hyM⟩)
      exact ⟨P₂ i, Or.inr ⟨i, rfl⟩, hi⟩
  have hmono : ∀ i < N, θ i < θ (i + 1) := fun i hi =>
    hθmono (show i ∈ Iic N by simp; omega) (show i + 1 ∈ Iic N by simp; omega) (by omega)
  set W : ℕ → Fin s → ℝ := fun j => (u ∘ Perimeter.P) (θ (j % N))
  have hbot : ∀ i < N, ∀ τ ∈ Icc (θ i) (θ (i + 1)), u (Perimeter.P τ) =
      AffineMap.lineMap (W i) (W (i + 1)) ((τ - θ i) / (θ (i + 1) - θ i)) := by
    intro i hi τ hτ
    change (u ∘ Perimeter.P) τ = AffineMap.lineMap ((u ∘ Perimeter.P) (θ (i % N)))
      ((u ∘ Perimeter.P) (θ ((i + 1) % N))) _
    rw [hsucc, Nat.mod_eq_of_lt hi]
    exact hlin i hi τ hτ
  obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := exists_core hm hM hKtri hCnhds hΞM hint
    subset_union_left h𝓡 h𝓡d hcov hP hmono hθ0 hθN hbot
  refine ⟨A, hA1, hA2, hA3, fun x hx => ?_, hA5⟩
  have := hA4 hx
  rw [hKtri.2] at this
  exact ⟨this.1, hCball this.2⟩

end LinearFrame

end TopComb.MW
