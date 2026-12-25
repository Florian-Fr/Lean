module

public import TopComb.EquivariantRetracts.LocallyConnected
public import TopComb.Index.Conn

/-!
# Extending maps into locally connected metric spaces

The theorem of Kuratowski and Dugundji (K. Borsuk, *Theory of Retracts*, p. 80; Theorem 1.2 of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 25).
Let `A` be a closed subset of a metrizable space `X` with `dim (X ∖ A) ≤ n`, and let `Y` be a
metrizable space that is locally `(n - 1)`-connected.

* `TopComb.IsLocallyConnBelow.exists_extension_neighborhood`: every map `A → Y` extends to a
  neighbourhood of `A`.
* `TopComb.IsLocallyConnBelow.exists_extension`: if `Y` is also `(n - 1)`-connected, then every map
  `A → Y` extends to `X`.

The target need not be compact, separable, complete or finite-dimensional. For `Y = A` the first
statement is `TopComb.IsLocallyConnBelow.exists_retraction`.

The proof chooses a partition of unity `ρ` of order at most `n + 1` on `X ∖ A`, whose members have
supports that are small compared with their distance `e i` from `A`, and for each index a point
`a i` of `A` at a distance less than `2 e i`. Points of `X ∖ A` are mapped by `ρ` to simplices with
the vertices `i`, and these to `Y` by the function of `TopComb.exists_simplexwise_map` with values
`f (a i)` at the vertices, which has small images on small simplices. For the global statement this
function is changed on the simplices on which it is not continuous
(`TopComb.exists_continuousOn_simplexFace`).
-/

@[expose] public section

open Set Topology Metric ContinuousMap TopologicalSpace

namespace TopComb

/-- Local `(n - 1)`-connectedness is invariant under homeomorphisms. -/
theorem IsLocallyConnBelow.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (hX : IsLocallyConnBelow n X) (e : X ≃ₜ Y) : IsLocallyConnBelow n Y := by
  intro y V hV
  obtain ⟨W, hWV, hW, h⟩ := hX (e.symm y) (e ⁻¹' V)
    (e.continuous.continuousAt.preimage_mem_nhds (by rwa [e.apply_symm_apply]))
  refine ⟨e.symm ⁻¹' W, fun z hz ↦ by simpa using hWV hz,
    e.symm.continuous.continuousAt.preimage_mem_nhds hW, fun k hk f ↦ ?_⟩
  have h1 := (h k hk ⟨fun s ↦ ⟨e.symm (f s), (f s).2⟩, by fun_prop⟩).comp_right
    (⟨fun p ↦ ⟨e p, p.2⟩, by fun_prop⟩ : C((e ⁻¹' V : Set X), V))
  convert h1 using 1
  ext s
  exact (e.apply_symm_apply _).symm

/-! ### Continuous maps on simplices of bounded dimension -/

/-- **Extension over all simplices of dimension at most `n`.** Let `Y` be `(n - 1)`-connected and
let `g` be a function on barycentric coordinates `ι → ℝ` with values in `Y`. There is a function
that is continuous on every simplex with at most `n + 1` vertices and agrees with `g` on every such
simplex on which `g` is continuous. -/
theorem exists_continuousOn_simplexFace {ι Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (hY : IsConnBelow n Y) (g : (ι → ℝ) → Y) :
    ∃ g' : (ι → ℝ) → Y, ∀ τ : Finset ι, τ.card ≤ n + 1 →
      ContinuousOn g' (simplexFace τ) ∧
        (ContinuousOn g (simplexFace τ) → EqOn g' g (simplexFace τ)) := by
  classical
  have : Nonempty Y := hY.1
  suffices h : ∀ k ≤ n, ∃ g' : (ι → ℝ) → Y, ∀ τ : Finset ι, τ.card ≤ k + 1 →
      ContinuousOn g' (simplexFace τ) ∧
        (ContinuousOn g (simplexFace τ) → EqOn g' g (simplexFace τ)) from h n le_rfl
  intro k
  induction k with
  | zero =>
    refine fun _ ↦ ⟨g, fun τ hτ ↦ ⟨Set.Subsingleton.continuousOn (fun w hw w' hw' ↦ ?_) g,
      fun _ _ _ ↦ rfl⟩⟩
    obtain ⟨i, hi⟩ := simplexFace_nonempty_of_mem hw
    have h1 : τ = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun j hj ↦ Finset.card_le_one.1 hτ j hj i hi⟩
    subst h1
    funext j
    by_cases hj : j = i
    · subst hj
      have h2 := hw.2.2
      have h3 := hw'.2.2
      rw [Finset.sum_singleton] at h2 h3
      rw [h2, h3]
    · rw [hw.2.1 j (by simpa using hj), hw'.2.1 j (by simpa using hj)]
  | succ k ih =>
    intro hk
    obtain ⟨g₀, hg₀⟩ := ih (by omega)
    have hcb := (isConnBelow_iff_connectedBelow (by omega)).1 hY
    -- an extension over each simplex with `k + 2` vertices
    have hch : ∀ τ : Finset ι, τ.card = k + 2 → ∃ h : (ι → ℝ) → Y,
        ContinuousOn h (simplexFace τ) ∧ EqOn h g₀ {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} ∧
          (ContinuousOn g (simplexFace τ) → EqOn h g (simplexFace τ)) := by
      intro τ hτ
      have hB : ∀ w ∈ {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0}, ∃ i ∈ τ,
          w ∈ simplexFace (τ.erase i) := fun w ⟨hw, i, hi, hwi⟩ ↦
        ⟨i, hi, mem_simplexFace_erase hw hwi⟩
      have hle : ∀ i ∈ τ, (τ.erase i).card ≤ k + 1 := fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi]
        omega
      by_cases hg : ContinuousOn g (simplexFace τ)
      · refine ⟨g, hg, fun w hw ↦ ?_, fun _ _ _ ↦ rfl⟩
        obtain ⟨i, hi, hw'⟩ := hB w hw
        exact ((hg₀ _ (hle i hi)).2 (hg.mono (simplexFace_mono (Finset.erase_subset i τ)))
          hw').symm
      · have hBeq : {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} =
            ⋃ i : τ, simplexFace (τ.erase i.1) := by
          ext w
          refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
          · obtain ⟨i, hi, hw'⟩ := hB w hw
            exact mem_iUnion.2 ⟨⟨i, hi⟩, hw'⟩
          · obtain ⟨i, hw'⟩ := mem_iUnion.1 hw
            exact ⟨simplexFace_mono (Finset.erase_subset _ τ) hw', i, i.2,
              hw'.2.1 i (Finset.notMem_erase _ τ)⟩
        have hBc : ContinuousOn g₀ {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} := by
          rw [hBeq]
          exact (locallyFinite_of_finite _).continuousOn_iUnion
            (fun i ↦ isClosed_simplexFace _) fun i ↦ (hg₀ _ (hle i i.2)).1
        obtain ⟨h, hc, -, hh⟩ := exists_extension_simplexFace hτ (Subset.refl (univ : Set Y))
          (fun f ↦ by
            have h1 := (ConnectedCover.null hcb hk
              (((Homeomorph.Set.univ Y : C((univ : Set Y), Y))).comp f)).comp_right
                ((Homeomorph.Set.univ Y).symm : C(Y, (univ : Set Y)))
            convert h1 using 1
            ext x
            rfl)
          hBc (mapsTo_univ _ _)
        exact ⟨h, hc, hh, fun h' ↦ (hg h').elim⟩
    choose! H hHc hHB hHg using hch
    let g' : (ι → ℝ) → Y := fun w ↦
      if h : ∃ τ : Finset ι, τ.card = k + 2 ∧ ∀ i, i ∈ τ ↔ w i ≠ 0 then H h.choose w else g₀ w
    refine ⟨g', fun τ hτ ↦ ?_⟩
    rcases Nat.lt_or_ge τ.card (k + 2) with hlt | hge
    · have heq : EqOn g' g₀ (simplexFace τ) := fun w hw ↦ by
        refine dite_eq_right fun ⟨σ, hσ, hσw⟩ ↦ ?_
        have : σ ⊆ τ := fun i hi ↦ by
          by_contra hiτ
          exact (hσw i).1 hi (hw.2.1 i hiτ)
        have := Finset.card_le_card this
        omega
      obtain ⟨h1, h2⟩ := hg₀ τ (by omega)
      exact ⟨h1.congr heq, fun hg ↦ heq.trans (h2 hg)⟩
    · have hcard : τ.card = k + 2 := le_antisymm hτ hge
      have heq : EqOn g' (H τ) (simplexFace τ) := fun w hw ↦ by
        by_cases hfull : ∃ i ∈ τ, w i = 0
        · have hno : ¬∃ σ : Finset ι, σ.card = k + 2 ∧ ∀ i, i ∈ σ ↔ w i ≠ 0 := by
            rintro ⟨σ, hσ, hσw⟩
            obtain ⟨i, hi, hwi⟩ := hfull
            have : σ ⊆ τ.erase i := fun j hj ↦ Finset.mem_erase.2
              ⟨fun hji ↦ (hσw j).1 hj (hji ▸ hwi), by
                by_contra hjτ
                exact (hσw j).1 hj (hw.2.1 j hjτ)⟩
            have := Finset.card_le_card this
            rw [Finset.card_erase_of_mem hi] at this
            omega
          exact (dite_eq_right hno).trans (hHB τ hcard ⟨hw, hfull⟩).symm
        · push Not at hfull
          have hex : ∃ σ : Finset ι, σ.card = k + 2 ∧ ∀ i, i ∈ σ ↔ w i ≠ 0 :=
            ⟨τ, hcard, fun i ↦ ⟨hfull i, fun hi ↦ by
              by_contra hiτ
              exact hi (hw.2.1 i hiτ)⟩⟩
          have : hex.choose = τ := Finset.ext fun i ↦ (hex.choose_spec.2 i).trans
            ⟨fun hi ↦ by
              by_contra hiτ
              exact hi (hw.2.1 i hiτ), hfull i⟩
          exact (dite_eq_left hex).trans (by rw [this])
      exact ⟨(hHc τ hcard).congr heq, fun hg ↦ heq.trans (hHg τ hcard hg)⟩

/-! ### The extension -/

section Extension

variable {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y]
  [PseudoMetrizableSpace Y] {A : Set X} {n : ℕ}

/-- Common part of the two extension theorems: the extension is continuous at every point of the
complement of `A` near which the function on the simplices is continuous. -/
private theorem exists_extension_aux (hY : IsLocallyConnBelow n Y) (hA : IsClosed A)
    (hne : A.Nonempty) (hdim : HasCoveringDimLE (Aᶜ : Set X) n) (f : C(A, Y)) :
    ∃ (U : Set X) (F : X → Y), IsOpen U ∧ A ⊆ U ∧ ContinuousOn F U ∧ (∀ a : A, F a = f a) ∧
      (IsConnBelow n Y → U = univ) := by
  classical
  let _ := metrizableSpaceMetric X
  let _ := pseudoMetrizableSpacePseudoMetric Y
  have : Nonempty Y := ⟨f ⟨_, hne.some_mem⟩⟩
  have hpos : ∀ u : (Aᶜ : Set X), 0 < infDist (u : X) A := fun u ↦
    (hA.notMem_iff_infDist_pos hne).1 u.2
  -- a partition of unity of order at most `n + 1` on the complement
  let U : (Aᶜ : Set X) → Set (Aᶜ : Set X) := fun u ↦ {z | dist (z : X) u < infDist (u : X) A / 4}
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U
    (fun u ↦ isOpen_lt (by fun_prop) continuous_const)
    (eq_univ_of_forall fun u ↦ mem_iUnion.2 ⟨u, by simpa [U] using hpos u⟩)
  have ha : ∀ u : (Aᶜ : Set X), ∃ x : A, dist (u : X) x < 2 * infDist (u : X) A := fun u ↦ by
    obtain ⟨y, hy, h⟩ := (infDist_lt_iff hne).1
      (show infDist (u : X) A < 2 * infDist (u : X) A by linarith [hpos u])
    exact ⟨⟨y, hy⟩, h⟩
  choose a ha using ha
  obtain ⟨g₀, hg₀⟩ := exists_simplexwise_map hY (fun u ↦ f (a u))
    (e := fun u ↦ infDist (u : X) A) hpos
  -- if possible, a function that is continuous on all simplices
  obtain ⟨g, hgg, hgc⟩ : ∃ g : ((Aᶜ : Set X) → ℝ) → Y,
      (∀ τ : Finset (Aᶜ : Set X), τ.card ≤ n + 1 → ContinuousOn g₀ (simplexFace τ) →
        EqOn g g₀ (simplexFace τ)) ∧
      (IsConnBelow n Y → ∀ τ : Finset (Aᶜ : Set X), τ.card ≤ n + 1 →
        ContinuousOn g (simplexFace τ)) := by
    by_cases hc : IsConnBelow n Y
    · obtain ⟨g, hg⟩ := exists_continuousOn_simplexFace hc g₀
      exact ⟨g, fun τ hτ ↦ (hg τ hτ).2, fun _ τ hτ ↦ (hg τ hτ).1⟩
    · exact ⟨g₀, fun _ _ _ _ _ ↦ rfl, fun h ↦ (hc h).elim⟩
  have hg : ∀ y : Y, ∀ ε > 0, ∃ δ > 0, ∀ τ : Finset (Aᶜ : Set X), τ.card ≤ n + 1 →
      (∀ i ∈ τ, dist (f (a i)) y < δ ∧ infDist (i : X) A < δ) →
        ContinuousOn g (simplexFace τ) ∧ MapsTo g (simplexFace τ) (ball y ε) := by
    intro y ε hε
    obtain ⟨δ, hδ, h⟩ := hg₀ y ε hε
    refine ⟨δ, hδ, fun τ hτ hs ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h τ hτ hs
    have h3 := hgg τ hτ h1
    exact ⟨h1.congr h3, fun w hw ↦ h3 hw ▸ h2 hw⟩
  let w : (Aᶜ : Set X) → (Aᶜ : Set X) → ℝ := fun z u ↦ ρ u z
  have hw : Continuous w := continuous_pi fun u ↦ (ρ u).continuous
  have hwmem : ∀ z, w z ∈ simplexFace (ρ.finsupport z) := fun z ↦
    ⟨fun u ↦ ρ.nonneg u z, fun u hu ↦ by
      by_contra h
      exact hu ((ρ.mem_finsupport z).2 h), ρ.sum_finsupport (mem_univ z)⟩
  let F : X → Y := fun z ↦ if h : z ∈ A then f ⟨z, h⟩ else g (w ⟨z, h⟩)
  have hFA : ∀ x : A, F x = f x := fun x ↦ dite_eq_left x.2
  -- the vertices of the simplices used near `x` are near `x`
  have hnear : ∀ (x : A) (δ : ℝ) (z : (Aᶜ : Set X)), dist (z : X) x < δ / 5 →
      ∀ u ∈ ρ.finsupport z, dist (a u) x < δ ∧ infDist (u : X) A < δ := by
    intro x δ z hz u hu
    have hzu : dist (z : X) u < infDist (u : X) A / 4 :=
      hρ u (subset_closure ((ρ.mem_finsupport z).1 hu))
    have h1 : infDist (z : X) A ≤ dist (z : X) x := infDist_le_dist_of_mem x.2
    have h2 : infDist (u : X) A ≤ infDist (z : X) A + dist (u : X) z := infDist_le_infDist_add_dist
    rw [dist_comm (u : X)] at h2
    have h3 := ha u
    have h4 : dist (a u : X) x ≤ dist (a u : X) u + dist (u : X) z + dist (z : X) x :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (a u : X) u, dist_comm (u : X) z] at h4
    change dist (a u : X) x < δ ∧ _
    constructor <;> linarith [hpos u]
  -- hence so are the images of the vertices
  have hball : ∀ x : A, ∀ ε > 0, ∃ η > 0, ∀ z ∈ ball (x : X) η, dist (F z) (f x) < ε ∧
      ∀ hz : z ∉ A, ContinuousOn g (simplexFace (ρ.finsupport ⟨z, hz⟩)) := by
    intro x ε hε
    obtain ⟨δ, hδ, h⟩ := hg (f x) ε hε
    obtain ⟨δ₁, hδ₁, hf⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (min ε δ)
      (lt_min hε hδ)
    refine ⟨min δ₁ δ / 5, by positivity, fun z hz ↦ ?_⟩
    have hz' : dist z x < min δ₁ δ / 5 := hz
    by_cases hzA : z ∈ A
    · refine ⟨?_, fun h ↦ (h hzA).elim⟩
      rw [show F z = f ⟨z, hzA⟩ from dite_eq_left hzA]
      refine (hf (x := ⟨z, hzA⟩) ?_).trans_le (min_le_left _ _)
      change dist z x < δ₁
      have := min_le_left δ₁ δ
      have h0 : 0 ≤ dist z x := dist_nonneg
      linarith
    · have key := h _ (hcard ⟨z, hzA⟩) fun u hu ↦
        ⟨(hf ((hnear x _ ⟨z, hzA⟩ hz' u hu).1.trans_le (min_le_left _ _))).trans_le
          (min_le_right _ _), (hnear x _ ⟨z, hzA⟩ hz' u hu).2.trans_le (min_le_right _ _)⟩
      rw [show F z = g (w ⟨z, hzA⟩) from dite_eq_right hzA]
      exact ⟨key.2 (hwmem _), fun _ ↦ key.1⟩
  have hcontA : ∀ x : A, ContinuousAt F x := fun x ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, h⟩ := hball x ε hε
    exact ⟨η, hη, fun {y} hy ↦ hFA x ▸ (h y hy).1⟩
  -- off `A` finitely many simplices occur near a point
  have hcont : ∀ (V : Set X), IsOpen V →
      (∀ z ∈ V, ∀ hz : z ∉ A, ContinuousOn g (simplexFace (ρ.finsupport ⟨z, hz⟩))) →
        ContinuousOn F V := by
    intro V hV h z hz
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzA : z ∈ A
    · exact hcontA ⟨z, hzA⟩
    let z₀ : (Aᶜ : Set X) := ⟨z, hzA⟩
    let O : Set (Aᶜ : Set X) :=
      Subtype.val ⁻¹' V ∩ {y | ρ.finsupport y ⊆ ρ.fintsupport z₀}
    have hO : O ∈ 𝓝 z₀ := Filter.inter_mem
      ((hV.preimage continuous_subtype_val).mem_nhds hz)
      (ρ.eventually_finsupport_subset z₀)
    let S : Set (Finset (Aᶜ : Set X)) := ρ.finsupport '' O
    have hS : S.Finite := (ρ.fintsupport z₀).powerset.finite_toSet.subset (by
      rintro _ ⟨y, hy, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_powerset.2 hy.2))
    have : Finite S := hS
    have hcF : ContinuousOn (fun y ↦ g (w y)) (⋃ σ : S, w ⁻¹' simplexFace σ.1) := by
      refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun σ ↦ (isClosed_simplexFace _).preimage hw) ?_
      rintro ⟨_, y, hy, rfl⟩
      exact (h y hy.1 y.2).comp hw.continuousOn (mapsTo_preimage _ _)
    have hmem : (⋃ σ : S, w ⁻¹' simplexFace σ.1) ∈ 𝓝 z₀ := Filter.mem_of_superset hO
      fun y hy ↦ mem_iUnion.2 ⟨⟨_, y, hy, rfl⟩, hwmem y⟩
    have hat : ContinuousAt (fun y ↦ g (w y)) z₀ := hcF.continuousAt hmem
    rw [← (hA.isOpen_compl.isOpenEmbedding_subtypeVal).continuousAt_iff (x := z₀)]
    refine hat.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    have h3 : F y = g (w y) := dite_eq_right y.2
    exact h3.symm
  by_cases hc : IsConnBelow n Y
  · exact ⟨univ, F, isOpen_univ, subset_univ _,
      hcont univ isOpen_univ fun _ _ _ ↦ hgc hc _ (hcard _), hFA, fun _ ↦ rfl⟩
  · choose η hη h using fun x ↦ hball x 1 one_pos
    refine ⟨⋃ x : A, ball (x : X) (η x), F, isOpen_iUnion fun _ ↦ isOpen_ball,
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hη _)⟩,
      hcont _ (isOpen_iUnion fun _ ↦ isOpen_ball) fun z hz hzA ↦ ?_, hFA, fun h ↦ (hc h).elim⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact (h x z hx).2 hzA

/-- **Neighbourhood extension into locally connected spaces** (Kuratowski, Dugundji; Theorem 1.2 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 25, local
statement). Let `A` be a closed subset of a metrizable space `X` with `dim (X ∖ A) ≤ n` and let the
metrizable space `Y` be locally `(n - 1)`-connected. Every map `A → Y` extends to an open
neighbourhood of `A`. -/
theorem IsLocallyConnBelow.exists_extension_neighborhood (hY : IsLocallyConnBelow n Y)
    (hA : IsClosed A) (hdim : HasCoveringDimLE (Aᶜ : Set X) n) (f : C(A, Y)) :
    ∃ (U : Set X) (_ : IsOpen U) (h : A ⊆ U) (F : C(U, Y)),
      ∀ a : A, F (Set.inclusion h a) = f a := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isOpen_empty, Subset.rfl, f, fun _ ↦ rfl⟩
  · obtain ⟨U, F, hU, hAU, hF, hFf, -⟩ := exists_extension_aux hY hA hne hdim f
    exact ⟨U, hU, hAU, ⟨_, hF.domRestrict⟩, hFf⟩

/-- **Extension into connected and locally connected spaces** (Kuratowski, Dugundji; Theorem 1.2 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 25, global
statement). Let `A` be a closed subset of a metrizable space `X` with `dim (X ∖ A) ≤ n` and let the
metrizable space `Y` be `(n - 1)`-connected and locally `(n - 1)`-connected. Every map `A → Y`
extends to `X`. -/
theorem IsLocallyConnBelow.exists_extension (hY : IsLocallyConnBelow n Y) (hc : IsConnBelow n Y)
    (hA : IsClosed A) (hdim : HasCoveringDimLE (Aᶜ : Set X) n) (f : C(A, Y)) :
    ∃ F : C(X, Y), ∀ a : A, F a = f a := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ContinuousMap.const X hc.1.some, fun a ↦ a.2.elim⟩
  · obtain ⟨U, F, -, -, hF, hFf, hU⟩ := exists_extension_aux hY hA hne hdim f
    rw [hU hc, continuousOn_univ] at hF
    exact ⟨⟨F, hF⟩, hFf⟩

end Extension

end TopComb
