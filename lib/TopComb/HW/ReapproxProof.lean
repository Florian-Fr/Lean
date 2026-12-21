module

public import TopComb.HW.ReapproxND
public import TopComb.HW.ReapproxComp
public import TopComb.HW.GlobalRelUnknot
public import TopComb.PLMfd.Geometric
public import TopComb.PLTop.Margin

@[expose] public section

/-!
# Re-approximation keeping nondegeneracy

`TopComb.HW.reapproxND : ReapproxNDStmt r d k`. Let `f` be PL on `|K|` and injective on every face.

1. Triangulate: `|K|` is the image of a complex `K'` under a linear map `λ = affMap v`, injective
   on `|K'|`, with `f ∘ λ = affMap q` affine (`exists_flat`); `Θ` is the PL inverse of `λ`.
2. Perturb: `g' = interp 1 Y` with generic and transverse values `Y` close to those of `affMap q`
   (`exists_generic_near`); it is in general position and strong general position on `K'`
   (`PLApprox.isGP_interp`, `PLApprox.isStrongGP_interp`).
3. Pull back: `g = g' ∘ Θ` is PL, in general position and strong general position on `K`
   (`FlatData.isGP`, `FlatData.isStrongGP`), and close to `f`.
4. Injectivity on the faces is open: on two faces of `K'` on which `affMap q` is injective it
   expands differences by a fixed factor (`exists_lowerBound_sub`), and `g' - affMap q` is Lipschitz
   with a small constant (`exists_lipschitz_interp`). `LocInjR` follows from injectivity.
-/

noncomputable section

open Set Finset Metric Filter Topology

namespace TopComb.HW

open PLApprox

variable {N M d : ℕ}

/-- A PL inverse of an injective PL map of a compact polyhedron. -/
theorem exists_plInverse {m p : ℕ} {X : Set (Fin m → ℝ)} (hX : IsCompactPolyhedron X)
    {φ : (Fin m → ℝ) → Fin p → ℝ} (hφ : TauCeti.IsPLOn φ X) (hinj : InjOn φ X) :
    ∃ φi : (Fin p → ℝ) → Fin m → ℝ, TauCeti.IsPLOn φi (φ '' X) ∧
      ∀ y ∈ φ '' X, φi y ∈ X ∧ φ (φi y) = y := by
  let eφ : PLEquiv X (φ '' X) := PLEquiv.ofInjOn' hX hφ hinj rfl
  have heφ : ∀ x : X, (eφ.toHomeomorph x : Fin p → ℝ) = φ x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  obtain ⟨-, φi, -, hφi, -, hφie⟩ := eφ.exists_maps
  refine ⟨φi, hφi, fun y hy => ?_⟩
  rw [hφie ⟨y, hy⟩]
  refine ⟨Subtype.coe_prop _, ?_⟩
  rw [← heφ]
  simp

/-- **Re-approximation keeping nondegeneracy** (`ReapproxNDStmt`). -/
theorem reapproxND (r d k : ℕ) : ReapproxNDStmt r d k := by
  intro hr _ N K dd hK hdd f hf hinj ε hε
  classical
  obtain ⟨M, K', v, hmaps, hlinj, hcar, hff⟩ := exists_flat hf
  set q : Fin (M + 1) → Fin d → ℝ := fun i => f (v i) with hq
  -- the inverse `Θ`
  have hlPL : TauCeti.IsPLOn (affMap v) K'.space :=
    ((isPiecewiseAffineOn_affineMap (affMapLinear v).toAffineMap _).congr
      fun _ _ => rfl).isPLOn
  obtain ⟨Θ, hΘPL, hΘ⟩ := exists_plInverse (Cx.isCompactPolyhedron_space K') hlPL hlinj
  have himg : affMap v '' K'.space = K.space := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hmaps hu
    · intro hz
      obtain ⟨s, hs, -, u, hu, hlu⟩ := hcar (supp z) hz.2.2 z ⟨⟨hz.1, hz.2.1⟩, subset_rfl⟩
      exact ⟨u, K'.face_subset_space hs hu, hlu⟩
  have hD : FlatData K K' v Θ := ⟨fun z hz => (hΘ z (himg ▸ hz)).1,
    fun z hz => (hΘ z (himg ▸ hz)).2, hlinj, hcar⟩
  have hΘc : ContinuousOn Θ K.space := himg ▸ hΘPL.continuousOn
  have hsimp : ∀ u ∈ K'.space, u ∈ Simplex M := fun u hu => ⟨hu.1, hu.2.1⟩
  -- the expansion constant of `affMap q` on pairs of faces
  let Inj : Finset (Fin (M + 1)) × Finset (Fin (M + 1)) → Prop := fun p =>
    ∀ u ∈ face p.1, ∀ u' ∈ face p.2, affMap q u = affMap q u' → u = u'
  have hcp : ∀ p, ∃ c > 0, Inj p → ∀ u ∈ face p.1, ∀ u' ∈ face p.2,
      c * ‖u - u'‖ ≤ ‖affMap q u - affMap q u'‖ := by
    intro p
    by_cases hp : Inj p
    · obtain ⟨c, hc, hcb⟩ := exists_lowerBound_sub (affMapLinear q) p.1 p.2 hp
      exact ⟨c, hc, fun _ => hcb⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose cp hcp0 hcpb using hcp
  obtain ⟨c, hc, hcb⟩ : ∃ c > 0, ∀ p, Inj p → ∀ u ∈ face p.1, ∀ u' ∈ face p.2,
      c * ‖u - u'‖ ≤ ‖affMap q u - affMap q u'‖ := by
    refine ⟨(∑ p, (cp p)⁻¹ + 1)⁻¹, ?_, fun p hp u hu u' hu' => ?_⟩
    · have := sum_nonneg fun p (_ : p ∈ Finset.univ) => (inv_pos.2 (hcp0 p)).le
      positivity
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hcpb p hp u hu u' hu')
      have h1 : (cp p)⁻¹ ≤ ∑ p, (cp p)⁻¹ + 1 := by
        have := Finset.single_le_sum (fun p (_ : p ∈ Finset.univ) => (inv_pos.2 (hcp0 p)).le)
          (Finset.mem_univ p)
        linarith
      calc (∑ p, (cp p)⁻¹ + 1)⁻¹ ≤ ((cp p)⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.2 (hcp0 p)) h1
        _ = cp p := inv_inv _
  -- the Lipschitz constant of interpolations
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lipschitz_interp (m := 1) one_pos M d
  set δ : ℝ := min (ε / 2) (c / (2 * (C₁ + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCδ : C₁ * δ < c := by
    have h1 : δ ≤ c / (2 * (C₁ + 1)) := min_le_right _ _
    have h2 : δ * (2 * (C₁ + 1)) ≤ c := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- generic values near those of `affMap q`
  set Y₀ : (Fin M → ℤ) → Fin d → ℝ := fun b => affMap q (pt 1 b) with hY₀
  obtain ⟨Y, hYgen, hYT, hYδ⟩ := exists_generic_near (r := r) (by omega) 1 Y₀ hδ
  set Z : (Fin M → ℤ) → Fin d → ℝ := fun b => Y b - Y₀ b with hZdef
  have hZ : ∀ b ∈ Lat M 1, ‖Z b‖ ≤ δ := fun b hb => (hYδ b hb).le
  set g' : (Fin (M + 1) → ℝ) → Fin d → ℝ := interp 1 Y with hg'
  have hg'eq : ∀ u ∈ Simplex M, g' u = affMap q u + interp 1 Z u := by
    intro u hu
    have e : interp 1 Y u = interp 1 Y₀ u + interp 1 Z u := by
      simp only [interp, ← sum_add_distrib, ← smul_add, Z, add_sub_cancel]
    rw [hg', e, interp_affMap one_pos q hu]
  -- the new map
  set g : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun z => g' (Θ z) with hgdef
  have hgPL : IsPLOn K g := by
    have h1 : TauCeti.IsPLOn g' K'.space :=
      (isPLOn_interp one_pos K' Y).isPiecewiseAffineOn.isPLOn
    have h2 : TauCeti.IsPLOn g (affMap v '' K'.space) :=
      h1.comp hΘPL fun y hy => (hΘ y hy).1
    rw [himg] at h2
    exact isPLOn_of_isPiecewiseAffineOn
      (h2.isPiecewiseAffineOn_of_isCompact (Cx.isCompact_space K))
  have hgval : ∀ z ∈ K.space, g z - f z = interp 1 Z (Θ z) := by
    intro z hz
    have hm := hD.mem z hz
    have hfz : f z = affMap q (Θ z) := by rw [← hff _ hm, hD.inv z hz]
    show g' (Θ z) - f z = _
    rw [hg'eq _ (hsimp _ hm), hfz]
    abel
  -- injectivity on the faces
  have hginj : ∀ σ ∈ K.faces, InjOn g (face σ) := by
    intro σ hσ x hx y hy hxy
    have cx := hD.carrier hσ hx
    have cy := hD.carrier hσ hy
    have hxK := K.face_subset_space hσ hx
    have hyK := K.face_subset_space hσ hy
    have hp : Inj (supp (Θ x), supp (Θ y)) := by
      intro u hu u' hu' he
      have huK : u ∈ K'.space := K'.face_subset_space cx.1 hu
      have hu'K : u' ∈ K'.space := K'.face_subset_space cy.1 hu'
      have h1 : f (affMap v u) = f (affMap v u') := by rw [hff u huK, hff u' hu'K]; exact he
      exact hlinj huK hu'K (hinj σ hσ (cx.2.2 u hu) (cy.2.2 u' hu') h1)
    have hb := hcb _ hp (Θ x) cx.2.1 (Θ y) cy.2.1
    have hmx := hsimp _ (hD.mem x hxK)
    have hmy := hsimp _ (hD.mem y hyK)
    have he : affMap q (Θ x) - affMap q (Θ y) = interp 1 Z (Θ y) - interp 1 Z (Θ x) := by
      have := hxy
      simp only [hgdef] at this
      rw [hg'eq _ hmx, hg'eq _ hmy] at this
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    rw [he] at hb
    have hL := hC₁ Z δ hδ.le hZ _ hmy _ hmx
    rw [norm_sub_rev (Θ y)] at hL
    have h0 : ‖Θ x - Θ y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖Θ x - Θ y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    have hxy' : Θ x = Θ y := sub_eq_zero.1 (norm_eq_zero.1 h0)
    rw [← hD.inv x hxK, ← hD.inv y hyK, hxy']
  have hSGP' := isStrongGP_interp one_pos (by omega) K' hYgen hYT
  refine ⟨g, hD.isGP hr (isGP_interp one_pos hr hdd K' hYgen) hSGP' hgPL hΘc, hgPL,
    hD.isStrongGP hSGP', fun σ hσ _ x _ _ i => ⟨Set.univ, Filter.univ_mem,
      (hginj (σ i) (hσ i)).mono inter_subset_right⟩, hginj, fun z hz => ?_⟩
  rw [hgval z hz]
  exact lt_of_le_of_lt (norm_interp_le hZ (hsimp _ (hD.mem z hz))) hδε

end TopComb.HW
