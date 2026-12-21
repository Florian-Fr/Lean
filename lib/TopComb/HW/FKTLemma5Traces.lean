module

public import TopComb.HW.FKTLinkBall
public import TopComb.HW.FKTTubeForm

@[expose] public section

/-!
# Step B of Weber's theorem: the traces `C₁`, `C₂`, `C₃` over the link traces (W4)

Weber's Lemma 5 ([We67, §6], (iii)–(vi) of its proof), with Weber's
"admissiblement collapsible" read as `C₂ ∩ ∂N = C_σ` and `C₁ ∩ ∂N = C_τ`, where
`C_σ ⊆ f(Λ_σ)`, `C_τ ⊆ f(Λ_τ)` are collapsible traces of the link double set
`Y = f(Λ_σ) ∩ f(Λ_τ)` in the link balls (`exists_linkBall_weber`), `C₂ ⊆ f(B₂ᵖ)` and
`C₁ ⊆ f(τ₂)` are the traces of `X ∪ C_σ`, `X ∪ C_τ` (`X = f(B₂ᵖ) ∩ f(τ₂)` the double set) in
product form along the collar of `∂N` over these bases (`exists_trace_face_product`,
`exists_trace_slice_product`), and `C₃ ⊆ S` is the trace of `C_σ ∪ C_τ` in the link sphere in
general position to the images of given faces (`exists_trace_link_weber`, (vi)).

* `SliceRadial.mem_projR`: the outer slice is radial in the shell of the collar.
* `exists_weberTraces`: the traces with (vi): `C₃ ∩ f(Λ_σ) = C_σ`, `C₃ ∩ f(Λ_τ) = C_τ`, and
  `C₃` meets the images of the given faces only in `C_σ ∪ C_τ`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
  {T : Set E} {b : E} {f : E → Fin d → ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {a : ι → Fin d → ℝ} {m : ℕ} {Φ : TubeFrame a m} {lam δ θ : ℝ}

/-- **The outer slice is radial in the shell**: a point of the image of the outer slice with
`G ≤ (1 - θ)⁻¹` is a point `projR (f b) θ (f w, t)` of the projective collar over the image of
the link part, `0 ≤ t ≤ 1`. -/
theorem SliceRadial.mem_projR (h : SliceRadial Φ T b f lam δ (1 - θ)⁻¹) (hθ0 : 0 < θ)
    {z : E} (hz : z ∈ outerSlice T b {x | x ∈ T ∧ f x ∈ Φ.link δ} (fun x => Φ.gauge lam δ (f x)))
    (hzB : Φ.gauge lam δ (f z) ≤ (1 - θ)⁻¹) :
    f z ∈ ProjCollar.projR (f b) θ '' ((f '' {x | x ∈ T ∧ f x ∈ Φ.link δ}) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨hzT, hz1, t, ht, hw⟩ := hz
  have hG := h.gauge
  have hfw : f (AffineMap.lineMap b z t) = AffineMap.lineMap (f b) (f z) t :=
    h.rad z hzT hzB t ⟨ht.1.le, ht.2⟩
  have hGw : Φ.gauge lam δ (f (AffineMap.lineMap b z t)) = 1 := Φ.gauge_of_mem_link h.hδ hw.2
  rw [hfw, hG.lineMap _ _ ht.1.le] at hGw
  set s := Φ.gauge lam δ (f z) with hs
  have hs0 : 0 < s := by linarith
  have hts : t = s⁻¹ := by field_simp; linarith
  have hθ1 : θ < 1 := by
    by_contra hθ
    have : (1 - θ)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
    linarith
  refine ⟨(f (AffineMap.lineMap b z t), (1 - s⁻¹) / θ), ⟨⟨_, hw, rfl⟩, ?_, ?_⟩, ?_⟩
  · apply div_nonneg _ hθ0.le
    have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    linarith
  · rw [div_le_one hθ0]
    have : 1 - θ ≤ s⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hs0]; exact hzB
    linarith
  · rw [ProjCollar.projR_eq_smul, hfw, IsGaugeAt.lineMap_eq,
      show 1 - θ * ((1 - s⁻¹) / θ) = s⁻¹ by field_simp; ring, inv_inv, hts]
    simp only [add_sub_cancel_left, smul_smul]
    rw [mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]

end Radial

section Cyl

variable {s : ℕ} {Q L : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g : (Fin s → ℝ) → ℝ}

/-- **A product along the collar lies over its base in the collar**: if `C ⊆ Q` lies on the outer
side `g ≥ 0` and `κ (y, t) ∈ C ↔ y ∈ A` for `y ∈ L`, `0 ≤ t ≤ 1`, then the points of `C` with
`g ≤ 1` lie in the cylinder `κ (A × [0,1])` (the hypothesis of `exists_weberE` for
`C₁ ∪ C₂ ∪ C₃` over `C₃`, (vii)). -/
theorem RelRegNbhd.IsTwoSidedCollar.mem_cyl_of_product (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {C A : Set (Fin s → ℝ)} (hCQ : C ⊆ Q) (hCg : ∀ x ∈ C, 0 ≤ g x)
    (hprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ A)) {x : Fin s → ℝ} (hx : x ∈ C)
    (hx1 : g x ≤ 1) : x ∈ κ '' (A ×ˢ Icc (0 : ℝ) 1) := by
  have hg0 := hCg x hx
  obtain ⟨hρx, hκρ⟩ := hc.κρ x (hCQ hx) (by linarith) hx1
  have ht : (ρ x).2 = g x := by
    have := hc.gκ (ρ x) hρx
    rw [hκρ] at this
    exact this.symm
  have ht' : (ρ x).2 ∈ Icc (0 : ℝ) 1 := ⟨ht ▸ hg0, ht ▸ hx1⟩
  refine ⟨ρ x, ⟨(hprod (ρ x).1 hρx.1 (ρ x).2 ht').1 ?_, ht'⟩, hκρ⟩
  rw [Prod.mk.eta, hκρ]
  exact hx

end Cyl

section Weber

variable {N d : ℕ} {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
  {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ τ : Finset (Fin (N + 1))}
  {γ : Finset (Fin (N + 1) → ℝ)}

/-- **Weber's traces `C_σ`, `C_τ`, `C₁`, `C₂`, `C₃`** ([We67, §6], (iii)–(vi) of the proof of
Lemma 5, with this reading of "admissiblement collapsible"). Let `f` be
affine on a subdivision `L₁` of `K` with Weber's invariant, `σ, τ` faces of `K` with common face
`ρ = σ ∩ τ ∈ K`, `γ ∈ L₁` top-dimensional in `ρ`, `Φ` a frame of `f(γ)`, `0 < λ < 1 - θ`, and
`Tⱼ` faces of `K` that meet `σ` cleanly or contain `ρ`. For all small `δ` (`G = Φ.gauge λ δ`,
`∂N = {G = 1}`, `S = Φ.link δ`, `Λ_σ`, `Λ_τ` the link parts, `B₂ᵖ = σ ∩ {G ∘ f ≥ 1}`, `τ₂` the
outer slice, `X = f(B₂ᵖ) ∩ f(τ₂)`, `Y = f(Λ_σ) ∩ f(Λ_τ)`) and every two-sided collar `κ` of
`∂N` in `Q` with outer side `{G ≥ 1}` and top `{G = (1-θ)⁻¹}` in which `f(σ)` and `f(Λ_τ)` are
radial (as `eventually_weberCollar` gives): if `X` is a compact polyhedron of dimension `≤ k`
and `Y` of dimension `≤ k - 1` (general position (i)), missing the images of the facets of `σ`
and `τ` not containing `ρ`, in the dimension range below, there are
* `C_σ ⊆ f(Λ_σ)`, `C_τ ⊆ f(Λ_τ)`: collapsible, of dimension `≤ k`, containing `Y`, missing
  those facets (so in the interiors of the link balls);
* `C₂ ⊆ f(B₂ᵖ)`, `C₁ ⊆ f(τ₂)`: collapsible, of dimension `≤ k + 1`, containing `X`, products
  along the collar with bases `C_σ`, `C_τ` (`C₂ ∩ ∂N = C_σ`, `C₁ ∩ ∂N = C_τ`), meeting the
  images of the facets only in `X` and the cylinder; `C₁` meets each of finitely many given sets
  `Zⱼ` of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ #(τ ∖ ρ)`, also only there (general position of the
  trace in `f(τ₂)`, used for the sets `f(Tⱼ) ∩ f(τ)` of Lemma 5 d));
* `C₃ ⊆ S`: collapsible, of dimension `≤ k + 1`, containing `C_σ ∪ C_τ`, with
  `C₃ ∩ f(Λ_σ) = C_σ`, `C₃ ∩ f(Λ_τ) = C_τ`, and meeting each `f(Tⱼ)` only in `C_σ ∪ C_τ`
  ((vi)).

For `k = 0` (`k₀ = 0` in the situation of Prop. 7), `Y` is empty and `C_σ`, `C_τ` are points of
the link balls off the facets (`exists_linkBall_point`), `C₁`, `C₂`, `C₃` of dimension `≤ 1`. -/
theorem exists_weberTraces (hL₁ : IsSubdiv K L₁) (hfL : AffOn L₁ f) (hf : WInv K f)
    (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) (hρK : σ ∩ τ ∈ K.faces) (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face (σ ∩ τ)) (hcard : #γ = #(σ ∩ τ))
    {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam θ : ℝ} (hlam0 : 0 < lam)
    (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) {mσ mτ : ℕ} (hmσ : #(σ \ (σ ∩ τ)) = mσ + 2)
    (hmτ : #(τ \ (σ ∩ τ)) = mτ + 2) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    (hTK : ∀ j, T j ∈ K.faces) (hTg : ∀ j, Clean f σ (T j) ∨ σ ∩ τ ⊆ T j) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
        {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ},
      RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ' g →
      (∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x)) →
      (∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
        (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹)) →
      κ '' ((f '' face σ ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 : ℝ) 1) =
        f '' face σ ∩ {z | (1 + θ)⁻¹ ≤ Φ.gauge lam δ z ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹} →
      κ '' ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) =
        ProjCollar.projR (f (bary γ)) θ ''
          ((f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ×ˢ Icc (-1 : ℝ) 1) →
      f '' face σ ⊆ Q →
      f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) ⊆ Q →
      ∀ {k : ℤ},
      IsCompactPolyhedron (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
        f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) →
      DimLE (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
        f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) k →
      DimLE (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ})
        (k - 1) →
      0 ≤ k → 2 * k ≤ mσ → 2 * k ≤ mτ → 2 * k + 3 ≤ m → k + #σ + 1 ≤ d → k + #τ + 1 ≤ d →
      (∀ j, k + #(T j) + 1 ≤ d) →
      (∀ i ∈ σ \ (σ ∩ τ), Disjoint (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩
        f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) (f '' face (σ.erase i))) →
      (∀ i ∈ τ \ (σ ∩ τ), Disjoint (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩
        f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) (f '' face (τ.erase i))) →
      ∀ {r' : ℕ} (Z : Fin r' → Set (Fin d → ℝ)) (mZ : Fin r' → ℤ), (∀ j, DimLE (Z j) (mZ j)) →
        (∀ j, k + mZ j + 2 ≤ #(τ \ (σ ∩ τ))) →
      ∃ Cσ Cτ C₁ C₂ C₃ : Set (Fin d → ℝ),
        ((∃ z, Collapses Cσ {z}) ∧ IsCompactPolyhedron Cσ ∧ DimLE Cσ k ∧
          f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ⊆ Cσ ∧
          Cσ ⊆ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∧
          ∀ i ∈ σ \ (σ ∩ τ), Disjoint Cσ (f '' face (σ.erase i))) ∧
        ((∃ z, Collapses Cτ {z}) ∧ IsCompactPolyhedron Cτ ∧ DimLE Cτ k ∧
          f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ⊆ Cτ ∧
          Cτ ⊆ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ∧
          ∀ i ∈ τ \ (σ ∩ τ), Disjoint Cτ (f '' face (τ.erase i))) ∧
        ((∃ z, Collapses C₂ {z}) ∧ IsCompactPolyhedron C₂ ∧ DimLE C₂ (k + 1) ∧
          f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
            f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
              (fun x => Φ.gauge lam δ (f x)) ⊆ C₂ ∧
          Cσ ⊆ C₂ ∧ C₂ ⊆ f '' face σ ∩ {z | 1 ≤ Φ.gauge lam δ z} ∧ C₂ ⊆ Q ∧
          (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C₂ ↔ y ∈ Cσ)) ∧
          C₂ ∩ {z | Φ.gauge lam δ z = 1} = Cσ ∧
          C₂ ∩ ⋃ i ∈ σ, f '' face (σ.erase i) ⊆
            (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
              f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
                (fun x => Φ.gauge lam δ (f x))) ∪ κ '' (Cσ ×ˢ Icc (0 : ℝ) 1)) ∧
        ((∃ z, Collapses C₁ {z}) ∧ IsCompactPolyhedron C₁ ∧ DimLE C₁ (k + 1) ∧
          f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
            f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
              (fun x => Φ.gauge lam δ (f x)) ⊆ C₁ ∧
          Cτ ⊆ C₁ ∧ C₁ ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
              (fun x => Φ.gauge lam δ (f x)) ∧ C₁ ⊆ Q ∧
          (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C₁ ↔ y ∈ Cτ)) ∧
          C₁ ∩ {z | Φ.gauge lam δ z = 1} = Cτ ∧
          C₁ ∩ ⋃ i ∈ τ, f '' face (τ.erase i) ⊆
            (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
              f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
                (fun x => Φ.gauge lam δ (f x))) ∪ κ '' (Cτ ×ˢ Icc (0 : ℝ) 1) ∧
          ∀ j, C₁ ∩ Z j ⊆
            (f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
              f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
                (fun x => Φ.gauge lam δ (f x))) ∪ κ '' (Cτ ×ˢ Icc (0 : ℝ) 1)) ∧
        ((∃ z, Collapses C₃ {z}) ∧ IsCompactPolyhedron C₃ ∧ DimLE C₃ (k + 1) ∧
          Cσ ∪ Cτ ⊆ C₃ ∧ C₃ ⊆ Φ.link δ ∧
          C₃ ∩ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} = Cσ ∧
          C₃ ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} = Cτ ∧
          ∀ j, C₃ ∩ f '' face (T j) ⊆ Cσ ∪ Cτ) := by
  classical
  have hθ1 : θ < 1 := by linarith
  set B : ℝ := (1 - θ)⁻¹ with hB
  have hB1 : 1 < B := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < B := by linarith
  have hlamB : lam * B < 1 := by
    rw [hB, ← div_eq_mul_inv, div_lt_one (by linarith)]; exact hlamθ
  have hlam1 : lam < 1 := by linarith
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hρσ : σ ∩ τ ⊆ σ := inter_subset_left
  have hρτ : σ ∩ τ ⊆ τ := inter_subset_right
  have hinjτ : InjOn f (face τ) := hf.2.1 τ hτK
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  -- the small `δ` of the pieces
  obtain ⟨δσ, hδσ, hlinkσ⟩ := exists_linkBall_weber hL₁ hfL hf hσK hρK hρσ hγ hγρ hcard Φ hlam0
    hlam1 hmσ
  obtain ⟨δτ, hδτ, hlinkτ⟩ := exists_linkBall_weber hL₁ hfL hf hτK hρK hρτ hγ hγρ hcard Φ hlam0
    hlam1 hmτ
  obtain ⟨δ₂, hδ₂, htr₂⟩ := exists_trace_face_product hL₁ hfL hf hσK hρσ hγ hγρ hcard Φ hlam0
    hθ0 hlamθ
  obtain ⟨δ₁, hδ₁, htr₁⟩ := exists_trace_slice_product hL₁ hfL hf hτK hρK hρτ hγ hγρ hcard Φ
    hlam0 hθ0 hlamθ
  set good : Set (Finset (Fin (N + 1))) := {T | T ∈ K.faces ∧ (Clean f σ T ∨ σ ∩ τ ⊆ T)}
    with hgood
  have hgfin : good.Finite := (Set.toFinite K.faces).subset fun T hT => hT.1
  have hXL : spaceOf good ⊆ L₁.space := by
    rw [hL₁.space_eq]
    intro x hx
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact face_subset_space hT.1 hxT
  have hXc : IsClosed (spaceOf good) :=
    hgfin.isClosed_biUnion fun T _ => (isCompact_face T).isClosed
  obtain ⟨δ₃, hδ₃, hfar₃⟩ := exists_tube_far hL₁.finite hfL hXL hXc hγ Φ (fun x hx y hy h => by
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
      exact injOn_good hf hσK hγρ hT.1 hT.2 hxT hy h) hlam0 hlam1
  obtain ⟨δ₄, hδ₄, htube⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf τ hτK) hτL
    (isCompact_face τ).isClosed hγ Φ (fun x hx y hy h => hinjτ hx (hγτ hy) h)
    (mul_pos hlam0 hB0) hlamB
  -- points of the link balls off the facets (the link traces for `k = 0`)
  have hσρne : (σ \ (σ ∩ τ)).Nonempty := Finset.card_pos.1 (by rw [hmσ]; omega)
  have hτρne : (τ \ (σ ∩ τ)).Nonempty := Finset.card_pos.1 (by rw [hmτ]; omega)
  obtain ⟨δ₅, hδ₅, hptσ⟩ := exists_linkBall_point hL₁ hfL hf hσK hρσ hγ hγρ Φ hlam0 hlam1 hσρne
  obtain ⟨δ₆, hδ₆, hptτ⟩ := exists_linkBall_point hL₁ hfL hf hτK hρτ hγ hγρ Φ hlam0 hlam1 hτρne
  refine ⟨min (min (min (min δσ δτ) (min δ₁ δ₂)) (min δ₃ (δ₄ / B))) (min δ₅ δ₆),
    lt_min (lt_min (lt_min (lt_min hδσ hδτ) (lt_min hδ₁ hδ₂)) (lt_min hδ₃ (div_pos hδ₄ hB0)))
      (lt_min hδ₅ hδ₆),
    fun δ hδ hδδ₀' Q κ ρ' g hc hg0 hg1 hκσ hκτ hσQ hτQ k hXp hXk hYk hk0 hkσ hkτ hkm hkσd hkτd
      hkT hYσ hYτ r' Z mZ hZ hZk => ?_⟩
  have hδδ₀ := hδδ₀'.trans (min_le_left _ _)
  have hδ₅' : δ ≤ δ₅ := hδδ₀'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₆' : δ ≤ δ₆ := hδδ₀'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδσ' : δ ≤ δσ := hδδ₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hδτ' : δ ≤ δτ := hδδ₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hδ₁' : δ ≤ δ₁ := hδδ₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hδ₂' : δ ≤ δ₂ := hδδ₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hδ₃' : δ ≤ δ₃ := hδδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄' : δ ≤ δ₄ / B := hδδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  set G := Φ.gauge lam δ with hG_def
  set Λσ := {x | x ∈ face σ ∧ f x ∈ Φ.link δ} with hΛσ_def
  set Λτ := {x | x ∈ face τ ∧ f x ∈ Φ.link δ} with hΛτ_def
  set S := outerSlice (face τ) (bary γ) Λτ (fun x => G (f x)) with hS_def
  set X := f '' (face σ ∩ {x | 1 ≤ G (f x)}) ∩ f '' S with hX_def
  set Y := f '' Λσ ∩ f '' Λτ with hY_def
  have hGat : IsGaugeAt (f (bary γ)) G := by rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ
  have hL1 : ∀ z ∈ Φ.link δ, G z = 1 := fun z hz => Φ.gauge_of_mem_link hδ hz
  -- the radial structure of the slice up to the top of the collar
  have hδB : δ * B ≤ δ₄ := (le_div_iff₀ hB0).1 hδ₄'
  obtain ⟨-, hcone⟩ := htube (δ * B) (mul_pos hδ hB0) hδB
  have hGG' : ∀ z, Φ.gauge (lam * B) (δ * B) z = G z / B := fun z => (Φ.gauge_div lam δ B z).symm
  have hb : bary γ ∈ face τ := hγτ (bary_mem hγne)
  have hR : SliceRadial Φ (face τ) (bary γ) f lam δ B := by
    refine ⟨f_bary hfL hγ, hB1.le, hδ, hlam0, fun x hx t ht =>
      (isConvexPolyhedron_face τ).convex.lineMap_mem hb hx ht, fun x hx hxB t ht => ?_,
      fun x hx hxB hxb => ?_⟩
    · obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      exact hrad t ht
    · obtain ⟨s, -, -, -, hsτ, -, hbd⟩ := hcone x hx (by rw [hGG', div_le_one hB0]; exact hxB)
      obtain ⟨y, hys, hyG, t, ht, hxt⟩ := hbd hxb
      refine ⟨y, hsτ hys, ?_, t, ht, hxt⟩
      rw [hGG', div_eq_one_iff_eq hB0.ne'] at hyG
      exact hyG
  -- the link balls and the traces `C_σ`, `C_τ`
  obtain ⟨hballσ, -, htrσ⟩ := hlinkσ δ hδ hδσ'
  obtain ⟨hballτ, -, htrτ⟩ := hlinkτ δ hδ hδτ'
  have hYp : IsCompactPolyhedron Y :=
    hballσ.isCompactPolyhedron'.inter hballτ.isCompactPolyhedron'
  -- for `k = 0`: `Y = ∅`, and a point is a trace
  have hpt : ∀ y : Fin d → ℝ, (∃ z, Collapses ({y} : Set (Fin d → ℝ)) {z}) ∧
      IsCompactPolyhedron ({y} : Set (Fin d → ℝ)) ∧ DimLE ({y} : Set (Fin d → ℝ)) k := fun y =>
    ⟨⟨y, Collapses.refl _⟩, by
      have := isCompactPolyhedron_convexHull_finset ({y} : Finset (Fin d → ℝ))
      rwa [Finset.coe_singleton, convexHull_singleton] at this,
      dimLE_of_subset (P := AffineSubspace.mk' y ⊥)
        (by rintro _ rfl; exact AffineSubspace.self_mem_mk' _ _)
        (by rw [AffineSubspace.direction_mk', finrank_bot]; exact_mod_cast hk0)⟩
  obtain ⟨Cσ, hcolσ, hCσp, hCσk, hYCσ, hCσΛ, hCσd⟩ : ∃ C : Set (Fin d → ℝ),
      (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧ DimLE C k ∧ Y ⊆ C ∧ C ⊆ f '' Λσ ∧
      ∀ i ∈ σ \ (σ ∩ τ), Disjoint C (f '' face (σ.erase i)) := by
    rcases (show 1 ≤ k ∨ k = 0 by omega) with hk1 | hk
    · obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := htrσ hYp hYk (by linarith) (by linarith)
        inter_subset_left hYσ
      exact ⟨C, h1, h2, by simpa only [sub_add_cancel] using h3, h4, h5, h6⟩
    · obtain ⟨y, hy, hyd⟩ := hptσ δ hδ hδ₅'
      have hY0 : Y = ∅ := hYk.eq_empty (by rw [hk]; norm_num)
      exact ⟨{y}, (hpt y).1, (hpt y).2.1, (hpt y).2.2, by rw [hY0]; exact empty_subset _,
        singleton_subset_iff.2 hy, fun i hi => disjoint_singleton_left.2 (hyd i hi)⟩
  obtain ⟨Cτ, hcolτ, hCτp, hCτk, hYCτ, hCτΛ, hCτd⟩ : ∃ C : Set (Fin d → ℝ),
      (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧ DimLE C k ∧ Y ⊆ C ∧ C ⊆ f '' Λτ ∧
      ∀ i ∈ τ \ (σ ∩ τ), Disjoint C (f '' face (τ.erase i)) := by
    rcases (show 1 ≤ k ∨ k = 0 by omega) with hk1 | hk
    · obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := htrτ hYp hYk (by linarith) (by linarith)
        inter_subset_right hYτ
      exact ⟨C, h1, h2, by simpa only [sub_add_cancel] using h3, h4, h5, h6⟩
    · obtain ⟨y, hy, hyd⟩ := hptτ δ hδ hδ₆'
      have hY0 : Y = ∅ := hYk.eq_empty (by rw [hk]; norm_num)
      exact ⟨{y}, (hpt y).1, (hpt y).2.1, (hpt y).2.2, by rw [hY0]; exact empty_subset _,
        singleton_subset_iff.2 hy, fun i hi => disjoint_singleton_left.2 (hyd i hi)⟩
  have hCσL : Cσ ⊆ {z | G z = 1} := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hCσΛ hy; exact hL1 _ hz.2
  have hCτL : Cτ ⊆ {z | G z = 1} := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hCτΛ hy; exact hL1 _ hz.2
  have hΛτS : Λτ ⊆ S := fun z hz =>
    ⟨hz.1, (hL1 _ hz.2).symm.le, 1, ⟨one_pos, le_rfl⟩, by
      rw [AffineMap.lineMap_apply_one]; exact hz⟩
  -- the double set is a product in the shell, over `Y`
  have hXshell : ∀ x ∈ X, G x ≤ B → ∃ y ∈ Y, ∃ t ∈ Icc (0 : ℝ) 1, κ (y, t) = x := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨z, hz, hzx⟩⟩ hxB
    have hG1 : 1 ≤ G (f u) := hu.2
    have hθ' : (1 + θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    obtain ⟨⟨a, t⟩, ⟨⟨haσ, haL⟩, ht⟩, hat⟩ : f u ∈ κ '' ((f '' face σ ∩ {z | G z = 1}) ×ˢ
        Icc (-1 : ℝ) 1) := by
      rw [hκσ]; exact ⟨⟨u, hu.1, rfl⟩, hθ'.trans hG1, hxB⟩
    have hzB : G (f z) ≤ B := by rw [hzx]; exact hxB
    obtain ⟨⟨a', t'⟩, ⟨ha', ht'⟩, hat'⟩ := hR.mem_projR hθ0 hz hzB
    obtain ⟨⟨a'', t''⟩, ⟨ha'', ht''⟩, hat''⟩ : f z ∈ κ '' ((f '' Λτ) ×ˢ Icc (-1 : ℝ) 1) := by
      rw [hκτ]
      exact ⟨(a', t'), ⟨ha', by linarith [ht'.1], ht'.2⟩, hat'⟩
    have hmem : (a'', t'') ∈ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 := by
      obtain ⟨w, hw, rfl⟩ := ha''
      exact ⟨hL1 _ hw.2, ht''⟩
    have heq : (a, t) = (a'', t'') := by
      rw [← hc.ρκ (a, t) ⟨haL, ht⟩, ← hc.ρκ (a'', t'') hmem, hat, hat'', hzx]
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hYa : a ∈ Y := by
      refine ⟨?_, ha''⟩
      obtain ⟨v, hv, rfl⟩ := haσ
      obtain ⟨w, hw, hwv⟩ := ha''
      have hwv' : f w = f v := hwv
      exact ⟨v, ⟨hv, by rw [← hwv']; exact hw.2⟩, rfl⟩
    have hQ : f u ∈ Q := hσQ ⟨u, hu.1, rfl⟩
    have hg : g (f u) = t := by
      have := hc.gκ (a, t) ⟨haL, ht⟩
      rwa [hat] at this
    refine ⟨a, hYa, t, ⟨?_, ?_⟩, hat⟩
    · rw [← hg]; exact (hg0 _ hQ).2 hG1
    · rw [← hg]; exact (hg1 _ hQ).2.2 hxB
  -- `C₂`
  have hXσ : X ⊆ f '' face σ ∩ {z | 1 ≤ G z} := by
    rintro _ ⟨⟨u, hu, rfl⟩, -⟩; exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩
  have hXS : X ⊆ f '' S := fun x hx => hx.2
  have hκ0 : ∀ y ∈ {z | G z = 1}, y ∈ κ '' ({y} ×ˢ Icc (0 : ℝ) 1) := fun y hy =>
    ⟨(y, 0), ⟨rfl, le_rfl, zero_le_one⟩, hc.zero y hy⟩
  have hCσne : Cσ.Nonempty := by
    obtain ⟨z, hz⟩ := hcolσ; exact ⟨z, hz.subset (mem_singleton z)⟩
  have hCτne : Cτ.Nonempty := by
    obtain ⟨z, hz⟩ := hcolτ; exact ⟨z, hz.subset (mem_singleton z)⟩
  obtain ⟨C₂, hcol₂, hC₂p, hC₂k, hXC₂, hAC₂, hC₂σ, hC₂Q, hC₂prod, hC₂L, hC₂b⟩ :=
    htr₂ δ hδ hδ₂' hc hg0 hg1 (by rw [hκσ]; exact inter_subset_left) hσQ (hXp.union hCσp)
      (hCσne.mono subset_union_right) (hXk.union hCσk) hCσp hCσk (by rw [hmσ]; push_cast; linarith)
      (union_subset hXσ fun y hy => ⟨by obtain ⟨z, hz, rfl⟩ := hCσΛ hy; exact ⟨z, hz.1, rfl⟩,
        (hCσL hy).symm.le⟩)
      (fun y hy => ⟨by obtain ⟨z, hz, rfl⟩ := hCσΛ hy; exact ⟨z, hz.1, rfl⟩, hCσL hy⟩)
      (by
        rintro x (hx | hx) hxB
        · obtain ⟨y, hy, t, ht, rfl⟩ := hXshell x hx hxB
          exact ⟨(y, t), ⟨hYCσ hy, ht⟩, rfl⟩
        · obtain ⟨p, hp, hpx⟩ := hκ0 x (hCσL hx)
          exact ⟨p, ⟨by rw [hp.1]; exact hx, hp.2⟩, hpx⟩)
  -- `C₁`
  obtain ⟨C₁, hcol₁, hC₁p, hC₁k, hXC₁, hAC₁, hC₁S, hC₁Q, hC₁prod, hC₁L, hC₁b, hC₁Z⟩ :=
    htr₁ δ hδ hδ₁' hc hg0 hg1 (by rw [hκτ]) hτQ (hXp.union hCτp)
      (hCτne.mono subset_union_right) (hXk.union hCτk) hCτp hCτk (by rw [hmτ]; push_cast; linarith)
      (union_subset hXS fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hCτΛ hy; exact ⟨z, hΛτS hz, rfl⟩)
      hCτΛ
      (by
        rintro x (hx | hx) hxB
        · obtain ⟨y, hy, t, ht, rfl⟩ := hXshell x hx hxB
          exact ⟨(y, t), ⟨hYCτ hy, ht⟩, rfl⟩
        · obtain ⟨p, hp, hpx⟩ := hκ0 x (hCτL hx)
          exact ⟨p, ⟨by rw [hp.1]; exact hx, hp.2⟩, hpx⟩) Z mZ hZ hZk
  -- `C₃` with (vi)
  have hfar := hfar₃ δ hδ hδ₃'
  set T' : Fin (2 + r) → Finset (Fin (N + 1)) := Fin.append ![σ, τ] T with hT'
  have hT'g : ∀ j, T' j ∈ good := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hT', Fin.append_left]
      match i with
      | 0 => exact ⟨hσK, Or.inr inter_subset_left⟩
      | 1 => exact ⟨hτK, Or.inr inter_subset_right⟩
    · rw [hT', Fin.append_right]; exact ⟨hTK i, hTg i⟩
  have hT'k : ∀ j, k + #(T' j) + 1 ≤ d := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hT', Fin.append_left]
      match i with
      | 0 => exact hkσd
      | 1 => exact hkτd
    · rw [hT', Fin.append_right]; exact hkT i
  obtain ⟨C₃, hcol₃, hC₃p, hC₃k, hYC₃, hC₃S, hC₃T⟩ := exists_trace_link_weber hL₁ hfL hγ Φ hδ
    hfar (hCσp.union hCτp) (hCσne.mono subset_union_left) (hCσk.union hCτk) hkm
    (union_subset (fun y hy => by obtain ⟨z, hz, rfl⟩ := hCσΛ hy; exact hz.2)
      fun y hy => by obtain ⟨z, hz, rfl⟩ := hCτΛ hy; exact hz.2)
    T' (fun j => (hT'g j).1) (fun j x hx => mem_iUnion₂.2 ⟨T' j, hT'g j, hx⟩) hT'k
  have hC₃σ : C₃ ∩ f '' face σ ⊆ Cσ ∪ Cτ := by
    have := hC₃T (Fin.castAdd r 0)
    rwa [hT', Fin.append_left] at this
  have hC₃τ : C₃ ∩ f '' face τ ⊆ Cσ ∪ Cτ := by
    have := hC₃T (Fin.castAdd r 1)
    rwa [hT', Fin.append_left] at this
  have hΛσσ : f '' Λσ ⊆ f '' face σ := image_mono fun x hx => hx.1
  have hΛττ : f '' Λτ ⊆ f '' face τ := image_mono fun x hx => hx.1
  refine ⟨Cσ, Cτ, C₁, C₂, C₃, ⟨hcolσ, hCσp, hCσk, hYCσ, hCσΛ, hCσd⟩,
    ⟨hcolτ, hCτp, hCτk, hYCτ, hCτΛ, hCτd⟩,
    ⟨hcol₂, hC₂p, hC₂k, subset_union_left.trans hXC₂, hAC₂, hC₂σ, hC₂Q, hC₂prod, hC₂L, ?_⟩,
    ⟨hcol₁, hC₁p, hC₁k, subset_union_left.trans hXC₁, hAC₁, hC₁S, hC₁Q, hC₁prod, hC₁L, ?_,
      fun j x hx => ?_⟩,
    ⟨hcol₃, hC₃p, hC₃k, hYC₃, hC₃S, ?_, ?_, fun j => ?_⟩⟩
  · intro x hx
    rcases hC₂b hx with (hxX | hxC) | hxκ
    · exact Or.inl hxX
    · exact Or.inr (hκ0 x (hCσL hxC) |>.elim fun p hp => ⟨p, ⟨by rw [hp.1.1]; exact hxC,
        hp.1.2⟩, hp.2⟩)
    · exact Or.inr hxκ
  · intro x hx
    rcases hC₁b hx with (hxX | hxC) | hxκ
    · exact Or.inl hxX
    · exact Or.inr (hκ0 x (hCτL hxC) |>.elim fun p hp => ⟨p, ⟨by rw [hp.1.1]; exact hxC,
        hp.1.2⟩, hp.2⟩)
    · exact Or.inr hxκ
  · rcases hC₁Z j hx with (hxX | hxC) | hxκ
    · exact Or.inl hxX
    · exact Or.inr (hκ0 x (hCτL hxC) |>.elim fun p hp => ⟨p, ⟨by rw [hp.1.1]; exact hxC,
        hp.1.2⟩, hp.2⟩)
    · exact Or.inr hxκ
  · refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨hYC₃ (Or.inl hy), hCσΛ hy⟩
    rcases hC₃σ ⟨hy.1, hΛσσ hy.2⟩ with h | h
    · exact h
    · exact hYCσ ⟨hy.2, hCτΛ h⟩
  · refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨hYC₃ (Or.inr hy), hCτΛ hy⟩
    rcases hC₃τ ⟨hy.1, hΛττ hy.2⟩ with h | h
    · exact hYCτ ⟨hCσΛ h, hy.2⟩
    · exact h
  · have := hC₃T (Fin.natAdd 2 j)
    rwa [hT', Fin.append_right] at this

end Weber

end TopComb.HW
