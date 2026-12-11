module

public import TopComb.MW.LinearFrame.Model
public import TopComb.Homotopy.Cube
public import TopComb.PLMfd.PLEquiv
public import TopComb.PLMfd.Manifold
public import TopComb.PL.StrongGP
public import TauCeti.Topology.PL.Map

@[expose] public section

/-!
# `SurgeryData` (straightened coordinates) and the target statement of LML-F

One surgery step of the cone-building (PL-B route, `r ≥ 3`), **in straightened coordinates**: the
ambient ball `B` is identified with `[-1,1]^{n_r} × ℝ^c` (`c = d − n_r`) by a PL homeomorphism `Ψ`
such that

* the fixed (largest) sheet is `σ = [-1,1]^{n_r} × 0`;
* the slicing chart is the identity: on `[-1,1]^{n_r} × U` the moving sheet is literally
  `σᵢ ∩ ([-1,1]^{n_r} × U) = M × U` (exact verticality, `M = Mᵢ`).

`Ψ` is the Zeeman chart `B ≅ σ × I^c` (unknotting, U1), followed by `σ ≅ I^{n_r}` and the slicing
homeomorphism (`SlicingStmt`) extended over the whole ball by radial interpolation. That reduction
is **not** in this file. All conclusions of LML-F (preimages, embeddings, disjointness) are
invariant under `Ψ`, so LML-F may be stated here.

* `TopComb.MW.LinearFrame.SurgeryData d nᵢ nr k`: the moving sheet `fᵢ` on `[-1,1]^{nᵢ}` (PL, injective,
  proper) with values in `[-1,1]^{n_r} × [-1,1]^{d − n_r}`, the vertical slab `U`, `M` (a PL
  `m′`-manifold in `[-1,1]^{n_r}`), the other sheets (compact, of dimension `≤ d − k − 3`), the
  obstacle `Ξ ⊆ σ` (`Z`, the partial cone, the other double-point manifolds; compact, of dimension
  `≤ n_r − k − 3`), the traces `others ∩ σᵢ` (dimension `≤ nᵢ − k − 3`), and the `k`-sphere `u`
  in `M ∩ int I^{n_r}` to be surgered.

  `M` has empty interior in `ℝ^{n_r}`, so `u` maps into `M ∩ int I^{n_r}`; `others` and `Ξ`
  carry dimension bounds, and the ambient ball is explicit. The dimension
  fields are the general-position inputs the construction uses: `D̄` (dim `k + 2`) misses the other
  sheets (`k + 2 + nⱼ < d`); `D_Q` (dim `k + 1`) and its collar miss `Ξ` inside `σ`
  (`dim Ξ + k + 2 < n_r`). They hold at every level: the other sheets have `nⱼ + w + 3 ≤ d`,
  `k ≤ w`; `Z` and the partial cone have dim `≤ w + 1` (`ConeBuildStmt`: `DimLE (C i) (w+1)`);
  the other double-point manifolds have dim `nⱼ + n_r − d`.
* `TopComb.MW.LinearFrame.LMLFConclusion D Θ ΘQ ψ ρ`: (Θ1)–(Θ4) on the truncated model box `V₀′`
  (`TopComb.MW.LinearFrame.Model`, swap bottom `s₀ = −¼`). The (Θ2) twist `ρ` is a PL homeomorphism of the
  core sphere `∂[-1,1]^{k+1}`: killing `u ∘ ρ` kills `u`.
* `TopComb.MW.LinearFrame.LMLFStmt k`: **LML-F** for one `k`, as a `Prop` (**not proved here**).
  It is what `LML(k)` delivers.

Model coordinates `(s, x, y, a, b)`: `x ∈ ℝ^{k+1}`, `y ∈ ℝ^{q′}`, `q′ = nᵢ + n_r − d − k`,
`a ∈ ℝ^{c−1}`, `b ∈ ℝ^β`, `β = d − nᵢ − 1`. `σ`-coordinates are `(x, y, b)` through `Θ_Q`; the
vertical directions `(s, a)` go to `ℝ^c` through a linear `ψ`.
-/

namespace TopComb.MW.LinearFrame

open Set Metric Model

/-- The data of one surgery step in straightened coordinates (`χ = id`). -/
structure SurgeryData (d ni nr k : ℕ) where
  /-- The excess of the level. -/
  w : ℕ
  /-- The moving sheet, on the cube `[-1,1]^{nᵢ}`. -/
  fi : (Fin ni → ℝ) → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)
  /-- The other sheets (`j ≠ i, r`), as a set. -/
  others : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  /-- The obstacle: `Z`, the partial cone, the other double-point manifolds. -/
  Ξ : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  /-- The vertical slab directions, a neighbourhood of `0`. -/
  U : Set (Fin (d - nr) → ℝ)
  /-- `Mᵢ = σᵢ ∩ σ`, in `σ = [-1,1]^{n_r}`. -/
  M : Set (Fin nr → ℝ)
  /-- The `k`-sphere to be surgered, in `σ`-coordinates. -/
  u : (Fin (k + 1) → ℝ) → Fin nr → ℝ
  fi_pl : TauCeti.IsPiecewiseAffineOn fi (Cube ni)
  fi_inj : InjOn fi (Cube ni)
  /-- `fᵢ` is proper: it maps the cube into the ambient cube, and exactly its boundary to the
  boundary. -/
  fi_maps : MapsTo fi (Cube ni) (closedBall 0 1)
  fi_proper : ∀ x ∈ Cube ni, fi x ∈ sphere 0 1 ↔ x ∈ CubeBd ni
  /-- `M` is a PL `m′`-manifold in the fixed sheet's cube (its boundary lies on `∂[-1,1]^{n_r}`,
  by properness and exact verticality). -/
  M_sub : M ⊆ Cube nr
  M_mfd : IsPLManifold (ni + nr - d) M
  U_nhds : U ∈ nhds (0 : Fin (d - nr) → ℝ)
  /-- **Exact verticality** (`χ = id`): `σᵢ ∩ ([-1,1]^{n_r} × U) = M × U`. -/
  vert : ∀ p ∈ Cube nr, ∀ t ∈ U, (p, t) ∈ fi '' Cube ni ↔ p ∈ M
  /-- The traces of the other sheets on `σ`, in `σ`-coordinates. In the global sliced chart the
  other moving sheets are vertical on the slab too (`σⱼ ∩ slab = Mⱼ × U`), so the slab does
  **not** miss them (`Disjoint (Cube nr ×ˢ U) others` fails there). -/
  Mo : Set (Fin nr → ℝ)
  /-- On the slab, the other sheets are exactly vertical over `Mo`. -/
  others_slab : others ∩ (Cube nr ×ˢ U) = Mo ×ˢ U
  /-- Their traces on `σ` belong to the obstacle. -/
  Mo_Ξ : Mo ×ˢ ({0} : Set (Fin (d - nr) → ℝ)) ⊆ Ξ
  /-- The other sheets are compact, of dimension `≤ d − k − 3` (`k + 2 + nⱼ < d`). -/
  others_cpt : IsCompact others
  others_dim : TopComb.DimLE others ((d : ℤ) - k - 3)
  /-- The traces of the other sheets on the moving sheet have dimension `≤ nᵢ − k − 3`
  (`nᵢ + nⱼ − d ≤ nᵢ − k − 3`): the disc `D″_P ⊆ σᵢ` and the lid of the model avoid them (without
  it, `others := σᵢ − (slab nbhd)` makes `LMLFStmt` false). Only inside the open ball `ball 0 1`:
  general position (`GenPosFamStmt`, the sheet-pair clause of `SlicedConfig.GenPos`) bounds multiple
  points only there; on the sphere the traces `∂σᵢ ∩ ∂σⱼ` are fixed data. The model lies in
  `ball 0 1`, so `D″_P` and the lid only need to avoid the traces inside it. -/
  others_i : TopComb.DimLE (others ∩ fi '' Cube ni ∩ ball 0 1) ((ni : ℤ) - k - 3)
  /-- The obstacle lies in `σ`, is compact, of dimension `≤ n_r − k − 3`. (It contains the traces
  `Mo × 0` of the other sheets on `σ`, `Mo_Ξ`.) -/
  Ξ_sub : Ξ ⊆ Cube nr ×ˢ {0}
  Ξ_cpt : IsCompact Ξ
  Ξ_dim : TopComb.DimLE Ξ ((nr : ℤ) - k - 3)
  /-- `u` is a PL embedding of `∂[-1,1]^{k+1}` into `int M`, missing `Ξ`. -/
  u_pl : TauCeti.IsPiecewiseAffineOn u (CubeBd (k + 1))
  u_inj : InjOn u (CubeBd (k + 1))
  u_mem : MapsTo u (CubeBd (k + 1)) (M ∩ ball 0 1)
  u_Ξ : Disjoint ((fun x => (u x, (0 : Fin (d - nr) → ℝ))) '' CubeBd (k + 1)) Ξ
  /-- The level's dimension hypotheses: Whitney range and `k ≤ w`. -/
  whitney_i : ni + w + 3 ≤ d
  whitney_r : nr + w + 3 ≤ d
  k_le : k ≤ w
  pair : d + k ≤ ni + nr
  /-- The ambient (fixed) sheet is the largest (`TopComb.MW.LinearFrame.Ordering`). -/
  ni_le : ni ≤ nr

namespace SurgeryData

variable {d ni nr k : ℕ}

/-- `q′ = nᵢ + n_r − d − k`, the codimension of the `k`-sphere in `Mᵢ`. -/
abbrev q' (_ : SurgeryData d ni nr k) : ℕ := ni + nr - d - k
/-- `c − 1 = d − n_r − 1`, the `a`-directions. -/
abbrev ca (_ : SurgeryData d ni nr k) : ℕ := d - nr - 1
/-- `β = d − nᵢ − 1`, the `b`-directions. -/
abbrev β (_ : SurgeryData d ni nr k) : ℕ := d - ni - 1

/-- The model point type of the data. -/
abbrev ModelPt (D : SurgeryData d ni nr k) := Pt k D.q' D.ca D.β

/-- `σ`-part `(x, y, b)` of a model point. -/
abbrev qPart {D : SurgeryData d ni nr k} (z : D.ModelPt) :
    (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) := (z.x, z.y, z.b)

/-- Vertical part `(s, a)` of a model point. -/
abbrev uPart {D : SurgeryData d ni nr k} (z : D.ModelPt) : ℝ × (Fin D.ca → ℝ) := (z.s, z.a)

/-- **On the slab, avoiding the other sheets reduces to avoiding the obstacle**:
a point `(p, t)` of the slab over a `p` with `(p, 0) ∉ Ξ` is not on another sheet. -/
theorem not_mem_others_of_slab (D : SurgeryData d ni nr k) {p : Fin nr → ℝ}
    {t : Fin (d - nr) → ℝ} (hp : p ∈ Cube nr) (ht : t ∈ D.U) (hpΞ : (p, 0) ∉ D.Ξ) :
    (p, t) ∉ D.others := by
  intro h
  have hmem : (p, t) ∈ D.others ∩ (Cube nr ×ˢ D.U) := ⟨h, hp, ht⟩
  rw [D.others_slab] at hmem
  exact hpΞ (D.Mo_Ξ ⟨hmem.1, rfl⟩)

end SurgeryData

/-- The truncated model box `V₀′ = {−½ ≤ s ≤ 4, |x| ≤ 2, |y| ≤ 2, |a| ≤ 2, |b| ≤ 1}`. -/
def modelBox (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {z | -1 / 2 ≤ z.s ∧ z.s ≤ 4 ∧ ‖z.x‖ ≤ 2 ∧ ‖z.y‖ ≤ 2 ∧ ‖z.a‖ ≤ 2 ∧ ‖z.b‖ ≤ 1}

/-- The slab `{s ≤ ½}` of the model box, where `Θ` is fiberwise. -/
def modelSlab (k q ca β : ℕ) : Set (Pt k q ca β) := modelBox k q ca β ∩ {z | z.s ≤ 1 / 2}

/-- The shrunk vertical directions `U₁ = [−⅛, ⅛] × I_{1/2}` after the swap. -/
def U1 (ca : ℕ) : Set (ℝ × (Fin ca → ℝ)) := {p | |p.1| ≤ 1 / 8 ∧ ‖p.2‖ ≤ 1 / 2}

/-- **(Θ1)–(Θ4)** for a candidate local model `Θ` (straightened coordinates), with
`Θ_Q` the `σ`-side box map, `ψ` the linear map onto the vertical directions, and `ρ` the (Θ2) twist
of the core sphere. -/
def LMLFConclusion {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    (Θ : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ))
    (ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ)
    (ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ)
    (ρ : PLEquiv (CubeBd (k + 1)) (CubeBd (k + 1))) : Prop :=
  let V := modelBox k D.q' D.ca D.β
  TauCeti.IsPiecewiseAffineOn Θ V ∧ InjOn Θ V ∧
  -- the model lies in the open ambient cube (properness of the swap)
  Θ '' V ⊆ ball 0 1 ∧
  -- (Θ1) exact preimages; the model misses the other sheets and the obstacle
  (∀ z ∈ V, Θ z ∈ D.fi '' Cube ni ↔ z ∈ P0 k D.q' D.ca D.β) ∧
  (∀ z ∈ V, Θ z ∈ Cube nr ×ˢ {0} ↔ z ∈ Q0 k D.q' D.ca D.β) ∧
  Disjoint (Θ '' V) (D.others ∪ D.Ξ) ∧
  -- (Θ2) the core sphere is `u ∘ ρ`
  (∀ x : CubeBd (k + 1), Θ (0, (x : Fin (k + 1) → ℝ), 0, 0, 0) =
    (D.u (ρ.toHomeomorph x : Fin (k + 1) → ℝ), 0)) ∧
  -- (Θ3) fiberwise on the slab (the chart is the identity)
  TauCeti.IsPiecewiseAffineOn ΘQ {p | ‖p.1‖ ≤ 2 ∧ ‖p.2.1‖ ≤ 2 ∧ ‖p.2.2‖ ≤ 1} ∧
  (∀ z ∈ modelSlab k D.q' D.ca D.β, ΘQ (SurgeryData.qPart z) ∈ Cube nr ∧
    ψ (SurgeryData.uPart z) ∈ D.U ∧
    Θ z = (ΘQ (SurgeryData.qPart z), ψ (SurgeryData.uPart z))) ∧
  -- (Θ4) (R1) the up region does not re-enter the shrunk slab
  Disjoint (Θ '' (V ∩ {z | 1 / 2 ≤ z.s})) (Cube nr ×ˢ (ψ '' U1 D.ca))

/-- **The slab part of `Disjoint (Θ '' V) others`**: if `Θ` is `ΘQ × ψ` on the slab (Θ3) and the
model misses the obstacle, then the slab part of the model misses the other sheets. (Off the slab,
the other sheets are avoided by general position: `others_dim`, `others_i`.) -/
theorem slab_not_mem_others {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    {Θ : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
    {ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ}
    {ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ}
    (hΘ3 : ∀ z ∈ modelSlab k D.q' D.ca D.β, ΘQ (SurgeryData.qPart z) ∈ Cube nr ∧
      ψ (SurgeryData.uPart z) ∈ D.U ∧ Θ z = (ΘQ (SurgeryData.qPart z), ψ (SurgeryData.uPart z)))
    (hΞ : ∀ z ∈ modelBox k D.q' D.ca D.β, Θ z ∉ D.Ξ) :
    ∀ z ∈ modelSlab k D.q' D.ca D.β, Θ z ∉ D.others := by
  intro z hz
  obtain ⟨hQ, hU, hΘ⟩ := hΘ3 z hz
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hz
  -- the point of the slab with the same `σ`-part and zero vertical part
  set z' : D.ModelPt := (0, z.x, z.y, 0, z.b)
  have hz' : z' ∈ modelSlab k D.q' D.ca D.β :=
    ⟨⟨by norm_num, by norm_num, h3, h4, by simp [z', Pt.a], h6⟩, by show (0 : ℝ) ≤ 1 / 2; norm_num⟩
  obtain ⟨-, -, hΘ'⟩ := hΘ3 z' hz'
  have hψ0 : ψ (SurgeryData.uPart z') = 0 := by
    show ψ (0, 0) = 0
    rw [show ((0 : ℝ), (0 : Fin D.ca → ℝ)) = 0 from rfl, map_zero]
  rw [hψ0] at hΘ'
  have hnot : (ΘQ (SurgeryData.qPart z), (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ := by
    have := hΞ z' hz'.1
    rwa [hΘ'] at this
  rw [hΘ]
  exact D.not_mem_others_of_slab hQ hU hnot

/-- **LML-F** for surgery dimension `k` (straightened coordinates): every surgery step has a
fiberwise local model. **Interface; not proved.** It is what `LML(k)` delivers. -/
def LMLFStmt (k : ℕ) : Prop :=
  ∀ {d ni nr : ℕ} (D : SurgeryData d ni nr k), ∃ Θ ΘQ ψ ρ, LMLFConclusion D Θ ΘQ ψ ρ

end TopComb.MW.LinearFrame
