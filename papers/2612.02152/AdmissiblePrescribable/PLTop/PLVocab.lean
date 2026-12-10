module

public import AdmissiblePrescribable.PL.StrongGP
public import TauCeti.Topology.PL.Map
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Vocabulary for the PL inputs of Thm 6.1

The PL proof of [paper, Thm. 6.1] (see `docs/routes.tex`) uses a strengthened form of the surgery
and Whitney lemmas of [AMSW21, Lem. 2.1] and standard results of Rourke–Sanderson [RS72]. This
file fixes the words those statements are made of. The statements themselves are in
`PLTop/SurgeryInputs.lean`, `PLTop/ConeNbhdInput.lean`, `PLTop/Surgery/Statement.lean` and
`PLTop/Whitney/Statement.lean`; all of them are proved.

PL maps are TauCeti's `TauCeti.IsPiecewiseAffineOn f S`: `S` is covered by finitely many convex
polyhedra, on each of which `f` agrees with a continuous affine map.

* `unitCube k = [0,1]^k ⊆ ℝ^k`.
* `IsPLBall k B` (`B ⊆ ℝ^k`, full-dimensional): `B` is the image of `unitCube k` under a map that is
  PL and injective on `unitCube k`, and that map takes the interior of the cube onto the interior of
  `B`. The last clause is invariance of domain; it is part of the definition so that boundaries of
  balls are their topological frontiers.
* `IsPLBallIn k B` (`B ⊆ ℝ^m`): an embedded PL `k`-ball, the image of `unitCube k` under a map
  that is PL and injective on `unitCube k`.
* `IsProperInto F b U`: `F` maps `b` into `U`, and exactly the frontier of `b` to the frontier of
  `U`. For a full-dimensional ball `b ⊆ ℝ^p` and `U ⊆ ℝ^d` this is the usual notion of a proper
  map of manifolds with boundary (`F⁻¹(∂U) = ∂b`).
* `IsAffineChart F u A`: `F` agrees with the affine map `A` near `u`, and `A` has injective linear
  part. `IsAffineAlong F b S A`: `F` agrees with `A` near every point of `b` mapped into `S`.
* `selfIntPts F b`: the points of `b` that share their image with another point of `b`.
* `IsPolyhedron S`: a finite union of convex polyhedra. `IsPolytopeLE C n`: `C` is a compact
  convex polyhedron whose affine span has dimension `≤ n` (a *cell of dimension `≤ n`*).
  `IsPieceInjOn h A`: `h` is injective on each piece of a finite cover of `A` by convex polyhedra
  (non-degenerate on `A`, as in the relative general-position theorems).
* `sign₂ A B`: the 2-intersection sign `sign det [A | B]` of two transverse sheets of
  complementary dimensions, with linear parts `A`, `B`.
* `intOr A B α β`: the intersection orientation at a transverse intersection of sheets with linear
  parts `A : ℝ^p → ℝ^d` and `B : ℝ^q → ℝ^d`, for a frame `A ∘ α = B ∘ β` of the intersection
  (`k = p + q - d`): the sign of `det [(β; α) | Mᵀ]` with `M = [B | -A]`. This is the orientation
  of `ker M = {(β v, α v)}` induced by the orientations of `ℝ^{q+p}` and `ℝ^d` (the columns of
  `Mᵀ` map to a positive basis of `ℝ^d`, because `M Mᵀ` is positive definite).
* General position, with dimensions counted cell by cell:
  * `GPOn C n h W`: for cells `C k` of dimension `≤ n k`, every set of `m ≥ 2` pairwise distinct
    points `zⱼ ∈ C (kⱼ) ∩ W` with a common image under `h` has dimension
    `≤ ∑ⱼ n (kⱼ) - (m - 1) d` (`multiSet`). For the faces of a complex this is `IsStrongGP`
    (`isStrongGP_iff_gpOn`).
  * `GPRel b F C n Z W`: `F` on a full-dimensional ball `b ⊆ ℝ^p` is in general position relative
    to the background `Z` on the cells: `a ≥ 1` distinct points of `b` and `c` distinct points
    `zⱼ ∈ C (kⱼ) ∩ W` (`a + c ≥ 2`) with a common image form a set of dimension
    `≤ a p + ∑ⱼ n (kⱼ) - (a + c - 1) d` (`relMultiSet`). The set `W` leaves out the part of the
    background that the move replaces.

Orientation conventions are immaterial: the proof only compares `sign₂` (resp. `intOr`) at two
points with the same dimensions, and any other convention multiplies both by the same sign.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-! ### Cubes and balls -/

/-- The unit cube `I^k = [0,1]^k`. -/
def unitCube (k : ℕ) : Set (Fin k → ℝ) :=
  Icc 0 1

theorem isCompact_unitCube (k : ℕ) : IsCompact (unitCube k) :=
  isCompact_Icc

theorem convex_unitCube (k : ℕ) : Convex ℝ (unitCube k) :=
  convex_Icc 0 1

theorem unitCube_eq_pi (k : ℕ) : unitCube k = univ.pi fun _ : Fin k => Icc (0 : ℝ) 1 :=
  (pi_univ_Icc 0 1).symm

theorem interior_unitCube (k : ℕ) :
    interior (unitCube k) = univ.pi fun _ : Fin k => Ioo (0 : ℝ) 1 := by
  rw [unitCube_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Icc]

theorem mem_interior_unitCube {k : ℕ} {u : Fin k → ℝ} :
    u ∈ interior (unitCube k) ↔ ∀ i, 0 < u i ∧ u i < 1 := by
  rw [interior_unitCube]
  simp

/-- `B ⊆ ℝ^k` is a (full-dimensional) PL `k`-ball: the image of `unitCube k` under a map that is PL
and injective on `unitCube k`, taking the interior of the cube onto the interior of `B`. -/
def IsPLBall (k : ℕ) (B : Set (Fin k → ℝ)) : Prop :=
  ∃ φ : (Fin k → ℝ) → Fin k → ℝ, TauCeti.IsPiecewiseAffineOn φ (unitCube k) ∧
    InjOn φ (unitCube k) ∧ φ '' unitCube k = B ∧ φ '' interior (unitCube k) = interior B

/-- `B ⊆ ℝ^m` is an embedded PL `k`-ball: the image of `unitCube k` under a map that is PL and
injective on `unitCube k`. -/
def IsPLBallIn (k : ℕ) {m : ℕ} (B : Set (Fin m → ℝ)) : Prop :=
  ∃ φ : (Fin k → ℝ) → Fin m → ℝ, TauCeti.IsPiecewiseAffineOn φ (unitCube k) ∧
    InjOn φ (unitCube k) ∧ φ '' unitCube k = B

/-- `F` is proper from `b` into `U`: it maps `b` into `U`, and a point of `b` goes to the frontier
of `U` exactly when it lies on the frontier of `b`. -/
def IsProperInto {p d : ℕ} (F : (Fin p → ℝ) → Fin d → ℝ) (b : Set (Fin p → ℝ))
    (U : Set (Fin d → ℝ)) : Prop :=
  MapsTo F b U ∧ ∀ u ∈ b, (F u ∈ frontier U ↔ u ∈ frontier b)

/-- `F` agrees with the affine map `A` near `u`, and `A` has injective linear part. -/
def IsAffineChart {p d : ℕ} (F : (Fin p → ℝ) → Fin d → ℝ) (u : Fin p → ℝ)
    (A : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) : Prop :=
  (∀ᶠ v in 𝓝 u, F v = A v) ∧ Function.Injective A.linear

/-- `F` agrees with the affine map `A` near every point of `b` that it maps into `S`. -/
def IsAffineAlong {p d : ℕ} (F : (Fin p → ℝ) → Fin d → ℝ) (b : Set (Fin p → ℝ))
    (S : Set (Fin d → ℝ)) (A : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) : Prop :=
  ∀ u ∈ b, F u ∈ S → ∀ᶠ v in 𝓝 u, F v = A v

/-- The self-intersection set of `F` on `b`: points of `b` sharing their image with another point
of `b`. -/
def selfIntPts {p d : ℕ} (F : (Fin p → ℝ) → Fin d → ℝ) (b : Set (Fin p → ℝ)) :
    Set (Fin p → ℝ) :=
  {u | u ∈ b ∧ ∃ u' ∈ b, u' ≠ u ∧ F u' = F u}

theorem IsPLBall.isCompact {k : ℕ} {B : Set (Fin k → ℝ)} (h : IsPLBall k B) : IsCompact B := by
  obtain ⟨φ, hφ, -, rfl, -⟩ := h
  exact (isCompact_unitCube k).image_of_continuousOn hφ.continuousOn

theorem IsPLBallIn.isCompact {k m : ℕ} {B : Set (Fin m → ℝ)} (h : IsPLBallIn k B) :
    IsCompact B := by
  obtain ⟨φ, hφ, -, rfl⟩ := h
  exact (isCompact_unitCube k).image_of_continuousOn hφ.continuousOn

/-! ### Polyhedra and cells -/

/-- A polyhedron: a finite union of convex polyhedra. -/
def IsPolyhedron {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (S : Set E) :
    Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧ S = ⋃ i, C i

/-- `h` is non-degenerate on `A`: `A` is covered by finitely many convex polyhedra, on each of
which `h` is injective (on the points of `A`). -/
def IsPieceInjOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (h : E → F) (A : Set E) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧ A ⊆ ⋃ i, C i ∧
    ∀ i, InjOn h (A ∩ C i)

/-- A cell of dimension `≤ n`: a compact convex polyhedron whose affine span has dimension
`≤ n`. -/
def IsPolytopeLE {M : ℕ} (C : Set (Fin M → ℝ)) (n : ℕ) : Prop :=
  TauCeti.IsConvexPolyhedron C ∧ IsCompact C ∧ finrank ℝ (vectorSpan ℝ C) ≤ n

/-! ### Signs and orientations -/

/-- The 2-intersection sign of two transverse sheets of complementary dimensions `p + q = d` with
linear parts `A` and `B`: the sign of `det [A | B]` (`0` if `p + q ≠ d`). -/
def sign₂ {p q d : ℕ} (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) :
    ℤ :=
  if h : p + q = d then
    ((SignType.sign ((Matrix.fromCols (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)).submatrix
      id (finSumFinEquiv.symm ∘ Fin.cast h.symm)).det : SignType) : ℤ)
  else 0

/-- The intersection orientation at a transverse intersection of sheets with linear parts
`A : ℝ^p → ℝ^d` and `B : ℝ^q → ℝ^d`, for the frame `A ∘ α = B ∘ β` of the intersection: the sign
of `det [(β; α) | Mᵀ]` with `M = [B | -A]` (`0` unless `k + d = q + p`). -/
def intOr {p q k d : ℕ} (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (α : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ) (β : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ) : ℤ :=
  if h : k + d = q + p then
    ((SignType.sign ((Matrix.fromBlocks (LinearMap.toMatrix' β) (LinearMap.toMatrix' B).transpose
      (LinearMap.toMatrix' α) (-(LinearMap.toMatrix' A).transpose)).submatrix finSumFinEquiv.symm
      (finSumFinEquiv.symm ∘ Fin.cast h.symm)).det : SignType) : ℤ)
  else 0

/-! ### General position, cell by cell -/

section GP

variable {M d : ℕ} {ι : Type*}

/-- The `m`-fold points of `h` on the cells `C (k₁), …, C (k_m)`, restricted to `W`: tuples of
pairwise distinct points `zⱼ ∈ C (kⱼ) ∩ W` with a common image. -/
def multiSet (C : ι → Set (Fin M → ℝ)) (h : (Fin M → ℝ) → Fin d → ℝ) (W : Set (Fin M → ℝ))
    {m : ℕ} (k : Fin m → ι) : Set (Fin m → Fin M → ℝ) :=
  {z | (∀ j, z j ∈ C (k j) ∧ z j ∈ W) ∧ Function.Injective z ∧ ∀ j l, h (z j) = h (z l)}

/-- `h` is in general position on the points of `W` of the cells `C k` (of dimension `≤ n k`):
its `m`-fold point sets (`m ≥ 2`) have dimension at most `∑ⱼ n (kⱼ) - (m - 1) d`. -/
def GPOn (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ) (h : (Fin M → ℝ) → Fin d → ℝ)
    (W : Set (Fin M → ℝ)) : Prop :=
  ∀ (m : ℕ) (k : Fin m → ι), 2 ≤ m →
    DimLE (multiSet C h W k) (∑ j, (n (k j) : ℤ) - ((m : ℤ) - 1) * d)

theorem multiSet_mono {C : ι → Set (Fin M → ℝ)} {h : (Fin M → ℝ) → Fin d → ℝ}
    {W W' : Set (Fin M → ℝ)} (hW : W ⊆ W') {m : ℕ} (k : Fin m → ι) :
    multiSet C h W k ⊆ multiSet C h W' k := fun _ hz =>
  ⟨fun j => ⟨(hz.1 j).1, hW (hz.1 j).2⟩, hz.2⟩

theorem GPOn.mono {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ} {h : (Fin M → ℝ) → Fin d → ℝ}
    {W W' : Set (Fin M → ℝ)} (hgp : GPOn C n h W') (hW : W ⊆ W') : GPOn C n h W :=
  fun m k hm => (hgp m k hm).mono (multiSet_mono hW k) le_rfl

variable {p : ℕ}

/-- The multiple points of `F` on `b` (`a` of them, pairwise distinct) together with `c` pairwise
distinct points `zⱼ ∈ C (kⱼ) ∩ W` of the background `Z`, all with one common image. -/
def relMultiSet (b : Set (Fin p → ℝ)) (F : (Fin p → ℝ) → Fin d → ℝ) (C : ι → Set (Fin M → ℝ))
    (Z : (Fin M → ℝ) → Fin d → ℝ) (W : Set (Fin M → ℝ)) (a : ℕ) {c : ℕ} (k : Fin c → ι) :
    Set ((Fin a → Fin p → ℝ) × (Fin c → Fin M → ℝ)) :=
  {w | (∀ i, w.1 i ∈ b) ∧ Function.Injective w.1 ∧ (∀ j, w.2 j ∈ C (k j) ∧ w.2 j ∈ W) ∧
    Function.Injective w.2 ∧ (∀ i i', F (w.1 i) = F (w.1 i')) ∧ ∀ i j, F (w.1 i) = Z (w.2 j)}

/-- `F` on the full-dimensional ball `b ⊆ ℝ^p` is in general position relative to the background
`Z` on the points of `W` of the cells `C k` (of dimension `≤ n k`): for `a ≥ 1` points of `b` and
`c` background points (`a + c ≥ 2`), the multiple-point set has dimension at most
`a p + ∑ⱼ n (kⱼ) - (a + c - 1) d`. -/
def GPRel (b : Set (Fin p → ℝ)) (F : (Fin p → ℝ) → Fin d → ℝ) (C : ι → Set (Fin M → ℝ))
    (n : ι → ℕ) (Z : (Fin M → ℝ) → Fin d → ℝ) (W : Set (Fin M → ℝ)) : Prop :=
  ∀ (a c : ℕ) (k : Fin c → ι), 1 ≤ a → 2 ≤ a + c →
    DimLE (relMultiSet b F C Z W a k)
      ((a : ℤ) * p + ∑ j, (n (k j) : ℤ) - ((a : ℤ) + c - 1) * d)

end GP

/-! ### Strong general position is general position on the faces -/

variable {N d : ℕ}

/-- `IsStrongGP` is `GPOn` for the faces of `K`, with `dim ρ = #ρ - 1`. -/
theorem isStrongGP_iff_gpOn (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    IsStrongGP K f ↔ GPOn (fun ρ : K.faces => face (ρ : Finset (Fin (N + 1))))
      (fun ρ => Finset.card (ρ : Finset (Fin (N + 1))) - 1) f univ := by
  have hcast : ∀ ρ ∈ K.faces, ((Finset.card ρ - 1 : ℕ) : ℤ) = (Finset.card ρ : ℤ) - 1 :=
    fun ρ hρ => by
      have := (K.nonempty_of_mem _ hρ).card_pos
      omega
  have hset : ∀ {m : ℕ} (k : Fin m → K.faces),
      multiSet (fun ρ : K.faces => face (ρ : Finset (Fin (N + 1)))) f univ k =
        coinSet f fun j => (k j : Finset (Fin (N + 1))) := fun k => by
    ext z
    simp [multiSet, coinSet]
  constructor
  · intro hgp m k hm
    rw [hset]
    have h := hgp m (fun j => (k j : Finset (Fin (N + 1)))) hm fun j => (k j).2
    convert h using 2
    exact Finset.sum_congr rfl fun j _ => hcast _ (k j).2
  · intro hgp m ρ hm hρ
    have h := hgp m (fun j => ⟨ρ j, hρ j⟩) hm
    rw [hset] at h
    convert h using 2
    exact (Finset.sum_congr rfl fun j _ => hcast _ (hρ j)).symm

end AdmissiblePrescribable
