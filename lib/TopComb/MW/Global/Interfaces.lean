module

public import TopComb.Prescribable.Inputs
public import TopComb.PL.StrongGP
public import TopComb.PL.Cochain
public import TauCeti.Topology.PL.Map
public import TopComb.Homotopy.Cube
public import TopComb.Homotopy.OffDiag

@[expose] public section

/-!
# Interface statements of the globalization

The globalization ([Sk17] = Skopenkov, arXiv:1704.00143v5, Thm 4.1 with `E₀ = ∅`, `E₁ = Π`) is
proved in `TopComb.MW.Global` against the statements of this file, which other parts of the
library prove:

* `LocalDisjunctionStmt`, `LocalRealizationStmt` (the local theorems): [Sk17, Thms 1.3, 3.2] for
  disks, in the cube model. Both are parametrized by a class `Reg` of families of maps
  (`FamilyClass`), so that the PL pairing (`Reg` = PL) and the continuous pairing
  (`Reg` = everything) are both covered: local disjunction returns a `Reg` family, local
  realization accepts one.
* low connectivity (homotopy theory): proved, `TopComb.lowConnStmt` (`TopComb.Homotopy.LowConn`);
  its form for products of cubes is `lowConnProd` (`TopComb.MW.Global.LowConnProd`).
* `BallLemmaStmt` (PL topology, the Ball package `TopComb.MW.Global.Ball`): [Sk17, Lem 4.2] in
  use-site form (BallLemma♭ with the annulus model and a PL parametrization of the disks).

**The cube model.** `Cube m = closedBall 0 1` in `Fin m → ℝ` with the sup norm, a PL ball with
boundary `sphere 0 1` (empty for `m = 0`). For `n : Fin r → ℕ`, the product `N^× = ∏ᵢ Cube (n i)`
is the closed unit ball `CubeProd n` of the sup-normed space `(i : Fin r) → Fin (n i) → ℝ`, and its
boundary `∂N^×` (some coordinate on the boundary of its cube) is the unit sphere.

**Properness.** The local theorems return *proper* maps and homotopies (interior to interior).
The use site needs properness of every intermediate map; the proofs get it from their
constructions, which modify maps in the interior only.
-/

namespace TopComb.MW

open Set Metric Topology TopComb
open Finset (card)

/-! ### The cube model -/

/-- The model space `∏ᵢ ℝ^{nᵢ}` of a product of cubes, with the sup norm. -/
abbrev CubeSp {r : ℕ} (n : Fin r → ℕ) : Type := (i : Fin r) → Fin (n i) → ℝ

/-- `N^× = ∏ᵢ [-1,1]^{nᵢ}`, the closed unit ball of `CubeSp n`. -/
abbrev CubeProd {r : ℕ} (n : Fin r → ℕ) : Set (CubeSp n) := closedBall 0 1

/-- `∂N^×`, the unit sphere of `CubeSp n`. -/
abbrev CubeProdBd {r : ℕ} (n : Fin r → ℕ) : Set (CubeSp n) := sphere 0 1

/-- A family of maps of cubes `Fᵢ : ℝ^{nᵢ} → ℝ^d`. -/
abbrev CubeFamily (r d : ℕ) (n : Fin r → ℕ) : Type :=
  (i : Fin r) → (Fin (n i) → ℝ) → Fin d → ℝ

/-- `F^r (x₁, …, x_r) = (F₁ x₁, …, F_r x_r)`. -/
def tup {r d : ℕ} {n : Fin r → ℕ} (F : CubeFamily r d n) (x : CubeSp n) : Fin r → Fin d → ℝ :=
  fun i => F i (x i)

/-- `F = ⊔ Fᵢ : ⊔ [-1,1]^{nᵢ} → [-1,1]^d` is continuous and proper: `F⁻¹(∂) = ∂`. -/
def IsProperFamily {r d : ℕ} {n : Fin r → ℕ} (F : CubeFamily r d n) : Prop :=
  ∀ i, ContinuousOn (F i) (Cube (n i)) ∧ MapsTo (F i) (Cube (n i)) (Cube d) ∧
    ∀ u ∈ Cube (n i), (F i u ∈ sphere 0 1 ↔ u ∈ sphere 0 1)

/-- No `r`-fold point: `F N₁ ∩ ⋯ ∩ F N_r = ∅`. -/
def RFoldFree {r d : ℕ} {n : Fin r → ℕ} (F : CubeFamily r d n) : Prop :=
  ∀ x ∈ CubeProd n, ∃ i j, F i (x i) ≠ F j (x j)

/-- The metastable range [Sk17, (1.1.*)]: `rd ≥ n + nᵢ + 3` for every `i`. -/
def WhitneyRange (r d : ℕ) (n : Fin r → ℕ) : Prop :=
  ∀ i, ∑ j, n j + n i + 3 ≤ r * d

/-- A class of families of maps of cubes: everything (continuous pairing) or PL families (PL
pairing). -/
abbrev FamilyClass (r d : ℕ) : Type := ∀ n : Fin r → ℕ, CubeFamily r d n → Prop

/-- Every family of injective PL maps (PL embeddings of the cubes) belongs to the class. -/
def FamilyClass.HasPL {r d : ℕ} (Reg : FamilyClass r d) : Prop :=
  ∀ (n : Fin r → ℕ) (F : CubeFamily r d n),
    (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) → (∀ i, InjOn (F i) (Cube (n i))) →
      Reg n F

/-- The continuous pairing: every family. -/
def FamilyClass.all (r d : ℕ) : FamilyClass r d := fun _ _ => True

/-- The **P-fix pairing**: component `0` (the disk of smallest dimension, since the use site sorts
the dimensions) is a PL embedding. Local disjunction keeps it; local realization may use it. -/
def FamilyClass.pfix (r d : ℕ) : FamilyClass r d := fun n F =>
  ∀ i : Fin r, i.val = 0 → TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i)) ∧ InjOn (F i) (Cube (n i))

theorem FamilyClass.hasPL_all (r d : ℕ) : (FamilyClass.all r d).HasPL := fun _ _ _ _ => trivial

/-- The **PL pairing** for `r ≥ 3`: every component is PL on its cube. Local disjunction makes its
output PL by one relative PL approximation; local realization uses that the images are compact
polyhedra. -/
def FamilyClass.pl (r d : ℕ) : FamilyClass r d := fun n F =>
  ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))

theorem FamilyClass.hasPL_pl (r d : ℕ) : (FamilyClass.pl r d).HasPL := fun _ _ hpl _ => hpl

theorem FamilyClass.hasPL_pfix (r d : ℕ) : (FamilyClass.pfix r d).HasPL :=
  fun _ _ hpl hinj i _ => ⟨hpl i, hinj i⟩

/-! ### The local theorems -/

/-- **Local disjunction** [Sk17, Thm 1.3, "if" part] for disks, in the cube model. Let `F` be a
proper family of injective PL maps (proper PL embeddings of disks; the `r = 2`
proof keeps the smaller disk fixed and needs it embedded) in the metastable range with `w ≥ 0`, and let `F^r|∂N^×` extend over
`N^×` into `([-1,1]^d)^r − δ_r`. Then there is a proper family `F'` in `Reg`, equal to `F` on the
boundary, with no `r`-fold point. -/
def LocalDisjunctionStmt (r d : ℕ) (Reg : FamilyClass r d) : Prop :=
  ∀ n : Fin r → ℕ, 2 ≤ r → Monotone n → WhitneyRange r d n → (r - 1) * d ≤ ∑ i, n i →
  ∀ F : CubeFamily r d n, IsProperFamily F →
    (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) →
    (∀ i, InjOn (F i) (Cube (n i))) →
    (∃ G : CubeSp n → Fin r → Fin d → ℝ, ContinuousOn G (CubeProd n) ∧
      MapsTo G (CubeProd n) (OffDiag r d (Cube d)) ∧ EqOn G (tup F) (CubeProdBd n)) →
    ∃ F' : CubeFamily r d n, IsProperFamily F' ∧ Reg n F' ∧
      (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧ RFoldFree F'

/-- **Local realization** [Sk17, Thm 3.2 in the form of Thm 3.1] for disks, in the cube model.
Let `F₀` be a proper `r`-fold-free family in `Reg` in the metastable range with
`(r - 1)d ≤ n + 1` and codimension `≥ 3`, and `Ψ : N^× → ([-1,1]^d)^r − δ_r` with the boundary values of `F₀^r`. Then
there is a proper homotopy `F_t` of `F₀` fixed on the boundary, with `F₁` `r`-fold free, such that
`Ψ` and `F₁^r` agree along `F_t^r|∂N^×`: a homotopy `G` from `Ψ` to `F₁^r` in
`([-1,1]^d)^r − δ_r` that equals `F_t^r` on `∂N^×`. -/
def LocalRealizationStmt (r d : ℕ) (Reg : FamilyClass r d) : Prop :=
  ∀ n : Fin r → ℕ, 2 ≤ r → Monotone n → WhitneyRange r d n → (r - 1) * d ≤ ∑ i, n i + 1 →
    (∀ i, n i + 3 ≤ d) →
  ∀ F₀ : CubeFamily r d n, IsProperFamily F₀ → Reg n F₀ → RFoldFree F₀ →
  ∀ Ψ : CubeSp n → Fin r → Fin d → ℝ, ContinuousOn Ψ (CubeProd n) →
    MapsTo Ψ (CubeProd n) (OffDiag r d (Cube d)) → EqOn Ψ (tup F₀) (CubeProdBd n) →
    ∃ (F : ℝ → CubeFamily r d n) (G : ℝ → CubeSp n → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (n i) → ℝ) => F p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (n i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (F t) ∧ ∀ i, EqOn (F t i) (F₀ i) (sphere 0 1)) ∧
      (∀ i, EqOn (F 0 i) (F₀ i) (Cube (n i))) ∧ RFoldFree (F 1) ∧
      ContinuousOn (fun p : ℝ × CubeSp n => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd n) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd n) (OffDiag r d (Cube d)) ∧
        EqOn (G t) (tup (F t)) (CubeProdBd n)) ∧
      EqOn (G 0) Ψ (CubeProd n) ∧ EqOn (G 1) (tup (F 1)) (CubeProd n)

/-! ### The Ball Lemma -/

/-- The cell `σ^× = σ₁ × ⋯ × σ_r`. -/
def cellSet {N r : ℕ} (σ : Fin r → Finset (Fin (N + 1))) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | ∀ i, x i ∈ face (σ i)}

/-- **The output of the Ball Lemma** for a cell `σ` and a map `f` (BallLemma♭, with the annulus
model and the parametrization of the disks). With `Nᵢ = σᵢ ∩ f⁻¹β`:
* `β` is a ball, star-shaped about `q` with `closedBall q ρ ⊆ β`, with a homeomorphism
  `h : β ≅ [-1,1]^d` (inverse `h'`) that matches interiors;
* the `r`-fold set of `f` on `σ^×` lies in `int β` (4.2.2);
* `β` misses the faces of `K` that contain no `σᵢ` (open star, the use of (4.2.3));
* the annulus model `Λᵢ : σᵢ ≅ [-1,1]^{nᵢ}` (inverse `Λ'ᵢ`) carries `Nᵢ`, `int Nᵢ` and the
  relative boundary of `σᵢ` onto `closedBall 0 ½`, `ball 0 ½` and `sphere 0 1`;
* a parametrization `gᵢ : [-1,1]^{nᵢ} ≅ Nᵢ` (inverse `g'ᵢ`) matching interiors, with
  `h ∘ f ∘ gᵢ` PL (for local disjunction's PL hypothesis);
* `f` injective on each `Nᵢ`. -/
structure BallData {N d r : ℕ} (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin r → Finset (Fin (N + 1))) where
  /-- The ball. -/
  β : Set (Fin d → ℝ)
  /-- Its centre. -/
  q : Fin d → ℝ
  /-- The radius of a ball about `q` inside `β`. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ball_subset : closedBall q ρ ⊆ β
  star : ∀ y ∈ β, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap q y s ∈ β
  /-- `β ≅ [-1,1]^d`. -/
  h : (Fin d → ℝ) → Fin d → ℝ
  /-- Its inverse. -/
  h' : (Fin d → ℝ) → Fin d → ℝ
  h_cont : ContinuousOn h β
  h'_cont : ContinuousOn h' (Cube d)
  h_mapsTo : MapsTo h β (Cube d)
  h'_mapsTo : MapsTo h' (Cube d) β
  h'_h : ∀ y ∈ β, h' (h y) = y
  h_h' : ∀ u ∈ Cube d, h (h' u) = u
  h_lt : ∀ y ∈ β, (‖h y‖ < 1 ↔ y ∈ interior β)
  core : ∀ x ∈ cellSet σ, (∀ i j, f (x i) = f (x j)) → ∀ i, f (x i) ∈ interior β
  away : ∀ τ ∈ K.faces, (∀ i, ¬ σ i ⊆ τ) → ∀ x ∈ face τ, f x ∉ β
  /-- The annulus model of `σᵢ`. -/
  Λ : (i : Fin r) → (Fin (N + 1) → ℝ) → Fin (dims σ i) → ℝ
  /-- Its inverse. -/
  Λ' : (i : Fin r) → (Fin (dims σ i) → ℝ) → Fin (N + 1) → ℝ
  Λ_cont : ∀ i, ContinuousOn (Λ i) (face (σ i))
  Λ'_cont : ∀ i, ContinuousOn (Λ' i) (Cube (dims σ i))
  Λ_mapsTo : ∀ i, MapsTo (Λ i) (face (σ i)) (Cube (dims σ i))
  Λ'_mapsTo : ∀ i, MapsTo (Λ' i) (Cube (dims σ i)) (face (σ i))
  Λ'_Λ : ∀ i, ∀ x ∈ face (σ i), Λ' i (Λ i x) = x
  Λ_Λ' : ∀ i, ∀ u ∈ Cube (dims σ i), Λ i (Λ' i u) = u
  Λ_le : ∀ i, ∀ x ∈ face (σ i), (‖Λ i x‖ ≤ 1 / 2 ↔ f x ∈ β)
  Λ_lt : ∀ i, ∀ x ∈ face (σ i), (‖Λ i x‖ < 1 / 2 ↔ f x ∈ interior β)
  Λ_one : ∀ i, ∀ x ∈ face (σ i), (‖Λ i x‖ = 1 ↔ x ∉ openFace (σ i))
  /-- The parametrization of `Nᵢ`. -/
  g : (i : Fin r) → (Fin (dims σ i) → ℝ) → Fin (N + 1) → ℝ
  /-- Its inverse. -/
  g' : (i : Fin r) → (Fin (N + 1) → ℝ) → Fin (dims σ i) → ℝ
  g_cont : ∀ i, ContinuousOn (g i) (Cube (dims σ i))
  g'_cont : ∀ i, ContinuousOn (g' i) {x | x ∈ face (σ i) ∧ f x ∈ β}
  g_mapsTo : ∀ i, MapsTo (g i) (Cube (dims σ i)) {x | x ∈ face (σ i) ∧ f x ∈ β}
  g'_mapsTo : ∀ i, MapsTo (g' i) {x | x ∈ face (σ i) ∧ f x ∈ β} (Cube (dims σ i))
  g'_g : ∀ i, ∀ u ∈ Cube (dims σ i), g' i (g i u) = u
  g_g' : ∀ i, ∀ x ∈ face (σ i), f x ∈ β → g i (g' i x) = x
  g_lt : ∀ i, ∀ u ∈ Cube (dims σ i), (‖u‖ < 1 ↔ f (g i u) ∈ interior β)
  /-- `f` embeds each disk `Nᵢ` (required by the P-fix pairing for `r = 2`). -/
  inj : ∀ i, InjOn f {x | x ∈ face (σ i) ∧ f x ∈ β}
  pl : ∀ i, TauCeti.IsPiecewiseAffineOn (fun u => h (f (g i u))) (Cube (dims σ i))

/-- **Ball Lemma, use-site form**: [Sk17, Lem 4.2] for a PL map in strong general
position on a complex of dimension `≤ k ≤ d - 3` in the range `(r + 1)k + 3 ≤ rd`, for a cell of pairwise
disjoint faces whose boundary has no `r`-fold point, and which is injective near every `r`-fold
point of the cell on its closed face (injectivity on the disks does not follow from `IsPLOn` and
`IsStrongGP`; the use site supplies it from generic interpolations, `plApprox_li`). -/
def BallLemmaStmt (r d k : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
    (∀ τ ∈ K.faces, τ.card ≤ k + 1) → 2 ≤ r → (r + 1) * k + 3 ≤ r * d → k + 3 ≤ d →
    IsPLOn K f → IsStrongGP K f →
    ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) →
      (∀ x ∈ cellSet σ, (∃ i, x i ∉ openFace (σ i)) → ∃ i j, f (x i) ≠ f (x j)) →
      (∀ x ∈ cellSet σ, (∀ i j, f (x i) = f (x j)) →
        ∀ i, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) →
      Nonempty (BallData K f σ)

end TopComb.MW
