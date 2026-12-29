module

public import TopComb.MetricThickening.Complex
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# Anti-Vietoris–Rips metric thickenings

For a metric space `X` and a scale `r` the anti-Vietoris–Rips complex `AVR(X; r)` has as faces the
nonempty finite sets of points of `X` with pairwise distances at least `r`
(`TopComb.AntiVietorisRips.complex`). The anti-Vietoris–Rips metric thickening `AVR^m(X; r)` is its
metric thickening: the finitely supported probability laws on `X` whose support has spread at least
`r`, with the first Wasserstein metric (`TopComb.AntiVietorisRips.Thickening`). The graph
`farGraph X r` joins two different points at distance at least `r`; on the round sphere it is the
Borsuk graph.

* `Thickening.inclusion`: the isometric inclusion `AVR^m(X; r) ⊆ AVR^m(X; s)` for `s ≤ r`.
* `Thickening.isometryEquivOfForallDistLt`: `AVR^m(X; r)` is isometric to `X` if all distances are
  less than `r`.
* `Thickening.contractibleSpace_of_nonpos`: `AVR^m(X; r)` is contractible for `r ≤ 0`.

These are Definitions 4.1 and 4.2 and the remarks after them in H. Adams, A. Elchesen,
S. Mallick, M. Moy, *Anti-Vietoris–Rips metric thickenings and Borsuk graphs*, arXiv:2503.08862.
-/

noncomputable section

open Finsupp

namespace TopComb.AntiVietorisRips

variable (X : Type*) [MetricSpace X] (r : ℝ)

/-- The anti-Vietoris–Rips complex `AVR(X; r)`: the nonempty finite sets of points of `X` with
pairwise distances at least `r` (Definition 4.1 of arXiv:2503.08862). -/
def complex : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → r ≤ dist x y}
  isRelLowerSet_faces := fun _ ⟨hσ, hd⟩ =>
    ⟨hσ, fun _ hτσ hτ => ⟨hτ, fun x hx y hy => hd x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem x := ⟨Finset.singleton_nonempty x, by simp +contextual⟩

/-- The anti-Vietoris–Rips metric thickening `AVR^m(X; r)`: the finitely supported probability laws
on `X` whose support has spread at least `r`, with the first Wasserstein metric (Definition 4.2 of
arXiv:2503.08862). -/
abbrev Thickening : Type _ := ComplexThickening (complex X r)

/-- The graph on a metric space that joins different points at distance at least `r`. For the round
sphere it is the Borsuk graph `Bor(Sⁿ; r)` of arXiv:2503.08862, Section 9.2. -/
def farGraph : SimpleGraph X where
  Adj x y := x ≠ y ∧ r ≤ dist x y
  symm := ⟨fun x y h => ⟨h.1.symm, dist_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {X r}

@[simp] theorem mem_complex {σ : Finset X} :
    σ ∈ complex X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → r ≤ dist x y := Iff.rfl

theorem singleton_mem_complex (x : X) : ({x} : Finset X) ∈ complex X r :=
  (complex X r).singleton_mem x

@[simp] theorem farGraph_adj {x y : X} : (farGraph X r).Adj x y ↔ x ≠ y ∧ r ≤ dist x y := Iff.rfl

theorem complex_anti {s : ℝ} (h : s ≤ r) {σ : Finset X} (hσ : σ ∈ complex X r) :
    σ ∈ complex X s :=
  ⟨hσ.1, fun x hx y hy hxy => h.trans (hσ.2 x hx y hy hxy)⟩

/-- The graphs grow when the scale decreases. -/
theorem farGraph_anti {s : ℝ} (h : s ≤ r) : farGraph X r ≤ farGraph X s :=
  fun _ _ hxy => ⟨hxy.1, h.trans hxy.2⟩

/-- For `r > 0` the graph `farGraph X r` of a compact metric space has a proper coloring with
finitely many colors. -/
theorem exists_colorable_farGraph [CompactSpace X] (hr : 0 < r) :
    ∃ m, (farGraph X r).Colorable m := by
  obtain ⟨T, -, hTf, hT⟩ := (isCompact_univ (X := X)).finite_cover_balls (half_pos hr)
  have hex (x : X) : ∃ p : T, dist x p < r / 2 := by
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    exact ⟨⟨p, hp⟩, h⟩
  choose c hc using hex
  have := hTf.fintype
  refine ⟨Fintype.card T, (SimpleGraph.Coloring.mk c fun {x y} hxy he => ?_).colorable⟩
  have h1 := hc x
  have h2 := hc y
  rw [← he] at h2
  linarith [hxy.2, dist_triangle_right x y (c x : X)]

namespace Thickening

theorem dist_le_of_mem {μ : Thickening X r} {x y : X} (hx : x ∈ μ.1.weights.support)
    (hy : y ∈ μ.1.weights.support) (hxy : x ≠ y) : r ≤ dist x y :=
  μ.2.2 x hx y hy hxy

/-- The Dirac embedding `X → AVR^m(X; r)`. -/
def dirac (x : X) : Thickening X r := ComplexThickening.dirac (singleton_mem_complex x)

@[simp] theorem coe_dirac (x : X) :
    (dirac x : Thickening X r).1 = FiniteProbability.dirac x := rfl

theorem isometry_dirac : Isometry (dirac : X → Thickening X r) :=
  ComplexThickening.isometry_diracMap singleton_mem_complex

/-- The inclusion `AVR^m(X; r) ⊆ AVR^m(X; s)` for `s ≤ r`. -/
def inclusion {s : ℝ} (h : s ≤ r) (μ : Thickening X r) : Thickening X s :=
  ⟨μ.1, complex_anti h μ.2⟩

theorem isometry_inclusion {s : ℝ} (h : s ≤ r) :
    Isometry (inclusion h : Thickening X r → Thickening X s) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- If all distances in `X` are less than `r`, then `AVR^m(X; r)` consists of the Dirac masses. -/
theorem surjective_dirac (h : ∀ x y : X, dist x y < r) :
    Function.Surjective (dirac : X → Thickening X r) := by
  intro μ
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  refine ⟨x, Subtype.ext (Eq.symm ?_)⟩
  have hsupp : μ.1.weights.support = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
      by_contra hne
      exact (h y x).not_ge (dist_le_of_mem hy hx hne)⟩
  have h1 := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.1.toStdSimplex)).mp hsupp
  change μ.1 = ⟨Convexity.StdSimplex.single x⟩
  rw [← h1]

/-- **Scales above the diameter**: if all distances in `X` are less than `r`, then `X` is isometric
to `AVR^m(X; r)` through the Dirac embedding (arXiv:2503.08862, after Definition 4.2). -/
def isometryEquivOfForallDistLt (h : ∀ x y : X, dist x y < r) : X ≃ᵢ Thickening X r where
  toEquiv := Equiv.ofBijective dirac ⟨isometry_dirac.injective, surjective_dirac h⟩
  isometry_toFun := isometry_dirac

@[simp] theorem coe_isometryEquivOfForallDistLt (h : ∀ x y : X, dist x y < r) :
    ⇑(isometryEquivOfForallDistLt h) = dirac := rfl

/-- **Scale zero**: `AVR^m(X; r)` is contractible for `r ≤ 0`; it consists of all finitely supported
probability laws (arXiv:2503.08862, after Definition 4.2). -/
theorem contractibleSpace_of_nonpos [Nonempty X] (hr : r ≤ 0) :
    ContractibleSpace (Thickening X r) := by
  have hmem (μ : FiniteProbability X) : μ.weights.support ∈ complex X r :=
    ⟨μ.support_nonempty, fun x _ y _ _ => hr.trans dist_nonneg⟩
  let x : X := Classical.arbitrary X
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨dirac x, ⟨{
    toFun p := ⟨FiniteProbability.mix p.1 p.2.1 (dirac x : Thickening X r).1, hmem _⟩
    continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
      continuous_snd continuous_const fun _ => hmem _
    map_zero_left μ := Subtype.ext (FiniteProbability.mix_zero _ _)
    map_one_left μ := Subtype.ext (FiniteProbability.mix_one _ _) }⟩⟩

end Thickening

end TopComb.AntiVietorisRips
