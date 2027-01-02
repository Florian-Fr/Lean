module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.PiLex
public import TopComb.Combinatorics.CochordalCover
public import TopComb.Combinatorics.InducedMatching
public import TopComb.MonomialIdeals.Froberg

@[expose] public section

/-!
# The Vietoris–Rips complexes of the hypercube

The setup of Sections 1 and 3.1 of arXiv:2611.20820.

* `HypercubeRips.Point n`: the points of the `n`-dimensional cube `{0, 1}ⁿ`, with the Hamming
  distance `hammingDist` of Mathlib, which is the shortest-path metric of the hypercube graph.
* `HypercubeRips.rips Y r`: the Vietoris–Rips complex `VR(Y; r)` of a set `Y` of points, with the
  empty face; `cubeRips n r` is `VR(I_n; r)`. Complexes are families of finite sets that contain
  with a set all its subsets, as in `TopComb.Leray`.
* `HypercubeRips.farGraph n r`: the graph `H_{n,r}`, in which two points are adjacent if their
  distance exceeds `r`.
* `HypercubeRips.kappa S`: the number `dim S + 1`, the greatest number of elements of a face.
* `HypercubeRips.faceRingRegularity`: the Castelnuovo–Mumford regularity of the face ring of a
  complex.
-/

noncomputable section

open Finset TopComb TopComb.Leray TopComb.MonomialIdeals

namespace HypercubeRips

/-! ### Points of the cube -/

/-- The points of the `n`-dimensional cube: the words of length `n` over `{0, 1}`. -/
abbrev Point (n : ℕ) : Type := Fin n → Bool

namespace Point

variable {n : ℕ}

theorem hammingDist_eq_card (x y : Point n) : hammingDist x y = #{i | x i ≠ y i} := rfl

theorem hammingDist_le (x y : Point n) : hammingDist x y ≤ n :=
  (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin n)

/-- The point that differs from `x` exactly in the coordinates in `s`. -/
def flip (s : Finset (Fin n)) (x : Point n) : Point n := fun i => if i ∈ s then !x i else x i

theorem flip_apply (s : Finset (Fin n)) (x : Point n) (i : Fin n) :
    flip s x i = if i ∈ s then !x i else x i := rfl

@[simp] theorem flip_flip (s : Finset (Fin n)) (x : Point n) : flip s (flip s x) = x := by
  ext i
  by_cases h : i ∈ s <;> simp [flip_apply, h]

theorem flip_involutive (s : Finset (Fin n)) : Function.Involutive (flip s) := flip_flip s

theorem flip_injective (s : Finset (Fin n)) : Function.Injective (flip s) :=
  (flip_involutive s).injective

theorem flip_apply_ne_iff {s : Finset (Fin n)} {x : Point n} {i : Fin n} :
    x i ≠ flip s x i ↔ i ∈ s := by
  by_cases h : i ∈ s <;> simp [flip_apply, h]

@[simp] theorem hammingDist_flip (s : Finset (Fin n)) (x : Point n) :
    hammingDist x (flip s x) = #s := by
  rw [hammingDist_eq_card]
  congr 1
  ext i
  simp [flip_apply_ne_iff]

/-- The set of the coordinates in which two points differ. -/
def diff (x y : Point n) : Finset (Fin n) := {i | x i ≠ y i}

theorem mem_diff {x y : Point n} {i : Fin n} : i ∈ diff x y ↔ x i ≠ y i := by simp [diff]

theorem card_diff (x y : Point n) : #(diff x y) = hammingDist x y := rfl

@[simp] theorem flip_diff (x y : Point n) : flip (diff x y) x = y := by
  ext i
  by_cases h : x i = y i
  · simp [flip_apply, mem_diff, h]
  · simp only [flip_apply, mem_diff, ne_eq, h, not_false_eq_true, ite_true]
    cases hx : x i <;> cases hy : y i <;> simp_all

@[simp] theorem diff_flip (s : Finset (Fin n)) (x : Point n) : diff x (flip s x) = s := by
  ext i
  rw [mem_diff, flip_apply_ne_iff]

/-- Flips preserve the distance. -/
@[simp] theorem hammingDist_flip_flip (s : Finset (Fin n)) (x y : Point n) :
    hammingDist (flip s x) (flip s y) = hammingDist x y := by
  refine congrArg card (filter_congr fun i _ => ?_)
  by_cases h : i ∈ s <;> simp [flip_apply, h]

/-- The lexicographic order of the points. It is used for the signs of the boundary maps only, and
it is not an instance, as functions carry the coordinatewise order. -/
abbrev order (n : ℕ) : LinearOrder (Point n) :=
  inferInstanceAs (LinearOrder (Lex (Fin n → Bool)))

/-- In the order `Point.order`, a point `x` is smaller than `y` if `x i < y i` for the first
coordinate `i` in which they differ. -/
theorem order_lt_iff {x y : Point n} :
    (Point.order n).lt x y ↔ ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := Iff.rfl

/-- The **antipode** of a point. -/
def antipode (x : Point n) : Point n := flip univ x

end Point

open Point

variable {n r : ℕ}

/-! ### Complexes and graphs -/

/-- The **Vietoris–Rips complex** `VR(Y; r)` of a set `Y` of points of the cube: the subsets of `Y`
of diameter at most `r`. -/
def rips (Y : Finset (Point n)) (r : ℕ) : Set (Finset (Point n)) :=
  {σ | σ ⊆ Y ∧ ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ r}

/-- The **Vietoris–Rips complex of the hypercube graph**, `VR(I_n; r)`. -/
def cubeRips (n r : ℕ) : Set (Finset (Point n)) := rips univ r

theorem mem_rips {Y σ : Finset (Point n)} :
    σ ∈ rips Y r ↔ σ ⊆ Y ∧ ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ r := Iff.rfl

theorem mem_cubeRips {σ : Finset (Point n)} :
    σ ∈ cubeRips n r ↔ ∀ x ∈ σ, ∀ y ∈ σ, hammingDist x y ≤ r := by
  simp [cubeRips, mem_rips]

theorem isLowerSet_rips (Y : Finset (Point n)) (r : ℕ) : IsLowerSet (rips Y r) :=
  fun _ _ h hs => ⟨h.trans hs.1, fun x hx y hy => hs.2 x (h hx) y (h hy)⟩

theorem empty_mem_rips (Y : Finset (Point n)) (r : ℕ) : ∅ ∈ rips Y r := by simp [mem_rips]

theorem singleton_mem_rips {Y : Finset (Point n)} {v : Point n} : {v} ∈ rips Y r ↔ v ∈ Y := by
  simp [mem_rips]

/-- `VR(Y; r)` is the subcomplex of `VR(I_n; r)` induced by `Y`. -/
theorem rips_eq_induced (Y : Finset (Point n)) (r : ℕ) : rips Y r = induced (cubeRips n r) Y := by
  ext σ
  simp only [mem_rips, mem_induced, mem_cubeRips]
  tauto

/-- `VR(Y'; r)` is the subcomplex of `VR(Y; r)` induced by `Y' ⊆ Y`. -/
theorem rips_eq_induced_of_subset {Y Y' : Finset (Point n)} (h : Y' ⊆ Y) :
    rips Y' r = induced (rips Y r) Y' := by
  ext σ
  simp only [mem_rips, mem_induced]
  exact ⟨fun hs => ⟨⟨hs.1.trans h, hs.2⟩, hs.1⟩, fun hs => ⟨hs.2, hs.1.2⟩⟩

/-- The graph `H_{n,r}`: two points are adjacent if their distance exceeds `r`. -/
def farGraph (n r : ℕ) : SimpleGraph (Point n) where
  Adj x y := r < hammingDist x y
  symm := ⟨fun x y h => hammingDist_comm x y ▸ h⟩
  loopless := ⟨fun x h => by simp at h⟩

theorem farGraph_adj {x y : Point n} : (farGraph n r).Adj x y ↔ r < hammingDist x y := Iff.rfl

/-- `VR(I_n; r)` is the independence complex of `H_{n,r}`; in particular it is a flag complex
(Proposition 3.1 of arXiv:2611.20820). -/
theorem proposition_3_1_flag (n r : ℕ) : cubeRips n r = independentFaces (farGraph n r) := by
  ext σ
  simp only [mem_cubeRips, mem_independentFaces, farGraph_adj, not_lt]

/-- The **Leray number** `L_k(S)` of a complex on the points of the cube, over the ring `k`. The
order `Point.order` gives the signs of the boundary maps. -/
def leray (k : Type*) [CommRing k] (S : Set (Finset (Point n))) : ℕ∞ :=
  @lerayNumber (Point n) (Point.order n) k _ S

/-- The number `dim S + 1`: the greatest number of elements of a face of `S`. For `S = VR(I_n; r)`
it is the number `κ(n, r)` of arXiv:2611.20820. -/
def kappa {α : Type*} (S : Set (Finset α)) : ℕ∞ := ⨆ σ ∈ S, (#σ : ℕ∞)

theorem kappa_le_iff {α : Type*} {S : Set (Finset α)} {d : ℕ} :
    kappa S ≤ d ↔ ∀ σ ∈ S, #σ ≤ d := by
  simp [kappa]

/-- `d'(S) ≤ dim S + 1` (Lemma 2.12 of arXiv:2611.20820). -/
theorem lewNumber_le_kappa {α : Type*} (S : Set (Finset α)) : lewNumber S ≤ kappa S := by
  rcases eq_or_ne (kappa S) ⊤ with h | h
  · exact h ▸ le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hd]
    exact lewNumber_le_of_card_le (kappa_le_iff.1 hd.ge)

/-! ### Regularity -/

/-- The complex of the nonempty faces of a family that contains with a set all its subsets. -/
def toComplex {α : Type*} (S : Set (Finset α)) (hS : IsLowerSet S) :
    PreAbstractSimplicialComplex α where
  faces := {σ | σ.Nonempty ∧ σ ∈ S}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hS hτσ hσ.2⟩⟩

theorem mem_toComplex {α : Type*} {S : Set (Finset α)} {hS : IsLowerSet S} {σ : Finset α} :
    σ ∈ toComplex S hS ↔ σ.Nonempty ∧ σ ∈ S := Iff.rfl

theorem augFaces_toComplex {α : Type*} {S : Set (Finset α)} (hS : IsLowerSet S) (h0 : ∅ ∈ S) :
    augFaces (toComplex S hS) = S := by
  ext σ
  rw [mem_augFaces, mem_toComplex]
  refine ⟨fun h => h.elim (fun h => h ▸ h0) fun h => h.2, fun h => ?_⟩
  exact σ.eq_empty_or_nonempty.imp id fun hne => ⟨hne, h⟩

/-- The **Castelnuovo–Mumford regularity** `reg(k[x_v : v ∈ V] / I_S)` of the face ring of a complex
`S` on the points of the cube, where `I_S` is the Stanley–Reisner ideal. -/
def faceRingRegularity (k : Type*) [Field k] (S : Set (Finset (Point n))) (hS : IsLowerSet S) :
    ℕ∞ :=
  @regularity (Point n) k _ _ (Point.order n) _ _ _ _ _
    (ringQuotPiece (MvPolynomial.stanleyReisnerIdeal k (toComplex S hS).faceIdeal))

/-- The regularity of the face ring is the Leray number (Section 2.3 of arXiv:2611.20820). -/
theorem faceRingRegularity_eq (k : Type*) [Field k] {S : Set (Finset (Point n))}
    (hS : IsLowerSet S) (h0 : ∅ ∈ S) : faceRingRegularity k S hS = leray k S := by
  rw [leray, faceRingRegularity, @regularity_faceRing (Point n) k _ _ (Point.order n),
    augFaces_toComplex hS h0]

/-- The Stanley–Reisner ideal of `VR(I_n; r)` is generated by the products `x_α x_β` with
`d(α, β) > r`, that is, it is the edge ideal of `H_{n,r}` (Proposition 3.1 of arXiv:2611.20820). -/
theorem proposition_3_1_ideal (k : Type*) [Field k] (n r : ℕ) :
    MvPolynomial.stanleyReisnerIdeal k
        (toComplex (cubeRips n r) (isLowerSet_rips univ r)).faceIdeal =
      Ideal.span {p | ∃ x y : Point n, r < hammingDist x y ∧
        p = MvPolynomial.X x * MvPolynomial.X y} := by
  have h : toComplex (cubeRips n r) (isLowerSet_rips univ r) = independentSets (farGraph n r) := by
    ext σ
    change σ.Nonempty ∧ σ ∈ cubeRips n r ↔ _
    rw [proposition_3_1_flag]
    refine Iff.trans (and_congr_right fun _ => ?_) SimpleGraph.mem_cliqueComplex_iff.symm
    simp [independentFaces]
  rw [h, ← edgeIdeal_eq_faceIdeal]
  rfl

end HypercubeRips
