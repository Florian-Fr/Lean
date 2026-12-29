module

public import TopComb.TolerantTverberg.Dimension.HalfSpace
public import TopComb.PL.StrongGP
public import TopComb.PLTop.Bump
public import TopComb.PLTop.Crossing
public import TopComb.PLTop.GenericCone

/-!
# The statements that connect the steps of the proof of Theorem B.1

The numbers `r`, `s`, `e` are as in `TopComb.TolerantTverberg.Dimension.HalfSpace`: for `d = r k`
they are `s = (r - 1) k` and `e = d - 1`, so `r s = (r - 1) (e + 1)`. The `s`-skeleton is
`skelCard N (s + 1)`, and `L = skelCard N s`.

Each `…Stmt` below is a definition, not a theorem: it is the statement of one step, for `2 ≤ r` and
`2 ≤ k` with `3 ≤ k` or `3 ≤ r`. All of them are proved: `Dimension.statements_of_range` in
`TopComb.TolerantTverberg.Dimension.Main` collects them. `TopComb.TolerantTverberg.Dimension.Frame`
shows that together they give the maps of Theorem B.1.

* `BaseMapStmt`: a cone map `coneMap s g a` in general position (`IsConeData`).
* `FingerStmt`, `HomotopyStmt`: homotopies of maps `L → H` whose `r`-fold points are transverse
  crossings at the barycenters of the facets, with prescribed numbers of crossings.
* `DisksInStmt` (proved: `disksInStmt`), `DisjunctionInStmt`: the removal of two `r`-fold points of
  opposite sign inside a convex open set.
* `SignsStmt`: the choice of the numbers of crossings (Proposition B.5).
* `BoundStmt`: the estimate (B.4).
* `CollarStmt`: a homotopy is inserted below a half-space map; formula (B.5).
* `PLStmt`: a half-space map in general position can be taken piecewise linear.
* `CancelStmt`: Lemma B.7.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s d : ℕ}

/-! ### General position -/

/-- General position as in `TopComb.IsGP`, for maps that are continuous and need not be piecewise
linear: `f` is affine near every `r`-fold point of a cell of dimension `(r - 1) d`, and these points
are transverse. -/
structure IsGPCont (K : Cx N) (dd : Fin r → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop where
  continuousOn : ContinuousOn f K.space
  interPts_eq_empty : ∀ σ, IsPiCell K dd σ → prodDim σ < (r - 1) * d → interPts f σ = ∅
  finite : ∀ σ, IsCell K dd ((r - 1) * d) σ → (interPts f σ).Finite
  transverse : ∀ σ, IsCell K dd ((r - 1) * d) σ → ∀ x ∈ interPts f σ,
    (∀ i, x i ∈ openFace (σ i) ∧ IsAffineNear f (σ i) (x i)) ∧ localSign f σ x ≠ 0

/-- The dimension vector `(s - 1, …, s - 1, s)` for maps from `L` to `H`. Its sum is `(r - 1) e`
(`sum_ddH`), so the `r`-tuples of disjoint facets of `L` are the cells of codimension one, and `L`
has no cells of dimension `(r - 1) e`. -/
def ddH (r s : ℕ) : Fin r → ℕ := fun i => if (i : ℕ) + 1 = r then s else s - 1

/-! ### Cone maps -/

/-- The point of `ℝ^{e+1}` over `y ∈ ℝ^e` at height `t`. -/
def lift (y : Fin e → ℝ) (t : ℝ) : Fin (e + 1) → ℝ := Fin.snoc y t

/-- The map of the `s`-skeleton to the half-space that is affine on `L`, with the values `g v ∈ H`
at the vertices, and maps an `s`-face `A` to the cone over the image of its boundary with apex
`a A`: the barycenter of `A` goes to `a A`. For `x` in the interior of `A` and
`m = min_{v ∈ A} x_v`, the point `x` is `(s + 1) m` times the barycenter plus a point
`∑ (x_v - m) v` over the boundary. -/
def coneMap (s : ℕ) (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ)
    (x : Fin (N + 1) → ℝ) : Fin (e + 1) → ℝ :=
  if h : (supp x).Nonempty ∧ #(supp x) = s + 1 then
    ((s + 1 : ℝ) * (supp x).inf' h.1 x) • a (supp x) +
      ∑ v ∈ supp x, (x v - (supp x).inf' h.1 x) • lift (g v) 0
  else lift (affMap g x) 0

/-- The cone map with vertices `g` and apices `a` is in general position. -/
structure IsConeData (r s : ℕ) (g : Fin (N + 1) → Fin e → ℝ)
    (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ) : Prop where
  /-- The apices lie above `H`. -/
  height_pos : ∀ A, #A = s + 1 → 0 < a A (Fin.last e)
  /-- With `height_pos`: the images of the vertices of an `s`-face `A` and `a A` span a simplex. -/
  affineIndependent : ∀ A : Finset (Fin (N + 1)), #A = s + 1 →
    AffineIndependent ℝ fun v : A => g v
  isGP_base : IsGP (skelCard N s) (ddH r s) (affMap g)
  isGPCont : IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) (coneMap s g a)

/-- **Statement on the base map.** For every number of vertices there is a cone map in general
position. -/
def BaseMapStmt (r s e : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ),
    IsConeData r s g a

/-- **Statement of the estimate (B.4) of arXiv:2612.30206**: the `r`-intersection numbers of a cone
map on balanced tuples are at most `h = (s + 1)^{r - 1}` in absolute value. -/
def BoundStmt (r s e : ℕ) : Prop :=
  ∀ (N : ℕ) (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ),
    IsConeData r s g a → ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      |interNum (coneMap s g a) A| ≤ (s + 1) ^ (r - 1)

/-! ### Homotopies in `H` -/

/-- The number of crossings of the homotopy `G` on `[0, 1] × U₁ × ⋯ × U_r`, counted with sign. -/
def crossNum (G : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (U : Fin r → Finset (Fin (N + 1))) : ℤ :=
  ∑ᶠ p ∈ homInterPts G U, crossSign G U p

/-- `G` is a homotopy on `L` from `f` to `g`; on every `r`-tuple of pairwise disjoint facets of `L`
it has finitely many `r`-fold points, all of them transverse crossings at the barycenters. -/
structure IsCrossingHomotopy (r s : ℕ) (f g : (Fin (N + 1) → ℝ) → Fin e → ℝ)
    (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) : Prop where
  isHomotopyOn : IsHomotopyOn (skelCard N s) G f g
  finite : ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → (homInterPts G U).Finite
  crossing : ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → ∀ p ∈ homInterPts G U,
    (p.2 = fun i => bary (U i)) ∧ IsTransverseCrossing G U p

/-- **Statement on one finger move.** Let `f : L → H` be in general position, `U` an `r`-tuple of
pairwise disjoint facets and `σ = ±1`. There is a homotopy to a map in general position that has
exactly one `r`-fold point on `U`, a transverse crossing of sign `σ` at the barycenters, and none on
the `r`-tuples of pairwise disjoint facets that are not permutations of `U`. -/
def FingerStmt (r s e : ℕ) : Prop :=
  ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin e → ℝ), IsGP (skelCard N s) (ddH r s) f →
    ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∃ (g : (Fin (N + 1) → ℝ) → Fin e → ℝ) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ),
        IsGP (skelCard N s) (ddH r s) g ∧ IsHomotopyOn (skelCard N s) G f g ∧
        (∀ U' : Fin r → Finset (Fin (N + 1)), IsTuple s U' →
          (∀ π : Equiv.Perm (Fin r), tupAct π U ≠ U') → homInterPts G U' = ∅) ∧
        ∃ t : ℝ, homInterPts G U = {(t, fun i => bary (U i))} ∧
          IsTransverseCrossing G U (t, fun i => bary (U i)) ∧
          crossSign G U (t, fun i => bary (U i)) = σ

/-- **Statement on the numbers of crossings.** There are signs `ε(U)` such that for every map
`f : L → H` in general position and all integers `z`, indexed by the unordered `r`-tuples of facets,
some homotopy from `f` to a map in general position has `ε(U) z_U` crossings on `U`, counted with
sign. The sign `ε` is needed since permuting the entries of `U` can change the sign of a crossing.
-/
def HomotopyStmt (r s e : ℕ) : Prop :=
  ∀ N : ℕ, ∃ ε : (Fin r → Finset (Fin (N + 1))) → ℤ, (∀ U, ε U = 1 ∨ ε U = -1) ∧
    ∀ f : (Fin (N + 1) → ℝ) → Fin e → ℝ, IsGP (skelCard N s) (ddH r s) f →
    ∀ z : Finset (Finset (Fin (N + 1))) → ℤ,
      ∃ (g : (Fin (N + 1) → ℝ) → Fin e → ℝ) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ),
        IsGP (skelCard N s) (ddH r s) g ∧ IsCrossingHomotopy r s f g G ∧
        ∀ U : Fin r → Finset (Fin (N + 1)), IsTuple s U → crossNum G U = ε U * z (univ.image U)

/-! ### Signs -/

/-- The sign `(-1)^m`, where `m` is the number of elements of `A` before `w`. -/
def posSign (A : Finset (Fin (N + 1))) (w : Fin (N + 1)) : ℤ := (-1) ^ #{v ∈ A | v < w}

/-- The facets `A_i ∖ {w_i}`. -/
def facets (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) :
    Fin r → Finset (Fin (N + 1)) := fun i => (A i).erase (w i)

/-- The sign with which the crossings on the facets `A_i ∖ {w_i}` enter formula (B.5), up to a sign
that depends only on `r`, `s` and `e`. -/
def facetSign (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) : ℤ :=
  ∏ i, posSign (A i) (w i)

/-- **Statement of Proposition B.5 of arXiv:2612.30206** for simplices with at least `n₁` vertices.
Let `c₀` be bounded by `h = (s + 1)^{r - 1}` on balanced tuples, and let `ε(U) = ±1`. Then there are
integers `z_U` such that for all pairwise disjoint sets with `|C_{i₀}| = s` and `|C_i| = s + 1` for
`i ≠ i₀` some outside vertex `v`, added to `C_{i₀}`, gives a balanced tuple with `c_z = 0`. -/
def SignsStmt (r s n₁ : ℕ) : Prop :=
  ∀ N : ℕ, n₁ ≤ N + 1 → ∀ c₀ : (Fin r → Finset (Fin (N + 1))) → ℤ,
    (∀ A, IsTuple (s + 1) A → |c₀ A| ≤ (s + 1) ^ (r - 1)) →
    ∀ ε : (Fin r → Finset (Fin (N + 1))) → ℤ, (∀ U, ε U = 1 ∨ ε U = -1) →
      ∃ z : Finset (Finset (Fin (N + 1))) → ℤ,
        ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r),
          (Pairwise fun i j => Disjoint (C i) (C j)) → #(C i₀) = s →
          (∀ i ≠ i₀, #(C i) = s + 1) →
          ∃ v, (∀ i, v ∉ C i) ∧ ∀ A, A = Function.update C i₀ (insert v (C i₀)) →
            c₀ A + ∑ w ∈ Fintype.piFinset A,
              facetSign A w * (ε (facets A w) * z (univ.image (facets A w))) = 0

/-! ### Changing half-space maps -/

/-- **Statement on the collar**, formula (B.5). Let `f₀` be a half-space map in general
position on the `s`-skeleton with restriction `f : L → H`, and let `G` be a homotopy from `f` to a
map `g` in general position with crossings at barycenters. Then there is a half-space map in general
position whose `r`-intersection number on every balanced tuple `A` is that of `f₀` plus the numbers
of crossings on the `r`-tuples of facets of `A`, with the signs `κ · facetSign`. -/
def CollarStmt (r s e : ℕ) : Prop :=
  ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
    ∀ (N : ℕ) (f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ) (f g : (Fin (N + 1) → ℝ) → Fin e → ℝ)
      (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ),
      IsHalfSpaceMap r s (skelCard N (s + 1)) f₀ →
      IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f₀ →
      (∀ p ∈ (skelCard N s).space, f₀ p = lift (f p) 0) →
      IsGP (skelCard N s) (ddH r s) f → IsGP (skelCard N s) (ddH r s) g →
      IsCrossingHomotopy r s f g G →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
        IsHalfSpaceMap r s (skelCard N (s + 1)) f' ∧
        IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f' ∧
        ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
          interNum f' A = interNum f₀ A +
            κ * ∑ w ∈ Fintype.piFinset A, facetSign A w * crossNum G (facets A w)

/-- **Statement on piecewise linear maps.** A half-space map in general position on the `s`-skeleton
can be replaced by a piecewise linear one with the same `r`-intersection numbers on balanced tuples.
-/
def PLStmt (r s e : ℕ) : Prop :=
  ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ),
    IsHalfSpaceMap r s (skelCard N (s + 1)) f →
    IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f →
    ∃ f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
      IsHalfSpaceMap r s (skelCard N (s + 1)) f' ∧
      IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f' ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum f' A = interNum f A

/-- **Statement of Lemma B.7 of arXiv:2612.30206** for continuous maps: the `r`-fold points on all
balanced tuples with `r`-intersection number `0` can be removed. The resulting map is only
continuous. -/
def CancelStmt (r s e : ℕ) : Prop :=
  ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ),
    IsHalfSpaceMap r s (skelCard N (s + 1)) f →
    IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f →
    ∃ f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
      IsHalfSpaceMap r s (skelCard N (s + 1)) f' ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum f A = 0 →
        interPts f' A = ∅

/-! ### Disjunction in a convex open set -/

/-- The points of the open face of `A` whose coordinates on `A` are greater than `κ`. -/
def core (κ : ℝ) (A : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  {p | p ∈ openFace A ∧ ∀ v ∈ A, κ < p v}

/-- **Statement on disks**: disks and their neighbourhoods inside a convex open set `W`. The
disks in the proof of the global disjunction theorem are cones over a curve with a generic apex, and
the neighbourhoods are only required to be small. For a curve in `W` both can be taken in `W`. -/
def DisksInStmt (d : ℕ) : Prop :=
  ∀ W : Set (Fin d → ℝ), IsOpen W → Convex ℝ W → W.Nonempty → ∀ Λ ⊆ W,
    ∀ P : (Fin d → ℝ) → Prop, (∀ᶠ a in genericFilter (Fin d → ℝ), P a) →
      ∃ a ∈ W, P a ∧ coneOver a Λ ⊆ W ∧ ∀ᶠ U in (𝓝ˢ (coneOver a Λ)).smallSets, U ⊆ W

/-- **Statement on disjunction**: the global disjunction theorem
(`TopComb.GlobalDisjunctionStmtAt`) for the `s`-skeleton and balanced tuples, inside a convex open
set `W`. If `W` contains the images of the cores of the `A_i`, and the two `r`-fold points `x`, `y`
of opposite sign lie in the cores, they can be removed by a change of `f` on the cores that keeps
the images of the cores in `W`. -/
def DisjunctionInStmt (r s d : ℕ) : Prop :=
  ∀ (N : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
    IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f → IsStrongGP (skelCard N (s + 1)) f →
    ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
    ∀ x ∈ interPts f A, ∀ y ∈ interPts f A, localSign f A x = 1 → localSign f A y = -1 →
    ∀ κ > 0, (∀ i, x i ∈ core κ (A i)) → (∀ i, y i ∈ core κ (A i)) →
    ∀ W : Set (Fin d → ℝ), IsOpen W → Convex ℝ W → (∀ i, f '' core κ (A i) ⊆ W) →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ,
        IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f' ∧
        IsStrongGP (skelCard N (s + 1)) f' ∧
        (∀ p ∈ (skelCard N (s + 1)).space, (∀ i, p ∉ core κ (A i)) → f' p = f p) ∧
        (∀ i, f' '' core κ (A i) ⊆ W) ∧
        interPts f' A = interPts f A \ {x, y} ∧
        (∀ z ∈ interPts f' A, localSign f' A z = localSign f A z) ∧
        ∀ B : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) B →
          (∀ π : Equiv.Perm (Fin r), tupAct π A ≠ B) →
          interPts f' B = interPts f B ∧ ∀ z ∈ interPts f' B, localSign f' B z = localSign f B z

/-! ### First consequences -/

theorem isGP_iff {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} :
    IsGP K dd f ↔ IsPLOn K f ∧ IsGPCont K dd f :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun σ hσ => (h.2.2.2 σ hσ).1, fun σ hσ => (h.2.2.2 σ hσ).2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2, fun σ hσ => ⟨h.2.3 σ hσ, h.2.4 σ hσ⟩⟩⟩

@[simp]
theorem lift_last (y : Fin e → ℝ) (t : ℝ) : lift y t (Fin.last e) = t := Fin.snoc_last _ _

theorem lift_left_injective {y y' : Fin e → ℝ} {t t' : ℝ} (h : lift y t = lift y' t') : y = y' :=
  (Fin.snoc_injective2 h).1

/-- The sum of the dimension vector `ddH` is `(r - 1) e`. -/
theorem sum_ddH (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1)) :
    ∑ i, ddH r s i = (r - 1) * e := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h1 : ∀ i : Fin q, ddH (q + 1) (t + 1) i.castSucc = t := fun i => by
    have := i.isLt
    simp only [ddH, Fin.val_castSucc, Nat.add_sub_cancel]
    exact ite_eq_right_iff.2 fun h => by omega
  have h2 : ddH (q + 1) (t + 1) (Fin.last q) = t + 1 := by simp [ddH]
  rw [Fin.sum_univ_castSucc, h2, sum_congr rfl fun i _ => h1 i]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel] at hrs ⊢
  linarith

/-- A map `L → H` in general position has no global `r`-fold points. -/
theorem interPts_eq_empty_of_isGP (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r * s = (r - 1) * (e + 1))
    {f : (Fin (N + 1) → ℝ) → Fin e → ℝ} (hf : IsGP (skelCard N s) (ddH r s) f)
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : ∀ i, #(τ i) ≤ s)
    (hd : Pairwise fun i j => Disjoint (τ i) (τ j)) : interPts f τ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hne : ∀ i, (τ i).Nonempty := fun i =>
    (supp_nonempty_of_mem_Simplex (hx.1 i).1).mono (hx.1 i).2
  have hcell : IsPiCell (skelCard N s) (ddH r s) τ :=
    ⟨fun i => ⟨hne i, hτ i⟩, fun i j hij => hd hij, 1, fun i => by
      have := hτ i
      change #(τ i) ≤ ddH r s i + 1
      unfold ddH
      split_ifs <;> omega⟩
  have hdim : prodDim τ < (r - 1) * e := by
    have h1 : prodDim τ ≤ r * (s - 1) := by
      refine (sum_le_card_nsmul univ _ (s - 1) fun i _ => ?_).trans (by simp)
      have := hτ i
      simp only [dims]
      omega
    refine h1.trans_lt ?_
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hrs ⊢
    nlinarith
  rw [hf.2.2.1 τ hcell hdim] at hx
  exact hx

/-- The statement `DisksInStmt` holds. -/
theorem disksInStmt (d : ℕ) : DisksInStmt d := by
  intro W hW hconv hne Λ hΛ P hP
  obtain ⟨a, haW, ha⟩ := genericFilter.exists_mem hW hne hP
  have hcone : coneOver a Λ ⊆ W := by
    rintro _ ⟨z, hz, t, ht, rfl⟩
    exact hconv.lineMap_mem haW (hΛ hz) ht
  exact ⟨a, haW, ha, hcone, Filter.eventually_smallSets.2
    ⟨W, hW.mem_nhdsSet.2 hcone, fun _ h => h⟩⟩

end TopComb.TolerantTverberg.Dimension
