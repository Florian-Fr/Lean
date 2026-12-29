module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.Linarith

/-!
# Tropical convex hulls and covector graphs

The max-tropical semiring is `ℝ ∪ {-∞}` with the maximum as addition and `+` as multiplication. It
is represented by `WithBot ℝ`, and points of dimension `d` are functions `ι → WithBot ℝ` with
`|ι| = d`.

* `tropicalConvexHull`: the tropical convex hull; `mem_tropicalConvexHull_range_iff` describes it
  for a finite family of points.
* `affineSector`, `sectorIndices`, `covectorGraph`: the affine sectors of a point `p`, the set of
  sectors that contain a point `v`, and the covector graph. There are `d + 1` sectors. They are
  indexed by `Option ι`, where `none` stands for the additional coordinate, which is `0`.
* `coe_mem_tropicalConvexHull_iff`: **a point `p` with finite coordinates is in the tropical convex
  hull of `S` if and only if every sector of `p` contains a point of `S`**; for a family of points
  this means that no sector is isolated in the covector graph
  (`coe_mem_tropicalConvexHull_range_iff_covectorGraph`).
* `sectorIndices_coe_nonempty`: every point is in some sector.
* `exists_sectorIndices_zero_eq`: every nonempty set of sectors of `0` is the set of sectors that
  contain some point.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.
* M. Develin, B. Sturmfels, *Tropical convexity*, Doc. Math. 9 (2004), 1–27.
-/

@[expose] public section

open Set

namespace TopComb.TropicalConvexity

variable {ι J E : Type*} {S T : Set (ι → WithBot ℝ)} {x v : ι → WithBot ℝ} {p : ι → ℝ}

/-- **The tropical convex hull** of a set of points with coordinates in `ℝ ∪ {-∞}`: the points
`⨁ v, c v ⊙ v` for finitely many points `v ∈ S` and coefficients `c v ∈ ℝ ∪ {-∞}` with maximum `0`
(equation (1) of arXiv:1912.11262). -/
def tropicalConvexHull (S : Set (ι → WithBot ℝ)) : Set (ι → WithBot ℝ) :=
  {x | ∃ (s : Finset (ι → WithBot ℝ)) (c : (ι → WithBot ℝ) → WithBot ℝ), (s : Set _) ⊆ S ∧
    s.sup c = 0 ∧ ∀ i, x i = s.sup fun v => c v + v i}

theorem tropicalConvexHull_mono (h : S ⊆ T) : tropicalConvexHull S ⊆ tropicalConvexHull T := by
  rintro x ⟨s, c, hs, hc, hx⟩
  exact ⟨s, c, hs.trans h, hc, hx⟩

/-- **The tropical convex hull of a finite family** `v j`, `j ∈ J`, of points consists of the points
`⨁ j, c j ⊙ v j` with coefficients `c j ∈ ℝ ∪ {-∞}` with maximum `0` (equation (1) of
arXiv:1912.11262). -/
theorem mem_tropicalConvexHull_range_iff [Fintype J] (v : J → ι → WithBot ℝ) :
    x ∈ tropicalConvexHull (range v) ↔ ∃ c : J → WithBot ℝ, Finset.univ.sup c = 0 ∧
      ∀ i, x i = Finset.univ.sup fun j => c j + v j i := by
  classical
  constructor
  · rintro ⟨s, c, hs, hc, hx⟩
    have key : ∀ g : (ι → WithBot ℝ) → WithBot ℝ, (Finset.univ.sup fun j =>
        (if v j ∈ s then c (v j) else ⊥) + g (v j)) = s.sup fun w => c w + g w := fun g => by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun w hw => ?_)
      · split_ifs with h
        · exact Finset.le_sup (f := fun w => c w + g w) h
        · simp
      · obtain ⟨j, rfl⟩ := hs hw
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
        simp [show v j ∈ s from hw]
    refine ⟨fun j => if v j ∈ s then c (v j) else ⊥, ?_, fun i => ?_⟩
    · simpa [hc] using key 0
    · rw [hx i, ← key fun w => w i]
  · rintro ⟨c, hc, hx⟩
    have key : ∀ g : (ι → WithBot ℝ) → WithBot ℝ, ((Finset.univ.image v).sup fun w =>
        ({j | v j = w} : Finset J).sup c + g w) = Finset.univ.sup fun j => c j + g (v j) :=
      fun g => by
      have h1 : ∀ w, ({j | v j = w} : Finset J).sup c + g w =
          ({j | v j = w} : Finset J).sup fun j => c j + g w := fun w =>
        Finset.apply_sup_eq_sup_comp (· + g w) (fun a b => max_add_add_right a b (g w) |>.symm)
          (WithBot.bot_add _)
      simp only [h1]
      refine le_antisymm (Finset.sup_le fun w _ => Finset.sup_le fun j hj => ?_)
        (Finset.sup_le fun j _ => ?_)
      · obtain rfl := (Finset.mem_filter.1 hj).2
        exact Finset.le_sup (f := fun j => c j + g (v j)) (Finset.mem_univ j)
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_image_of_mem v (Finset.mem_univ j)))
        exact Finset.le_sup (f := fun k => c k + g (v j)) (by simp)
    refine ⟨Finset.univ.image v, fun w => ({j | v j = w} : Finset J).sup c, by simp, ?_,
      fun i => ?_⟩
    · simpa [hc] using key 0
    · rw [hx i, key fun w => w i]

/-- The point with the additional coordinate `0`, at the index `none`. -/
def homogenize (z : ι → WithBot ℝ) : Option ι → WithBot ℝ := fun i => i.elim 0 z

@[simp] theorem homogenize_none (z : ι → WithBot ℝ) : homogenize z none = 0 := rfl

@[simp] theorem homogenize_some (z : ι → WithBot ℝ) (i : ι) : homogenize z (some i) = z i := rfl

@[simp] theorem homogenize_zero : homogenize (0 : ι → WithBot ℝ) = 0 := by
  ext (_ | i) <;> rfl

/-- **The `i`-th affine sector** of a point `p`: the points `z` with `z i + p k ≥ z k + p i` for all
`k`, where the additional coordinates of `z` and `p` are `0` (equation (3) of
arXiv:1912.11262). -/
def affineSector (p : ι → WithBot ℝ) (i : Option ι) : Set (ι → WithBot ℝ) :=
  {z | ∀ k, homogenize z k + homogenize p i ≤ homogenize z i + homogenize p k}

/-- The indices of the affine sectors of `p` that contain `v`. This is the set `𝒩_p(v)` of
arXiv:1912.11262. -/
def sectorIndices (p v : ι → WithBot ℝ) : Set (Option ι) := {i | v ∈ affineSector p i}

theorem mem_sectorIndices {p : ι → WithBot ℝ} {i : Option ι} : i ∈ sectorIndices p v ↔
    ∀ k, homogenize v k + homogenize p i ≤ homogenize v i + homogenize p k := Iff.rfl

theorem mem_sectorIndices_zero {i : Option ι} :
    i ∈ sectorIndices 0 v ↔ ∀ k, homogenize v k ≤ homogenize v i := by
  simp [mem_sectorIndices]

/-- **The covector graph** of a point `p` with respect to points `V e`, `e ∈ E`: the bipartite graph
between `E` and the set of sectors where `e` and `i` are adjacent if `V e` is in the `i`-th affine
sector of `p`. -/
def covectorGraph (p : ι → WithBot ℝ) (V : E → ι → WithBot ℝ) : SimpleGraph (E ⊕ Option ι) :=
  SimpleGraph.fromRel fun a b => ∃ e i, a = .inl e ∧ b = .inr i ∧ i ∈ sectorIndices p (V e)

theorem covectorGraph_adj {p : ι → WithBot ℝ} {V : E → ι → WithBot ℝ} {e : E} {i : Option ι} :
    (covectorGraph p V).Adj (.inl e) (.inr i) ↔ i ∈ sectorIndices p (V e) := by
  simp [covectorGraph]

theorem isBipartiteWith_covectorGraph (p : ι → WithBot ℝ) (V : E → ι → WithBot ℝ) :
    (covectorGraph p V).IsBipartiteWith (range .inl) (range .inr) := by
  refine ⟨isCompl_range_inl_range_inr.disjoint, ?_⟩
  rintro _ _ ⟨-, ⟨e, i, rfl, rfl, -⟩ | ⟨e, i, rfl, rfl, -⟩⟩
  · exact .inl ⟨⟨e, rfl⟩, ⟨i, rfl⟩⟩
  · exact .inr ⟨⟨i, rfl⟩, ⟨e, rfl⟩⟩

theorem homogenize_coe (p : ι → ℝ) (i : Option ι) :
    homogenize (fun i => (p i : WithBot ℝ)) i = ((i.elim 0 p : ℝ) : WithBot ℝ) := by
  cases i <;> rfl

/-- If `v` is in some sector of `p`, then a multiple of `v` is below `p` and agrees with `p` at the
indices of all sectors that contain `v`. -/
private theorem exists_scale (p : ι → ℝ) (v : ι → WithBot ℝ) :
    ∃ c : WithBot ℝ, (∀ k, c + homogenize v k ≤ homogenize (fun i => (p i : WithBot ℝ)) k) ∧
      ∀ i ∈ sectorIndices (fun i => (p i : WithBot ℝ)) v,
        c + homogenize v i = homogenize (fun i => (p i : WithBot ℝ)) i := by
  rcases (sectorIndices (fun i => (p i : WithBot ℝ)) v).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · exact ⟨⊥, by simp, by simp [h]⟩
  rw [mem_sectorIndices] at hi
  simp only [homogenize_coe] at hi ⊢
  obtain ⟨r, hr⟩ : ∃ r : ℝ, homogenize v i = r := by
    have h := hi none
    refine (WithBot.ne_bot_iff_exists.1 fun h0 => ?_).imp fun _ h => h.symm
    rw [h0, homogenize_none, zero_add, WithBot.bot_add, le_bot_iff] at h
    exact WithBot.coe_ne_bot h
  have h1 : ∀ k, ((i.elim 0 p - r : ℝ) : WithBot ℝ) + homogenize v k ≤ (k.elim 0 p : ℝ) :=
      fun k => by
    have h := hi k
    rw [hr] at h
    cases hk : homogenize v k with
    | bot => simp
    | coe s =>
      rw [hk] at h
      norm_cast at h ⊢
      linarith
  refine ⟨((i.elim 0 p - r : ℝ) : WithBot ℝ), h1, fun j hj => (h1 j).antisymm ?_⟩
  have h := mem_sectorIndices.1 hj i
  simp only [homogenize_coe, hr] at h
  cases hk : homogenize v j with
  | bot => simp [hk, ← WithBot.coe_add] at h
  | coe s =>
    rw [hk] at h
    norm_cast at h ⊢
    linarith

/-- **The tropical Farkas lemma** (Lemma 2.6 of arXiv:1912.11262; Proposition 9 of Develin and
Sturmfels). A point `p` with finite coordinates is in the tropical convex hull of `S` if and only if
every affine sector of `p` contains a point of `S`. -/
theorem coe_mem_tropicalConvexHull_iff [Finite ι] :
    (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull S ↔
      ∀ i, ∃ v ∈ S, i ∈ sectorIndices (fun i => (p i : WithBot ℝ)) v := by
  classical
  constructor
  · rintro ⟨s, c, hs, hc, hx⟩ i
    have h1 : ∀ k, homogenize (fun i => (p i : WithBot ℝ)) k =
        s.sup fun v => c v + homogenize v k := by
      rintro (_ | k)
      · simpa using hc.symm
      · exact hx k
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hc
    obtain ⟨v, hv, hvi⟩ := Finset.exists_mem_eq_sup s hne fun v => c v + homogenize v i
    refine ⟨v, hs hv, mem_sectorIndices.2 fun k => ?_⟩
    rw [h1 i, hvi, h1 k, ← add_assoc, add_comm _ (homogenize v i)]
    exact add_le_add_right
      ((add_comm _ _).trans_le (Finset.le_sup (f := fun v => c v + homogenize v k) hv)) _
  · intro h
    have := Fintype.ofFinite ι
    choose v hvS hv using h
    choose c hc hc' using exists_scale p
    have h1 : ∀ k, ((Finset.univ.image v).sup fun w => c w + homogenize w k) =
        homogenize (fun i => (p i : WithBot ℝ)) k := fun k =>
      le_antisymm (Finset.sup_le fun w _ => hc w k) ((hc' _ k (hv k)).symm.trans_le
        (Finset.le_sup (f := fun w => c w + homogenize w k)
          (Finset.mem_image_of_mem v (Finset.mem_univ k))))
    refine ⟨Finset.univ.image v, c, ?_, ?_, fun i => (h1 (some i)).symm⟩
    · simpa [range_subset_iff] using hvS
    · simpa using h1 none

/-- The case `p = 0` of `coe_mem_tropicalConvexHull_iff`. -/
theorem zero_mem_tropicalConvexHull_iff [Finite ι] :
    0 ∈ tropicalConvexHull S ↔ ∀ i, ∃ v ∈ S, i ∈ sectorIndices 0 v :=
  coe_mem_tropicalConvexHull_iff (p := 0)

/-- **The tropical Farkas lemma for the covector graph** (Lemma 2.6 of arXiv:1912.11262). A point
`p` with finite coordinates is in the tropical convex hull of the points `V e` if and only if no
sector is isolated in the covector graph. -/
theorem coe_mem_tropicalConvexHull_range_iff_covectorGraph [Finite ι] (V : E → ι → WithBot ℝ) :
    (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (range V) ↔
      ∀ i, ¬(covectorGraph (fun i => (p i : WithBot ℝ)) V).IsIsolated (.inr i) := by
  rw [coe_mem_tropicalConvexHull_iff]
  refine forall_congr' fun i => ?_
  rw [exists_range_iff, SimpleGraph.IsIsolated]
  push Not
  constructor
  · rintro ⟨e, he⟩
    exact ⟨.inl e, (covectorGraph_adj.2 he).symm⟩
  · rintro ⟨e | j, h⟩
    · exact ⟨e, covectorGraph_adj.1 h.symm⟩
    · simp [covectorGraph] at h

/-- Every point is in an affine sector of a point `p` with finite coordinates. So no point `V e` is
isolated in the covector graph. -/
theorem sectorIndices_coe_nonempty [Finite ι] (p : ι → ℝ) (v : ι → WithBot ℝ) :
    (sectorIndices (fun i => (p i : WithBot ℝ)) v).Nonempty := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun k : Option ι =>
    homogenize v k + ((-(k.elim 0 p) : ℝ) : WithBot ℝ)
  refine ⟨i, mem_sectorIndices.2 fun k => ?_⟩
  have h := hi k
  simp only [homogenize_coe]
  cases hk : homogenize v k with
  | bot => simp
  | coe s =>
    cases hj : homogenize v i with
    | bot => simp [hj, hk, ← WithBot.coe_add] at h
    | coe t =>
      rw [hj, hk] at h
      norm_cast at h ⊢
      linarith

theorem sectorIndices_zero_nonempty [Finite ι] (v : ι → WithBot ℝ) :
    (sectorIndices 0 v).Nonempty :=
  sectorIndices_coe_nonempty 0 v

/-- Every nonempty set `N` of sectors of `0` is the set of the sectors that contain some point `v`.
-/
theorem exists_sectorIndices_zero_eq {N : Set (Option ι)} (hN : N.Nonempty) :
    ∃ v : ι → WithBot ℝ, sectorIndices 0 v = N := by
  classical
  obtain ⟨j, hj⟩ := hN
  by_cases h0 : none ∈ N
  · refine ⟨fun i => if some i ∈ N then 0 else ⊥, ?_⟩
    ext i
    have h1 : ∀ k, homogenize (fun i => if some i ∈ N then (0 : WithBot ℝ) else ⊥) k =
        if k ∈ N then 0 else ⊥ := by
      rintro (_ | k)
      · simp [h0]
      · rfl
    simp only [mem_sectorIndices_zero, h1]
    constructor
    · intro h
      by_contra hi
      simpa [h0, hi] using h none
    · intro hi k
      split_ifs <;> simp
  · refine ⟨fun i => if some i ∈ N then 1 else 0, ?_⟩
    ext i
    have h1 : ∀ k, homogenize (fun i => if some i ∈ N then (1 : WithBot ℝ) else 0) k =
        if k ∈ N then 1 else 0 := by
      rintro (_ | k)
      · simp [h0]
      · rfl
    simp only [mem_sectorIndices_zero, h1]
    constructor
    · intro h
      by_contra hi
      have h2 := h j
      simp only [hj, hi, ite_true, ite_false] at h2
      exact absurd h2 (by norm_cast)
    · intro hi k
      simp only [hi, ite_true]
      split_ifs
      · exact le_rfl
      · norm_cast

end TopComb.TropicalConvexity
