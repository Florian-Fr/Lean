module

public import TopComb.CubeComplexes.CubicalComplex
public import TopComb.CubeComplexes.SimplyConnectedSquare

/-!
# The squares of a cubical complex

* `TopComb.CubeComplexes.CubicalComplex.exists_coordinates`: coordinates of a cube with a given
  vertex as origin.
* `TopComb.CubeComplexes.CubicalComplex.squareComplex`: the square complex of a cubical complex. Its
  oriented edges are the darts of the `1`-skeleton.
* `TopComb.CubeComplexes.CubicalComplex.isNonpositivelyCurved`: **a cubical complex with flag links
  has a nonpositively curved square complex.**
* `TopComb.CubeComplexes.CubicalComplex.pathHomotopic_nil_of_mem_cube`: closed edge paths in a
  cube are null-homotopic.

## References

* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000).
-/

@[expose] public section

open Set Function
open scoped symmDiff

namespace TopComb.CubeComplexes.CubicalComplex

variable {V : Type*} {K : CubicalComplex V} {C D : Set V} {x y z w : V}

/-- The parametrization of a cube describes its edges: they correspond to pairs of subsets that
differ in one element. -/
theorem adj_iff_of_param {n : ℕ} {φ : Finset (Fin n) → V} (hφ : Injective φ)
    (hface : ∀ D ⊆ range φ, D ∈ K.cubes ↔ ∃ A B, A ⊆ B ∧ D = φ '' Icc A B) (A B : Finset (Fin n)) :
    K.graph.Adj (φ A) (φ B) ↔ ∃ i, B = A ∆ {i} := by
  have hsub : ({φ A, φ B} : Set V) ⊆ range φ := by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hpair : ({φ A, φ B} : Set V) = φ '' {A, B} := by rw [image_pair]
  have hcov (X Y : Finset (Fin n)) (hXY : X ⊆ Y) (hne : X ≠ Y)
      (h : ∀ Z, X ⊆ Z → Z ⊆ Y → Z = X ∨ Z = Y) : ∃ i, i ∉ X ∧ Y = insert i X := by
    obtain ⟨i, hiY, hiX⟩ := Finset.exists_of_ssubset (hXY.ssubset_of_ne hne)
    refine ⟨i, hiX, ((h (insert i X) (Finset.subset_insert _ _)
      (Finset.insert_subset hiY hXY)).resolve_left fun h => ?_).symm⟩
    exact hiX (h ▸ Finset.mem_insert_self i X)
  rw [graph_adj, hφ.ne_iff, hface _ hsub, hpair]
  constructor
  · rintro ⟨hne, X, Y, hXY, h⟩
    replace h := hφ.image_injective h
    have hX : X ∈ ({A, B} : Set (Finset (Fin n))) := h ▸ ⟨subset_rfl, hXY⟩
    have hY : Y ∈ ({A, B} : Set (Finset (Fin n))) := h ▸ ⟨hXY, subset_rfl⟩
    have hA : A ∈ Icc X Y := h ▸ mem_insert A _
    have hB : B ∈ Icc X Y := h ▸ mem_insert_of_mem A rfl
    have hne' : X ≠ Y := by
      rintro rfl
      exact hne ((hA.2.antisymm hA.1).trans (hB.1.antisymm hB.2))
    obtain ⟨i, hi, rfl⟩ := hcov X Y hXY hne' fun Z h₁ h₂ => by
      have hZ : Z ∈ ({A, B} : Set (Finset (Fin n))) := h ▸ ⟨h₁, h₂⟩
      rcases hX with rfl | hX <;> rcases hY with rfl | hY <;> rcases hZ with rfl | hZ <;>
        simp_all
    refine ⟨i, ?_⟩
    rcases hX with rfl | hX <;> rcases hY with hY | hY
    · exact absurd hY.symm hne'
    · rw [← hY]; ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
    · rw [← hY, ← show X = B from hX]
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
    · exact absurd ((show X = B from hX).trans (show _ = B from hY).symm) hne'
  · rintro ⟨i, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · have := Finset.ext_iff.1 h i
      simp [Finset.mem_symmDiff] at this
    · by_cases hi : i ∈ A
      · refine ⟨A ∆ {i}, A, fun j hj => ?_, congrArg _ (Set.ext fun Z => ⟨?_, ?_⟩)⟩
        · simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
          rcases hj with hj | ⟨rfl, hj⟩
          exacts [hj.1, hi]
        · rintro (rfl | rfl)
          · refine ⟨fun j hj => ?_, subset_rfl⟩
            simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
            rcases hj with hj | ⟨rfl, hj⟩
            exacts [hj.1, hi]
          · refine ⟨subset_rfl, fun j hj => ?_⟩
            simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
            rcases hj with hj | ⟨rfl, hj⟩
            exacts [hj.1, hi]
        · rintro ⟨h₁, h₂⟩
          by_cases hiZ : i ∈ Z
          · refine Or.inl (h₂.antisymm fun j hj => ?_)
            by_cases hji : j = i
            · exact hji ▸ hiZ
            · exact h₁ (by simp [Finset.mem_symmDiff, hj, hji])
          · refine Or.inr (Finset.Subset.antisymm (fun j hj => ?_) h₁)
            have : j ≠ i := by rintro rfl; exact hiZ hj
            simp [Finset.mem_symmDiff, h₂ hj, this]
      · refine ⟨A, A ∆ {i}, fun j hj => ?_, congrArg _ (Set.ext fun Z => ⟨?_, ?_⟩)⟩
        · have : j ≠ i := by rintro rfl; exact hi hj
          simp [Finset.mem_symmDiff, hj, this]
        · have hsub : A ⊆ A ∆ {i} := fun j hj => by
            have : j ≠ i := by rintro rfl; exact hi hj
            simp [Finset.mem_symmDiff, hj, this]
          rintro (rfl | rfl)
          exacts [⟨subset_rfl, hsub⟩, ⟨hsub, subset_rfl⟩]
        · rintro ⟨h₁, h₂⟩
          by_cases hiZ : i ∈ Z
          · refine Or.inr (h₂.antisymm fun j hj => ?_)
            simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
            rcases hj with hj | ⟨rfl, hj⟩
            exacts [h₁ hj.1, hiZ]
          · refine Or.inl (Finset.Subset.antisymm (fun j hj => ?_) h₁)
            have h₃ := h₂ hj
            simp only [Finset.mem_symmDiff, Finset.mem_singleton] at h₃
            rcases h₃ with h₃ | ⟨rfl, -⟩
            exacts [h₃.1, absurd hj hiZ]

/-- **Coordinates of a cube.** A cube with a chosen vertex `x` is parametrized by the subsets of a
finite set, with `x` corresponding to the empty set, such that the edges are the pairs of subsets
that differ in one element. -/
theorem exists_coordinates (hC : C ∈ K.cubes) (hx : x ∈ C) :
    ∃ (n : ℕ) (ψ : Finset (Fin n) → V), Injective ψ ∧ C = range ψ ∧ ψ ∅ = x ∧
      ∀ A B, K.graph.Adj (ψ A) (ψ B) ↔ ∃ i, B = A ∆ {i} := by
  obtain ⟨n, φ, hφ, rfl, hface⟩ := K.exists_param C hC
  obtain ⟨X, rfl⟩ := hx
  refine ⟨n, fun A => φ (X ∆ A), hφ.comp (symmDiff_right_injective X), ?_, ?_, fun A B => ?_⟩
  · ext y
    constructor
    · rintro ⟨A, rfl⟩; exact ⟨X ∆ A, congrArg φ (symmDiff_symmDiff_cancel_left X A)⟩
    · rintro ⟨A, rfl⟩; exact ⟨_, rfl⟩
  · exact congrArg φ (symmDiff_bot X)
  · rw [adj_iff_of_param hφ hface]
    refine exists_congr fun i => ?_
    rw [symmDiff_assoc, (symmDiff_right_injective X).eq_iff]

/-- In coordinates, two neighbours `{i}` and `{j}` of the origin have only the common neighbour
`{i, j}` besides the origin. -/
theorem eq_pair_of_adj {n : ℕ} {ψ : Finset (Fin n) → V}
    (hadj : ∀ A B, K.graph.Adj (ψ A) (ψ B) ↔ ∃ i, B = A ∆ {i}) {i j : Fin n} {A : Finset (Fin n)}
    (hij : i ≠ j) (h₁ : K.graph.Adj (ψ {i}) (ψ A)) (h₂ : K.graph.Adj (ψ {j}) (ψ A)) (hA : A ≠ ∅) :
    A = {i, j} := by
  obtain ⟨k, rfl⟩ := (hadj _ _).1 h₁
  obtain ⟨l, hl⟩ := (hadj _ _).1 h₂
  have hik : i ≠ k := by rintro rfl; exact hA (symmDiff_self _)
  have h₃ := Finset.ext_iff.1 hl
  have h₄ := h₃ i
  have h₅ := h₃ j
  simp only [Finset.mem_symmDiff, Finset.mem_singleton] at h₄ h₅
  have hkj : k = j := by
    by_contra hkj
    have hjl : l = j := by by_contra hjl; simp_all [eq_comm]
    simp_all
  subst hkj
  ext m
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · tauto
  · rintro (rfl | rfl)
    exacts [Or.inl ⟨rfl, hij⟩, Or.inr ⟨rfl, hij.symm⟩]

theorem adj_origin {n : ℕ} {ψ : Finset (Fin n) → V}
    (hadj : ∀ A B, K.graph.Adj (ψ A) (ψ B) ↔ ∃ i, B = A ∆ {i}) {A : Finset (Fin n)}
    (h : K.graph.Adj (ψ ∅) (ψ A)) : ∃ i, A = {i} := by
  obtain ⟨i, rfl⟩ := (hadj _ _).1 h
  exact ⟨i, bot_symmDiff _⟩

/-- Two different neighbours `y, z` of `x` in a cube have only one further common neighbour in the
cube. -/
theorem eq_of_square (hC : C ∈ K.cubes) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hyz : y ≠ z)
    (hxy : K.graph.Adj x y) (hxz : K.graph.Adj x z) {w w' : V} (hw : w ∈ C) (hw' : w' ∈ C)
    (hwx : w ≠ x) (hwx' : w' ≠ x) (hyw : K.graph.Adj y w) (hzw : K.graph.Adj z w)
    (hyw' : K.graph.Adj y w') (hzw' : K.graph.Adj z w') : w = w' := by
  obtain ⟨n, ψ, hψ, rfl, rfl, hadj⟩ := exists_coordinates hC hx
  obtain ⟨Y, rfl⟩ := hy
  obtain ⟨Z, rfl⟩ := hz
  obtain ⟨W, rfl⟩ := hw
  obtain ⟨W', rfl⟩ := hw'
  obtain ⟨i, rfl⟩ := adj_origin hadj hxy
  obtain ⟨j, rfl⟩ := adj_origin hadj hxz
  have hij : i ≠ j := by rintro rfl; exact hyz rfl
  rw [eq_pair_of_adj hadj hij hyw hzw fun h => hwx (h ▸ rfl),
    eq_pair_of_adj hadj hij hyw' hzw' fun h => hwx' (h ▸ rfl)]

/-- Two different neighbours `y, z` of `x` in a cube have a further common neighbour in the cube. -/
theorem exists_square (hC : C ∈ K.cubes) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hyz : y ≠ z)
    (hxy : K.graph.Adj x y) (hxz : K.graph.Adj x z) :
    ∃ w ∈ C, w ≠ x ∧ K.graph.Adj y w ∧ K.graph.Adj z w := by
  obtain ⟨n, ψ, hψ, rfl, rfl, hadj⟩ := exists_coordinates hC hx
  obtain ⟨Y, rfl⟩ := hy
  obtain ⟨Z, rfl⟩ := hz
  obtain ⟨i, rfl⟩ := adj_origin hadj hxy
  obtain ⟨j, rfl⟩ := adj_origin hadj hxz
  have hij : i ≠ j := by rintro rfl; exact hyz rfl
  refine ⟨_, ⟨{i} ∆ {j}, rfl⟩, hψ.ne fun h => hij ?_, (hadj _ _).2 ⟨j, rfl⟩,
    (hadj _ _).2 ⟨i, symmDiff_comm _ _⟩⟩
  exact Finset.singleton_injective (symmDiff_eq_bot.1 h)

/-- If a cube contains three vertices of a square, then it contains the fourth. -/
theorem mem_of_square (hC : C ∈ K.cubes) (hD : D ∈ K.cubes) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hx' : x ∈ D) (hy' : y ∈ D) (hz' : z ∈ D) (hyz : y ≠ z)
    (hxy : K.graph.Adj x y) (hxz : K.graph.Adj x z) (hw : w ∈ D)
    (hwx : w ≠ x) (hyw : K.graph.Adj y w) (hzw : K.graph.Adj z w) : w ∈ C := by
  obtain ⟨w', hw', hwx', h₁, h₂⟩ := exists_square (K.inter_mem C hC D hD ⟨x, hx, hx'⟩)
    ⟨hx, hx'⟩ ⟨hy, hy'⟩ ⟨hz, hz'⟩ hyz hxy hxz
  rw [eq_of_square hD hx' hy' hz' hyz hxy hxz hw hw'.2 hwx hwx' hyw hzw h₁ h₂]
  exact hw'.1

variable (K) in
/-- **The square complex of a cubical complex.** Its oriented edges are the darts of the
`1`-skeleton, and its squares are the squares of the cubes. -/
def squareComplex : SquareComplex V K.graph.Dart where
  src e := e.fst
  tgt e := e.snd
  rev e := e.symm
  rev_rev e := e.symm_symm
  src_rev _ := rfl
  flip e f e' f' := e.snd = f.fst ∧ e'.snd = f'.fst ∧ e.fst = e'.fst ∧ f.snd = f'.snd ∧
    e.snd ≠ e'.snd ∧ e.fst ≠ f.snd ∧
      ∃ C ∈ K.cubes, e.fst ∈ C ∧ e.snd ∈ C ∧ e'.snd ∈ C ∧ f.snd ∈ C
  tgt_eq_src_of_flip h := h.1
  src_eq_src_of_flip h := h.2.2.1
  flip_symm := by
    rintro e f e' f' ⟨h₁, h₂, h₃, h₄, h₅, h₆, C, hC, a, b, c, d⟩
    exact ⟨h₂, h₁, h₃.symm, h₄.symm, h₅.symm, h₃ ▸ h₄ ▸ h₆, C, hC, h₃ ▸ a, c, b, h₄ ▸ d⟩
  flip_rotate := by
    rintro e f e' f' ⟨h₁, h₂, h₃, h₄, h₅, h₆, C, hC, a, b, c, d⟩
    refine ⟨h₃.symm, h₄.symm, h₂, h₁, ?_, h₅.symm, C, hC, c, ?_, ?_, b⟩
    · change e'.fst ≠ f'.snd
      rw [← h₃, ← h₄]; exact h₆
    · change e'.fst ∈ C
      rw [← h₃]; exact a
    · rw [← h₄]; exact d

theorem squareComplex_flip {e f e' f' : K.graph.Dart} : K.squareComplex.flip e f e' f' ↔
    e.snd = f.fst ∧ e'.snd = f'.fst ∧ e.fst = e'.fst ∧ f.snd = f'.snd ∧
    e.snd ≠ e'.snd ∧ e.fst ≠ f.snd ∧
      ∃ C ∈ K.cubes, e.fst ∈ C ∧ e.snd ∈ C ∧ e'.snd ∈ C ∧ f.snd ∈ C := Iff.rfl

/-- The `1`-skeleton of the square complex is that of the cubical complex. -/
theorem skeleton_squareComplex : K.squareComplex.skeleton = K.graph := by
  ext x y
  constructor
  · rintro ⟨-, e, rfl, rfl⟩; exact e.adj
  · intro h; exact ⟨h.ne, ⟨(x, y), h⟩, rfl, rfl⟩

/-- **The square complex of a cubical complex with flag links is nonpositively curved.** -/
theorem isNonpositivelyCurved (hK : K.HasFlagLinks) : K.squareComplex.IsNonpositivelyCurved where
  ne_of_flip := by
    rintro e f e' f' ⟨h₁, h₂, -, -, h₅, -⟩ rfl
    exact h₅ (h₁.trans h₂.symm)
  unique_of_flip := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨_, d⟩, hbd⟩ ⟨⟨_, b₁⟩, hab₁⟩ ⟨⟨_, _⟩, hbd₁⟩ ⟨⟨_, b₂⟩, hab₂⟩ ⟨⟨_, _⟩, hbd₂⟩
      ⟨rfl, rfl, rfl, rfl, h₅, h₆, C, hC, a₁, a₂, a₃, a₄⟩
      ⟨-, rfl, rfl, rfl, h₅', h₆', D, hD, c₁, c₂, c₃, c₄⟩
    dsimp only at *
    have h₁ : b₁ ∈ D := mem_of_square hD hC (x := b) c₂ c₁ c₄ a₂ a₁ a₄ h₆ hab.symm hbd a₃ h₅.symm
      hab₁ hbd₁.symm
    obtain rfl : b₁ = b₂ := eq_of_square hD c₂ c₁ c₄ h₆ hab.symm hbd h₁ c₃ h₅.symm h₅'.symm
      hab₁ hbd₁.symm hab₂ hbd₂.symm
    exact ⟨rfl, rfl⟩
  cube := by
    rintro ⟨⟨p, y⟩, hpy⟩ ⟨⟨y₁, z⟩, hyz⟩ ⟨⟨p₁, x⟩, hpx⟩ ⟨⟨x₁, z₁⟩, hxz⟩ ⟨⟨r, q⟩, hrq⟩
      ⟨⟨q₁, x₂⟩, hqx⟩ ⟨⟨r₁, p₂⟩, hrp⟩ ⟨⟨q₂, w⟩, hqw⟩ ⟨⟨w₁, z₂⟩, hwz⟩
      ⟨d₁, d₂, d₃, d₄, h₁, h₂, C₁, hC₁, a₁, a₂, a₃, a₄⟩
      ⟨d₅, d₆, d₇, d₈, h₃, h₄, C₂, hC₂, b₁, b₂, b₃, b₄⟩
      ⟨-, d₉, d₁₀, d₁₁, h₅, h₆, C₃, hC₃, c₁, c₂, c₃, c₄⟩
    dsimp only at *
    subst d₁ d₂ d₃ d₄ d₅
    replace d₆ := d₆.symm
    replace d₈ := d₈.symm
    subst d₆ d₇ d₈ d₉ d₁₀ d₁₁
    -- the three neighbours of `x` lie in a cube
    obtain ⟨C, hC, hx, hN⟩ := hK x {p, q, z} (by simp) (by
      rintro _ (rfl | rfl | rfl)
      exacts [hpx.symm, hqx.symm, hxz]) (by
      rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl)
      · exact ⟨C₁, hC₁, a₃, a₁, a₁⟩
      · exact ⟨C₂, hC₂, b₄, b₃, b₂⟩
      · exact ⟨C₁, hC₁, a₃, a₁, a₄⟩
      · exact ⟨C₂, hC₂, b₄, b₂, b₃⟩
      · exact ⟨C₂, hC₂, b₄, b₂, b₂⟩
      · exact ⟨C₃, hC₃, c₂, c₁, c₄⟩
      · exact ⟨C₁, hC₁, a₃, a₄, a₁⟩
      · exact ⟨C₃, hC₃, c₂, c₄, c₁⟩
      · exact ⟨C₁, hC₁, a₃, a₄, a₄⟩)
    have hp : p ∈ C := hN (by simp)
    have hq : q ∈ C := hN (by simp)
    have hz : z ∈ C := hN (by simp)
    have hr : r ∈ C := mem_of_square hC hC₂ hx hp hq b₄ b₃ b₂ h₃.symm hpx.symm hqx.symm b₁ h₄
      hrp.symm hrq.symm
    have hy : y ∈ C := mem_of_square hC hC₁ hx hp hz a₃ a₁ a₄ h₂ hpx.symm hxz a₂ h₁ hpy hyz.symm
    have hw : w ∈ C := mem_of_square hC hC₃ hx hq hz c₂ c₁ c₄ h₆ hqx.symm hxz c₃ h₅.symm hqw
      hwz.symm
    obtain ⟨n, ψ, hψ, rfl, rfl, hadj⟩ := exists_coordinates hC hx
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    obtain ⟨Z, rfl⟩ := hz
    obtain ⟨R, rfl⟩ := hr
    obtain ⟨Y, rfl⟩ := hy
    obtain ⟨W, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := adj_origin hadj hpx.symm
    obtain ⟨j, rfl⟩ := adj_origin hadj hqx.symm
    obtain ⟨k, rfl⟩ := adj_origin hadj hxz
    have hij : i ≠ j := by rintro rfl; exact h₃ rfl
    have hik : i ≠ k := by rintro rfl; exact h₂ rfl
    have hjk : j ≠ k := by rintro rfl; exact h₆ rfl
    obtain rfl := eq_pair_of_adj hadj hij hrp.symm hrq.symm fun h => h₄ (h ▸ rfl)
    obtain rfl := eq_pair_of_adj hadj hik hpy hyz.symm fun h => h₁ (h ▸ rfl)
    obtain rfl := eq_pair_of_adj hadj hjk hqw hwz.symm fun h => h₅ (h ▸ rfl)
    have e₁ : K.graph.Adj (ψ {i, j}) (ψ {i, j, k}) := (hadj _ _).2 ⟨k, by
      ext m; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [*, Ne.symm]
      · tauto⟩
    have e₂ : K.graph.Adj (ψ {i, j, k}) (ψ {i, k}) := ((hadj _ _).2 ⟨j, by
      ext m; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [*, Ne.symm]
      · tauto⟩ : K.graph.Adj (ψ {i, k}) (ψ {i, j, k})).symm
    have e₃ : K.graph.Adj (ψ {i, j, k}) (ψ {j, k}) := ((hadj _ _).2 ⟨i, by
      ext m; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [*, Ne.symm]
      · tauto⟩ : K.graph.Adj (ψ {j, k}) (ψ {i, j, k})).symm
    refine ⟨⟨(_, _), e₁⟩, ⟨(_, _), e₂⟩, ⟨(_, _), e₃⟩, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, hψ.ne fun h => ?_, hψ.ne fun h => ?_, _, hC, ⟨_, rfl⟩, ⟨_, rfl⟩,
        ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · simpa [hij.symm] using Finset.ext_iff.1 h j
      · simpa [hij.symm, hjk] using Finset.ext_iff.1 h j
    · refine ⟨rfl, rfl, rfl, rfl, hψ.ne fun h => ?_, hψ.ne fun h => ?_, _, hC, ⟨_, rfl⟩, ⟨_, rfl⟩,
        ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · simpa [hij] using Finset.ext_iff.1 h i
      · simpa [hij, hik] using Finset.ext_iff.1 h i
    · refine ⟨rfl, rfl, rfl, rfl, hψ.ne fun h => ?_, hψ.ne fun h => ?_, _, hC, ⟨_, rfl⟩, ⟨_, rfl⟩,
        ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · simpa [hij, hik] using Finset.ext_iff.1 h i
      · simpa [hik] using Finset.ext_iff.1 h i

/-! ### Edge paths in a cube -/

/-- An edge path from `x` to `y` all of whose edges lie in the set `C`. -/
def IsPathIn (K : CubicalComplex V) (C : Set V) (x : V) (w : List K.graph.Dart) (y : V) : Prop :=
  K.squareComplex.IsPath x w y ∧ ∀ e ∈ w, e.fst ∈ C ∧ e.snd ∈ C

theorem IsPathIn.mono {w : List K.graph.Dart} (h : K.IsPathIn C x w y) (hCD : C ⊆ D) :
    K.IsPathIn D x w y := ⟨h.1, fun e he => ⟨hCD (h.2 e he).1, hCD (h.2 e he).2⟩⟩

theorem IsPathIn.append {w w' : List K.graph.Dart} (h : K.IsPathIn C x w y)
    (h' : K.IsPathIn C y w' z) : K.IsPathIn C x (w' ++ w) z :=
  ⟨SquareComplex.isPath_append_iff.2 ⟨y, h.1, h'.1⟩, fun e he =>
    (List.mem_append.1 he).elim (h'.2 e) (h.2 e)⟩

/-- Any two vertices of a cube are joined by an edge path in the cube. -/
theorem exists_isPathIn (hC : C ∈ K.cubes) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ w, K.IsPathIn C x w y := by
  obtain ⟨n, ψ, hψ, rfl, rfl, hadj⟩ := exists_coordinates hC hx
  obtain ⟨Y, rfl⟩ := hy
  induction Y using Finset.induction_on with
  | empty => exact ⟨[], .nil, by simp⟩
  | insert i Y hi ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    have h : K.graph.Adj (ψ Y) (ψ (insert i Y)) := (hadj _ _).2 ⟨i, by
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]⟩
    refine ⟨⟨(_, _), h⟩ :: w, .cons hw, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    exacts [⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hw' e he]

private theorem exists_last_direction {n : ℕ} {ψ : Finset (Fin n) → V} (hψ : Injective ψ)
    (hC : range ψ ∈ K.cubes) (hadj : ∀ A B, K.graph.Adj (ψ A) (ψ B) ↔ ∃ i, B = A ∆ {i})
    (A : Finset (Fin n)) (i : Fin n) (w : List K.graph.Dart) : ∀ B,
    K.IsPathIn (range ψ) (ψ A) w (ψ B) → i ∈ A ∆ B →
      ∃ (h : K.graph.Adj (ψ (B ∆ {i})) (ψ B)) (w' : List K.graph.Dart),
        K.IsPathIn (range ψ) (ψ A) w' (ψ (B ∆ {i})) ∧ w'.length + 1 = w.length ∧
          K.squareComplex.PathHomotopic w (⟨(_, _), h⟩ :: w') := by
  have hback (B : Finset (Fin n)) (i : Fin n) : K.graph.Adj (ψ (B ∆ {i})) (ψ B) :=
    ((hadj _ _).2 ⟨i, rfl⟩ : K.graph.Adj (ψ B) (ψ (B ∆ {i}))).symm
  induction w with
  | nil =>
    intro B hw hi
    rw [hψ (SquareComplex.isPath_nil_iff.1 hw.1), symmDiff_self] at hi
    exact absurd hi (Finset.notMem_empty i)
  | cons e w ih =>
    intro B hw hi
    obtain ⟨hw₁, hw₂⟩ := hw
    obtain ⟨h₁, h₂⟩ := SquareComplex.isPath_cons_iff.1 hw₁
    obtain ⟨⟨a, b⟩, hab⟩ := e
    obtain ⟨⟨B', hB'⟩, -⟩ := hw₂ _ (List.mem_cons_self)
    change ψ B' = a at hB'
    change b = ψ B at h₂
    subst hB' h₂
    change K.squareComplex.IsPath (ψ A) w (ψ B') at h₁
    obtain ⟨j, hj⟩ := (hadj _ _).1 (show K.graph.Adj (ψ B') (ψ B) from hab)
    obtain rfl : B' = B ∆ {j} := by rw [hj, symmDiff_symmDiff_cancel_right]
    have hw₃ : K.IsPathIn (range ψ) (ψ A) w (ψ (B ∆ {j})) :=
      ⟨h₁, fun e he => hw₂ e (List.mem_cons_of_mem _ he)⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨hab, w, hw₃, rfl, .refl _⟩
    · obtain ⟨h₃, w', h₄, h₅, h₆⟩ := ih _ hw₃ (by
        rw [← symmDiff_assoc, Finset.mem_symmDiff]
        exact Or.inl ⟨hi, by simpa using hij⟩)
      have hcomm : B ∆ {j} ∆ {i} = B ∆ {i} ∆ {j} := symmDiff_right_comm _ _ _
      have h₇ : K.graph.Adj (ψ (B ∆ {j} ∆ {i})) (ψ (B ∆ {i})) := by
        rw [hcomm]; exact hback _ _
      refine ⟨hback B i, ⟨(_, _), h₇⟩ :: w', ⟨.cons h₄.1, fun e he => ?_⟩, ?_, ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        exacts [⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, h₄.2 e he]
      · simp [h₅]
      · refine (h₆.cons _).trans (SquareComplex.FlipEquiv.of_flip ?_ w').pathHomotopic
        refine ⟨rfl, rfl, rfl, rfl, hψ.ne fun h => hij ?_, hψ.ne fun h => hij ?_, _, hC, ⟨_, rfl⟩,
          ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · exact (Finset.singleton_injective (symmDiff_right_injective B h)).symm
        · rw [symmDiff_assoc, symmDiff_eq_left] at h
          exact (Finset.singleton_injective (symmDiff_eq_bot.1 h)).symm

/-- **Closed edge paths in a cube are null-homotopic.** -/
theorem pathHomotopic_nil_of_mem_cube (hC : C ∈ K.cubes) (hx : x ∈ C) {w : List K.graph.Dart}
    (hw : K.IsPathIn C x w x) : K.squareComplex.PathHomotopic w [] := by
  obtain ⟨n, ψ, hψ, rfl, rfl, hadj⟩ := exists_coordinates hC hx
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => exact .refl _
    | cons e w =>
      obtain ⟨h₁, h₂⟩ := SquareComplex.isPath_cons_iff.1 hw.1
      obtain ⟨⟨a, b⟩, hab⟩ := e
      obtain ⟨⟨B, hB⟩, -⟩ := hw.2 _ (List.mem_cons_self)
      change ψ B = a at hB
      change b = ψ ∅ at h₂
      subst hB h₂
      obtain ⟨j, rfl⟩ := adj_origin hadj (show K.graph.Adj (ψ ∅) (ψ B) from hab.symm)
      obtain ⟨h₃, w', h₄, h₅, h₆⟩ := exists_last_direction hψ hC hadj ∅ j w {j}
        ⟨h₁, fun e he => hw.2 e (List.mem_cons_of_mem _ he)⟩ (by simp [Finset.mem_symmDiff])
      have hself : ({j} : Finset (Fin _)) ∆ {j} = ∅ := symmDiff_self _
      have h₇ : K.squareComplex.PathHomotopic (⟨(ψ {j}, ψ ∅), hab⟩ :: w) w' := by
        have h₈ (B : Finset (Fin _)) (hB : B = ∅) (h : K.graph.Adj (ψ B) (ψ {j})) :
            K.squareComplex.PathHomotopic
              (⟨(ψ {j}, ψ ∅), hab⟩ :: ⟨(ψ B, ψ {j}), h⟩ :: w') w' := by
          subst hB
          exact .backtrack (S := K.squareComplex) (⟨(ψ ∅, ψ {j}), h⟩ : K.graph.Dart) w'
        exact (h₆.cons _).trans (h₈ _ hself h₃)
      refine h₇.trans (ih w'.length ?_ (by rwa [hself] at h₄) rfl)
      simp only [List.length_cons] at hn
      omega

end TopComb.CubeComplexes.CubicalComplex
