module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Little cubes

A *little cube* is a map `c : I^d → I^d`, `I = [0, 1]`, which is a product of `d` increasing affine
maps `I → I`. It is determined by the vertices `a = c(0, …, 0)` and `b = c(1, …, 1)`, and
`0 ≤ a_s < b_s ≤ 1` for all `s`. The coordinates are indexed by an arbitrary set `ι` in place of
`{1, …, d}`.

* `LittleCube ι`: the little cubes, given by their vertices `lower` and `upper`; `LittleCube.toMap`
  is the map `I^ι → I^ι`, and `LittleCube.exists_toMap_eq_iff` says that these maps are the products
  of increasing affine maps;
* `LittleCube.comp`: the composition;
* `LittleCube.Separated`: some coordinate separates the two cubes; **`LittleCube.separated_iff`:
  this holds if and only if the images of the open cube are disjoint**;
* `CubeConfiguration ι n`: the space of the `n`-tuples of little cubes with disjoint interiors, and
  **`CubeConfiguration.isEmbedding_toMap`: its topology is the subspace topology of the space of
  continuous maps `I^ι ⊔ ⋯ ⊔ I^ι → I^ι`**.

These are Definitions 7.7 and 7.8 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

open Topology unitInterval

namespace TopComb

/-- **A little cube**: Definition 7.7 of arXiv:2004.12350. It is given by the vertices
`a = lower` and `b = upper`, and the map `I^ι → I^ι` is `x ↦ a + (b - a) x` in every coordinate. -/
@[ext]
structure LittleCube (ι : Type*) where
  /-- The vertex `c(0, …, 0)`. -/
  lower : ι → ℝ
  /-- The vertex `c(1, …, 1)`. -/
  upper : ι → ℝ
  lower_nonneg (s : ι) : 0 ≤ lower s
  lower_lt_upper (s : ι) : lower s < upper s
  upper_le_one (s : ι) : upper s ≤ 1

namespace LittleCube

variable {ι : Type*} (c c' c'' : LittleCube ι)

/-- The increasing affine map `t ↦ a_s + (b_s - a_s) t` for the coordinate `s`. -/
def coord (s : ι) (t : ℝ) : ℝ := c.lower s + (c.upper s - c.lower s) * t

theorem coord_zero (s : ι) : c.coord s 0 = c.lower s := by simp [coord]

theorem coord_one (s : ι) : c.coord s 1 = c.upper s := by simp [coord]

theorem strictMono_coord (s : ι) : StrictMono (c.coord s) := fun _ _ h ↦ by
  have := mul_lt_mul_of_pos_left h (sub_pos.2 (c.lower_lt_upper s))
  simp only [coord]
  linarith

theorem coord_mem (s : ι) {t : ℝ} (ht : t ∈ I) : c.coord s t ∈ I :=
  ⟨(c.lower_nonneg s).trans ((c.coord_zero s).ge.trans ((c.strictMono_coord s).monotone ht.1)),
    ((c.strictMono_coord s).monotone ht.2).trans ((c.coord_one s).le.trans (c.upper_le_one s))⟩

theorem continuous_coord (s : ι) : Continuous (c.coord s) := by
  unfold coord
  fun_prop

/-- The map `I^ι → I^ι` of a little cube. -/
def toMap : C(ι → I, ι → I) where
  toFun x s := ⟨c.coord s (x s), c.coord_mem s (x s).2⟩
  continuous_toFun := continuous_pi fun s ↦ ((c.continuous_coord s).comp
    (continuous_subtype_val.comp (continuous_apply s))).subtype_mk _

theorem coe_toMap (x : ι → I) (s : ι) : (c.toMap x s : ℝ) = c.coord s (x s) := rfl

theorem toMap_injective : Function.Injective (toMap (ι := ι)) := fun c c' h ↦ by
  have key (x : ι → I) (s : ι) : c.coord s (x s) = c'.coord s (x s) :=
    congrArg (fun f : C(ι → I, ι → I) ↦ (f x s : ℝ)) h
  exact LittleCube.ext
    (funext fun s ↦ by simpa only [Set.Icc.coe_zero, coord_zero] using key (fun _ ↦ 0) s)
    (funext fun s ↦ by simpa only [Set.Icc.coe_one, coord_one] using key (fun _ ↦ 1) s)

theorem injective_toMap : Function.Injective c.toMap := fun _ _ h ↦
  funext fun s ↦ Subtype.ext ((c.strictMono_coord s).injective
    (congrArg (fun z : ι → I ↦ (z s : ℝ)) h))

/-- **Definition 7.7 of arXiv:2004.12350**: the maps `I^ι → I^ι` of the little cubes are the
products of increasing affine maps `I → I`. -/
theorem exists_toMap_eq_iff (f : C(ι → I, ι → I)) : (∃ c : LittleCube ι, c.toMap = f) ↔
    ∃ a m : ι → ℝ, (∀ s, 0 < m s) ∧ ∀ x s, (f x s : ℝ) = a s + m s * x s := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.lower, fun s ↦ c.upper s - c.lower s, fun s ↦ sub_pos.2 (c.lower_lt_upper s),
      fun _ _ ↦ rfl⟩
  · rintro ⟨a, m, hm, h⟩
    refine ⟨⟨a, fun s ↦ a s + m s, fun s ↦ ?_, fun s ↦ lt_add_of_pos_right _ (hm s), fun s ↦ ?_⟩,
      ContinuousMap.ext fun x ↦ funext fun s ↦ Subtype.ext ?_⟩
    · simpa using (h (fun _ ↦ 0) s).symm.trans_ge (f (fun _ ↦ 0) s).2.1
    · simpa using (h (fun _ ↦ 1) s).symm.trans_le (f (fun _ ↦ 1) s).2.2
    · rw [coe_toMap, h, coord, add_sub_cancel_left]

/-! ### Composition -/

/-- The cube `I^ι` itself. -/
instance : One (LittleCube ι) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ one_pos, fun _ ↦ le_rfl⟩⟩

theorem coord_one_cube (s : ι) (t : ℝ) : (1 : LittleCube ι).coord s t = t := by
  change 0 + (1 - 0) * t = t
  ring

/-- The composition `c ∘ c'` of little cubes. -/
def comp : LittleCube ι where
  lower s := c.coord s (c'.lower s)
  upper s := c.coord s (c'.upper s)
  lower_nonneg s := (c.coord_mem s ⟨c'.lower_nonneg s,
    (c'.lower_lt_upper s).le.trans (c'.upper_le_one s)⟩).1
  lower_lt_upper s := c.strictMono_coord s (c'.lower_lt_upper s)
  upper_le_one s := (c.coord_mem s ⟨(c'.lower_nonneg s).trans (c'.lower_lt_upper s).le,
    c'.upper_le_one s⟩).2

theorem coord_comp (s : ι) (t : ℝ) : (c.comp c').coord s t = c.coord s (c'.coord s t) := by
  simp only [coord, comp]
  ring

theorem toMap_comp : (c.comp c').toMap = c.toMap.comp c'.toMap :=
  ContinuousMap.ext fun _ ↦ funext fun s ↦ Subtype.ext (c.coord_comp c' s _)

theorem toMap_one : (1 : LittleCube ι).toMap = .id _ :=
  ContinuousMap.ext fun _ ↦ funext fun s ↦ Subtype.ext (coord_one_cube s _)

theorem comp_assoc : (c.comp c').comp c'' = c.comp (c'.comp c'') :=
  toMap_injective (by simp only [toMap_comp, ContinuousMap.comp_assoc])

theorem one_comp : (1 : LittleCube ι).comp c = c :=
  toMap_injective (by rw [toMap_comp, toMap_one, ContinuousMap.id_comp])

theorem comp_one : c.comp 1 = c :=
  toMap_injective (by rw [toMap_comp, toMap_one, ContinuousMap.comp_id])

/-! ### Cubes with disjoint interiors -/

/-- Two little cubes are *separated* if, for some coordinate `s`, the intervals `(a_s, b_s)` and
`(a'_s, b'_s)` are disjoint. -/
def Separated : Prop := ∃ s, c.upper s ≤ c'.lower s ∨ c'.upper s ≤ c.lower s

variable {c c' c''}

theorem Separated.symm (h : c.Separated c') : c'.Separated c :=
  h.imp fun _ ↦ Or.symm

theorem not_separated_self : ¬ c.Separated c := fun ⟨s, h⟩ ↦
  absurd (c.lower_lt_upper s) (or_self_iff.1 h).not_gt

/-- Smaller cubes in separated cubes are separated. -/
theorem Separated.mono (h : c.Separated c') {b b' : LittleCube ι}
    (h1 : ∀ s, c.lower s ≤ b.lower s ∧ b.upper s ≤ c.upper s)
    (h2 : ∀ s, c'.lower s ≤ b'.lower s ∧ b'.upper s ≤ c'.upper s) : b.Separated b' :=
  h.imp fun s ↦ Or.imp (fun h ↦ (h1 s).2.trans (h.trans (h2 s).1))
    fun h ↦ (h2 s).2.trans (h.trans (h1 s).1)

theorem lower_le_comp (c c' : LittleCube ι) (s : ι) : c.lower s ≤ (c.comp c').lower s :=
  (c.coord_zero s).ge.trans ((c.strictMono_coord s).monotone (c'.lower_nonneg s))

theorem comp_upper_le (c c' : LittleCube ι) (s : ι) : (c.comp c').upper s ≤ c.upper s :=
  ((c.strictMono_coord s).monotone (c'.upper_le_one s)).trans (c.coord_one s).le

theorem Separated.comp (h : c.Separated c') (b b' : LittleCube ι) :
    (c.comp b).Separated (c'.comp b') :=
  h.mono (fun s ↦ ⟨lower_le_comp c b s, comp_upper_le c b s⟩)
    fun s ↦ ⟨lower_le_comp c' b' s, comp_upper_le c' b' s⟩

theorem Separated.comp_left (h : c.Separated c') (b : LittleCube ι) :
    (b.comp c).Separated (b.comp c') :=
  h.imp fun s ↦ Or.imp (fun h ↦ (b.strictMono_coord s).monotone h)
    fun h ↦ (b.strictMono_coord s).monotone h

variable (ι) in
/-- The open cube `(0, 1)^ι` in `I^ι`. -/
def openCube : Set (ι → I) := {x | ∀ s, 0 < (x s : ℝ) ∧ (x s : ℝ) < 1}

/-- For a finite set `ι` the open cube is the interior of `I^ι` in `ℝ^ι`. -/
theorem image_openCube [Finite ι] : (fun (x : ι → I) s ↦ (x s : ℝ)) '' openCube ι =
    interior (Set.pi Set.univ fun _ : ι ↦ I) := by
  have := Fintype.ofFinite ι
  rw [interior_pi_set Set.finite_univ]
  ext y
  simp only [Set.mem_image, Set.mem_univ_pi, interior_Icc, Set.mem_Ioo]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
    fun h ↦ ⟨fun s ↦ ⟨y s, (h s).1.le, (h s).2.le⟩, h, rfl⟩⟩

/-- **Two little cubes are separated if and only if they have disjoint interiors**, that is,
`c((0, 1)^ι) ∩ c'((0, 1)^ι) = ∅` as in Definition 7.8 of arXiv:2004.12350. -/
theorem separated_iff :
    c.Separated c' ↔ Disjoint (c.toMap '' openCube ι) (c'.toMap '' openCube ι) := by
  have mem (c : LittleCube ι) (y : ι → I) : y ∈ c.toMap '' openCube ι ↔
      ∀ s, c.lower s < y s ∧ (y s : ℝ) < c.upper s := by
    constructor
    · rintro ⟨x, hx, rfl⟩ s
      exact ⟨(c.coord_zero s).symm.trans_lt (c.strictMono_coord s (hx s).1),
        (c.strictMono_coord s (hx s).2).trans_eq (c.coord_one s)⟩
    · intro h
      have hpos (s) : 0 < c.upper s - c.lower s := sub_pos.2 (c.lower_lt_upper s)
      have h0 (s) : 0 < ((y s : ℝ) - c.lower s) / (c.upper s - c.lower s) :=
        div_pos (sub_pos.2 (h s).1) (hpos s)
      have h1 (s) : ((y s : ℝ) - c.lower s) / (c.upper s - c.lower s) < 1 :=
        (div_lt_one (hpos s)).2 (sub_lt_sub_right (h s).2 _)
      refine ⟨fun s ↦ ⟨_, (h0 s).le, (h1 s).le⟩, fun s ↦ ⟨h0 s, h1 s⟩,
        funext fun s ↦ Subtype.ext ?_⟩
      rw [coe_toMap, coord, mul_div_cancel₀ _ (hpos s).ne', add_sub_cancel]
  rw [Set.disjoint_left]
  constructor
  · rintro ⟨s, h⟩ y hy hy'
    have h1 := (mem c y).1 hy s
    have h2 := (mem c' y).1 hy' s
    rcases h with h | h <;> linarith
  · intro h
    by_contra hn
    simp only [Separated, not_exists, not_or, not_le] at hn
    have key (s : ι) : ∃ t : ℝ, max (c.lower s) (c'.lower s) < t ∧
        t < min (c.upper s) (c'.upper s) :=
      exists_between (max_lt (lt_min (c.lower_lt_upper s) (hn s).2)
        (lt_min (hn s).1 (c'.lower_lt_upper s)))
    choose y hy hy' using key
    let z (s : ι) : I := ⟨y s, (c.lower_nonneg s).trans ((le_max_left _ _).trans (hy s).le),
      (hy' s).le.trans ((min_le_left _ _).trans (c.upper_le_one s))⟩
    exact h (a := z)
      ((mem c z).2 fun s ↦ ⟨(le_max_left _ _).trans_lt (hy s), (hy' s).trans_le (min_le_left _ _)⟩)
      ((mem c' z).2 fun s ↦
        ⟨(le_max_right _ _).trans_lt (hy s), (hy' s).trans_le (min_le_right _ _)⟩)

/-! ### Topology -/

/-- The topology on the little cubes, given by the coordinates of the two vertices. -/
instance : TopologicalSpace (LittleCube ι) :=
  .induced (fun c ↦ (c.lower, c.upper)) inferInstance

theorem continuous_vertices : Continuous fun c : LittleCube ι ↦ (c.lower, c.upper) :=
  continuous_induced_dom

theorem continuous_lower (s : ι) : Continuous fun c : LittleCube ι ↦ c.lower s :=
  (continuous_apply s).comp (continuous_fst.comp continuous_vertices)

theorem continuous_upper (s : ι) : Continuous fun c : LittleCube ι ↦ c.upper s :=
  (continuous_apply s).comp (continuous_snd.comp continuous_vertices)

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → LittleCube ι} :
    Continuous f ↔ (∀ s, Continuous fun z ↦ (f z).lower s) ∧
      ∀ s, Continuous fun z ↦ (f z).upper s :=
  ⟨fun h ↦ ⟨fun s ↦ (continuous_lower s).comp h, fun s ↦ (continuous_upper s).comp h⟩,
    fun h ↦ continuous_induced_rng.2 ((continuous_pi h.1).prodMk (continuous_pi h.2))⟩

theorem _root_.Continuous.littleCube_coord {Z : Type*} [TopologicalSpace Z] {f : Z → LittleCube ι}
    (hf : Continuous f) (s : ι) {t : Z → ℝ} (ht : Continuous t) :
    Continuous fun z ↦ (f z).coord s (t z) := by
  have h1 := (continuous_lower s).comp hf
  have h2 := (continuous_upper s).comp hf
  exact h1.add ((h2.sub h1).mul ht)

theorem _root_.Continuous.littleCube_comp {Z : Type*} [TopologicalSpace Z] {f g : Z → LittleCube ι}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z ↦ (f z).comp (g z) :=
  continuous_iff.2 ⟨fun s ↦ hf.littleCube_coord s ((continuous_lower s).comp hg),
    fun s ↦ hf.littleCube_coord s ((continuous_upper s).comp hg)⟩

/-- The value `c(x)` depends continuously on `c` and `x`. -/
theorem _root_.Continuous.littleCube_toMap {Z : Type*} [TopologicalSpace Z] {f : Z → LittleCube ι}
    (hf : Continuous f) {x : Z → ι → I} (hx : Continuous x) :
    Continuous fun z ↦ (f z).toMap (x z) :=
  continuous_pi fun s ↦ (hf.littleCube_coord s
    (continuous_subtype_val.comp ((continuous_apply s).comp hx))).subtype_mk _

end LittleCube

/-! ### Configurations of little cubes -/

/-- **The space of the `n`-tuples of little cubes with pairwise disjoint interiors**: the space
`C_d(n)` in Definition 7.8 of arXiv:2004.12350, for `ι = {1, …, d}`. -/
def CubeConfiguration (ι : Type*) (n : ℕ) : Type _ :=
  {c : Fin n → LittleCube ι // Pairwise fun i j ↦ (c i).Separated (c j)}

namespace CubeConfiguration

variable {ι : Type*} {n : ℕ}

instance : TopologicalSpace (CubeConfiguration ι n) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The `i`-th cube of a configuration. -/
def cube (c : CubeConfiguration ι n) (i : Fin n) : LittleCube ι := c.1 i

theorem separated (c : CubeConfiguration ι n) {i j : Fin n} (h : i ≠ j) :
    (c.cube i).Separated (c.cube j) := c.2 h

@[ext]
theorem ext {c c' : CubeConfiguration ι n} (h : ∀ i, c.cube i = c'.cube i) : c = c' :=
  Subtype.ext (funext h)

theorem continuous_cube (i : Fin n) : Continuous fun c : CubeConfiguration ι n ↦ c.cube i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → CubeConfiguration ι n} :
    Continuous f ↔ ∀ i, Continuous fun z ↦ (f z).cube i :=
  ⟨fun h i ↦ (continuous_cube i).comp h, fun h ↦ (continuous_pi h).subtype_mk _⟩

/-- The cubes of a configuration are different. -/
theorem cube_injective (c : CubeConfiguration ι n) : Function.Injective c.cube := fun i j h ↦ by
  by_contra hn
  exact LittleCube.not_separated_self (h ▸ c.separated hn)

/-- The map `I^ι ⊔ ⋯ ⊔ I^ι → I^ι` of a configuration. -/
def toMap (c : CubeConfiguration ι n) : C(Fin n × (ι → I), ι → I) where
  toFun p := (c.cube p.1).toMap p.2
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i ↦ (c.cube i).toMap.continuous

/-- **The topology of Definition 7.8 of arXiv:2004.12350**: the space of configurations of little
cubes has the subspace topology of the space of continuous maps `I^ι ⊔ ⋯ ⊔ I^ι → I^ι`. -/
theorem isEmbedding_toMap : IsEmbedding (toMap (ι := ι) (n := n)) := by
  refine ⟨?_, fun c c' h ↦ ext fun i ↦ LittleCube.toMap_injective
    (ContinuousMap.ext fun x ↦ DFunLike.congr_fun h (i, x))⟩
  have hcont : Continuous (toMap (ι := ι) (n := n)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      have h : Continuous fun q : Fin n × CubeConfiguration ι n × (ι → I) ↦
          (q.2.1.cube q.1).toMap q.2.2 := continuous_prod_of_discrete_left.2 fun i ↦
        ((continuous_cube i).comp continuous_fst).littleCube_toMap continuous_snd
      exact h.comp (by fun_prop :
        Continuous fun p : CubeConfiguration ι n × Fin n × (ι → I) ↦ (p.2.1, p.1, p.2.2)))
  refine ⟨le_antisymm (continuous_iff_le_induced.1 hcont) ?_⟩
  rw [← continuous_id_iff_le]
  let _ : TopologicalSpace (CubeConfiguration ι n) :=
    .induced (toMap (ι := ι) (n := n)) ContinuousMap.compactOpen
  have h (x : Fin n × (ι → I)) (s : ι) :
      Continuous fun c : CubeConfiguration ι n ↦ (c.toMap x s : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply s).comp
      ((continuous_eval_const (F := C(Fin n × (ι → I), ι → I)) x).comp continuous_induced_dom))
  refine (continuous_iff (f := id)).2 fun i ↦ LittleCube.continuous_iff.2 ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · exact (h (i, fun _ ↦ 0) s).congr fun c ↦ (c.cube i).coord_zero s
  · exact (h (i, fun _ ↦ 1) s).congr fun c ↦ (c.cube i).coord_one s

end CubeConfiguration

end TopComb
