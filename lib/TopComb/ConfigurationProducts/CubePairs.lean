module

public import TopComb.ConfigurationProducts.StructureMap

/-!
# Pairs of configurations of little cubes

Let `W_n = C_d(n)/𝔖_n` be the space of the unordered configurations of `n` little cubes. For a pair
`c = (c₁, c₂) ∈ C_d(2)` the structural map of the little cubes operad gives the map
`P_c : W_a × W_b → W_{a+b}`, `({xᵢ}, {yⱼ}) ↦ {c₁ ∘ xᵢ} ∪ {c₂ ∘ yⱼ}` (`pairUnion`).

* `cubeSet`: an element of `W_n` is determined by the set of its cubes (`cubeSet_injective`);
* `pairUnion_eq_comp`: the map `P_c` is induced by the structural map of the operad;
* `joined_pair`: for `d ≥ 2` the space `C_d(2)` is path connected, so `P_c` does not depend on `c`
  up to homotopy (`homotopic_pairUnion`);
* `pairUnion_assoc`, `pairUnion_swap`: the maps `P_c` are associative for suitable pairs of cubes,
  and commutative up to the exchange of the two cubes;
* `insertCube`: the map `W_n → W_n`, `{yⱼ} ↦ {c ∘ yⱼ}`, is homotopic to the identity
  (`homotopic_insertCube`); this gives the unit.

See Sections 4.3.2 and 7.3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology

namespace TopComb.ConfigurationProducts

variable {ι : Type} {n m a b : ℕ}

/-! ### The set of the cubes -/

/-- The set of the cubes of an unordered configuration. -/
def cubeSet : UnorderedCubes ι n → Set (LittleCube ι) :=
  Quotient.lift (fun c : CubeConfiguration ι n ↦ Set.range c.cube) fun c c' h ↦ by
    obtain ⟨σ, hσ⟩ := cubesProj_eq_iff.1 (Quotient.sound h : cubesProj ι n c = cubesProj ι n c')
    rw [show c.cube = c'.cube ∘ σ from funext hσ, σ.surjective.range_comp]

@[simp] theorem cubeSet_proj (c : CubeConfiguration ι n) :
    cubeSet (cubesProj ι n c) = Set.range c.cube := rfl

theorem cubesProj_surjective : Function.Surjective (cubesProj ι n) :=
  (isOpenQuotientMap_cubesProj ι n).surjective

/-- **An unordered configuration is determined by the set of its cubes.** -/
theorem cubeSet_injective : Function.Injective (cubeSet (ι := ι) (n := n)) := by
  intro x y h
  obtain ⟨c, rfl⟩ := cubesProj_surjective x
  obtain ⟨c', rfl⟩ := cubesProj_surjective y
  rw [cubeSet_proj, cubeSet_proj] at h
  let σ : Equiv.Perm (Fin n) := (Equiv.ofInjective _ c.cube_injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective _ c'.cube_injective).symm)
  refine cubesProj_eq_iff.2 ⟨σ, fun i ↦ ?_⟩
  have h1 := congrArg Subtype.val ((Equiv.ofInjective _ c'.cube_injective).apply_symm_apply
    (Set.equivOfEq h (Equiv.ofInjective _ c.cube_injective i)))
  exact h1.symm

variable (ι) in
/-- The identification of the unordered configurations for equal numbers of cubes. -/
def castCubes (h : n = m) : C(UnorderedCubes ι n, UnorderedCubes ι m) := h ▸ .id _

@[simp] theorem cubeSet_castCubes (h : n = m) (x : UnorderedCubes ι n) :
    cubeSet (castCubes ι h x) = cubeSet x := by
  subst h
  rfl

@[simp] theorem castCubes_rfl : castCubes ι (rfl : n = n) = .id _ := rfl

/-! ### The union of two configurations in two cubes -/

/-- The cubes `c₁ ∘ xᵢ` and `c₂ ∘ yⱼ`. -/
def pairConf (c : CubeConfiguration ι 2) (x : CubeConfiguration ι a) (y : CubeConfiguration ι b) :
    CubeConfiguration ι (a + b) :=
  ⟨Fin.append (fun i ↦ (c.cube 0).comp (x.cube i)) fun j ↦ (c.cube 1).comp (y.cube j), by
    have h01 := c.separated (i := 0) (j := 1) (by decide)
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact (x.separated fun h ↦ hij (congrArg _ h)).comp_left _
      | right j =>
        rw [Fin.append_left, Fin.append_right]
        exact h01.comp _ _
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right]
        exact h01.symm.comp _ _
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        exact (y.separated fun h ↦ hij (congrArg _ h)).comp_left _⟩

theorem cube_pairConf (c : CubeConfiguration ι 2) (x : CubeConfiguration ι a)
    (y : CubeConfiguration ι b) : (pairConf c x y).cube =
      Fin.append (fun i ↦ (c.cube 0).comp (x.cube i)) fun j ↦ (c.cube 1).comp (y.cube j) := rfl

theorem range_append {α : Type*} (f : Fin a → α) (g : Fin b → α) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, (Fin.append_left f g i).symm⟩
    | right i => exact .inr ⟨i, (Fin.append_right f g i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, Fin.append_left f g i⟩
    · exact ⟨_, Fin.append_right f g i⟩

theorem range_cube_pairConf (c : CubeConfiguration ι 2) (x : CubeConfiguration ι a)
    (y : CubeConfiguration ι b) : Set.range (pairConf c x y).cube =
      (c.cube 0).comp '' Set.range x.cube ∪ (c.cube 1).comp '' Set.range y.cube := by
  rw [cube_pairConf, range_append, ← Set.range_comp, ← Set.range_comp]
  rfl

theorem continuous_pairConf : Continuous fun p : CubeConfiguration ι 2 × CubeConfiguration ι a ×
    CubeConfiguration ι b ↦ pairConf p.1 p.2.1 p.2.2 := by
  refine CubeConfiguration.continuous_iff.2 fun i ↦ ?_
  simp only [cube_pairConf]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact ((CubeConfiguration.continuous_cube 0).comp continuous_fst).littleCube_comp
      ((CubeConfiguration.continuous_cube i).comp (continuous_fst.comp continuous_snd))
  | right i =>
    simp only [Fin.append_right]
    exact ((CubeConfiguration.continuous_cube 1).comp continuous_fst).littleCube_comp
      ((CubeConfiguration.continuous_cube i).comp (continuous_snd.comp continuous_snd))

variable (ι a b) in
theorem isOpenQuotientMap_pairProj : IsOpenQuotientMap ((ContinuousMap.id (CubeConfiguration ι 2)
    ).prodMap ((cubesProj ι a).prodMap (cubesProj ι b))) :=
  IsOpenQuotientMap.id.prodMap ((isOpenQuotientMap_cubesProj ι a).prodMap
    (isOpenQuotientMap_cubesProj ι b))

variable (ι a b) in
/-- The union of two configurations in two cubes, as a map in three variables. -/
def pairUnionMap : C(CubeConfiguration ι 2 × UnorderedCubes ι a × UnorderedCubes ι b,
    UnorderedCubes ι (a + b)) :=
  (isOpenQuotientMap_pairProj ι a b).isQuotientMap.lift
    ((cubesProj ι (a + b)).comp ⟨_, continuous_pairConf⟩) fun ⟨c, x, y⟩ ⟨c', x', y'⟩ h ↦ by
      obtain ⟨rfl, h1, h2⟩ : c = c' ∧ cubesProj ι a x = cubesProj ι a x' ∧
          cubesProj ι b y = cubesProj ι b y' :=
        ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
      refine cubeSet_injective ?_
      change Set.range (pairConf c x y).cube = Set.range (pairConf c x' y').cube
      rw [range_cube_pairConf, range_cube_pairConf, ← cubeSet_proj x, h1, ← cubeSet_proj y, h2]
      rfl

variable (a b) in
/-- **The map `P_c : W_a × W_b → W_{a+b}`, `({xᵢ}, {yⱼ}) ↦ {c₁ ∘ xᵢ} ∪ {c₂ ∘ yⱼ}`** for a pair
`c = (c₁, c₂)` of little cubes with disjoint interiors. -/
def pairUnion (c : CubeConfiguration ι 2) :
    C(UnorderedCubes ι a × UnorderedCubes ι b, UnorderedCubes ι (a + b)) :=
  (pairUnionMap ι a b).comp ⟨fun z ↦ (c, z), by fun_prop⟩

theorem pairUnion_proj (c : CubeConfiguration ι 2) (x : CubeConfiguration ι a)
    (y : CubeConfiguration ι b) :
    pairUnion a b c (cubesProj ι a x, cubesProj ι b y) = cubesProj ι (a + b) (pairConf c x y) :=
  DFunLike.congr_fun ((isOpenQuotientMap_pairProj ι a b).isQuotientMap.lift_comp _ _) (c, x, y)

@[simp] theorem cubeSet_pairUnion (c : CubeConfiguration ι 2) (x : UnorderedCubes ι a)
    (y : UnorderedCubes ι b) : cubeSet (pairUnion a b c (x, y)) =
      (c.cube 0).comp '' cubeSet x ∪ (c.cube 1).comp '' cubeSet y := by
  obtain ⟨x, rfl⟩ := cubesProj_surjective x
  obtain ⟨y, rfl⟩ := cubesProj_surjective y
  rw [pairUnion_proj, cubeSet_proj, cubeSet_proj, cubeSet_proj, range_cube_pairConf]

/-- **The map `P_c` is induced by the structural map of the little cubes operad**, evaluated at the
pair `c`. -/
theorem pairUnion_eq_comp (n : Fin 2 → ℕ) (x : ∀ i, CubeConfiguration ι (n i))
    (c : CubeConfiguration ι 2) :
    pairUnion (n 0) (n 1) c (cubesProj ι _ (x 0), cubesProj ι _ (x 1)) =
      castCubes ι (Fin.sum_univ_two n) (cubesProj ι _ ((littleCubes.{0} ι).comp n x c)) := by
  refine cubeSet_injective ?_
  rw [cubeSet_castCubes, cubeSet_pairUnion]
  change (c.cube 0).comp '' Set.range (x 0).cube ∪ (c.cube 1).comp '' Set.range (x 1).cube =
    Set.range (CubeConfiguration.compose n x c).cube
  rw [← finSigmaFinEquiv.surjective.range_comp]
  have h : (CubeConfiguration.compose n x c).cube ∘ finSigmaFinEquiv =
      fun p : Σ i, Fin (n i) ↦ (c.cube p.1).comp ((x p.1).cube p.2) :=
    funext fun ⟨i, j⟩ ↦ CubeConfiguration.cube_compose n x c i j
  rw [h, Set.range_sigma_eq_iUnion_range]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, Set.mem_image, Set.mem_range,
    exists_exists_eq_and]

/-! ### Paths of little cubes -/

/-- The little cube with the vertices `(1 - t) a + t a'` and `(1 - t) b + t b'`. -/
def lineCube (t : unitInterval) (c c' : LittleCube ι) : LittleCube ι where
  lower s := (1 - (t : ℝ)) * c.lower s + t * c'.lower s
  upper s := (1 - (t : ℝ)) * c.upper s + t * c'.upper s
  lower_nonneg s := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (c.lower_nonneg s))
    (mul_nonneg t.2.1 (c'.lower_nonneg s))
  lower_lt_upper s := by
    have h1 := c.lower_lt_upper s
    have h2 := c'.lower_lt_upper s
    rcases t.2.1.eq_or_lt with h | h
    · simpa [← h] using h1
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 t.2.2))
        (mul_lt_mul_of_pos_left h2 h)
  upper_le_one s := by
    have h1 := mul_le_mul_of_nonneg_left (c.upper_le_one s) (sub_nonneg.2 t.2.2)
    have h2 := mul_le_mul_of_nonneg_left (c'.upper_le_one s) t.2.1
    linarith

theorem lineCube_zero (c c' : LittleCube ι) : lineCube 0 c c' = c := by
  ext s <;> simp [lineCube]

theorem lineCube_one (c c' : LittleCube ι) : lineCube 1 c c' = c' := by
  ext s <;> simp [lineCube]

theorem continuous_lineCube (c c' : LittleCube ι) : Continuous fun t ↦ lineCube t c c' :=
  LittleCube.continuous_iff.2 ⟨fun s ↦ by dsimp only [lineCube]; fun_prop,
    fun s ↦ by dsimp only [lineCube]; fun_prop⟩

theorem joined_cube (c c' : LittleCube ι) : Joined c c' :=
  ⟨⟨⟨_, continuous_lineCube c c'⟩, lineCube_zero c c', lineCube_one c c'⟩⟩

/-- Pairs of cubes that are separated by the same coordinate, in the same order, are joined by a
path. -/
theorem joined_pair_of_le {c c' : CubeConfiguration ι 2} (s : ι) (i j : Fin 2) (hij : i ≠ j)
    (h : (c.cube i).upper s ≤ (c.cube j).lower s)
    (h' : (c'.cube i).upper s ≤ (c'.cube j).lower s) : Joined c c' := by
  have key (t : unitInterval) : (lineCube t (c.cube i) (c'.cube i)).Separated
      (lineCube t (c.cube j) (c'.cube j)) :=
    ⟨s, .inl (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 t.2.2))
      (mul_le_mul_of_nonneg_left h' t.2.1))⟩
  refine ⟨⟨⟨fun t ↦ ⟨fun r ↦ lineCube t (c.cube r) (c'.cube r), fun r r' hr ↦ ?_⟩,
    CubeConfiguration.continuous_iff.2 fun r ↦ continuous_lineCube _ _⟩, ?_, ?_⟩⟩
  · by_cases h1 : r = i
    · obtain rfl : r' = j := by omega
      exact h1 ▸ key t
    · obtain rfl : r = j := by omega
      obtain rfl : r' = i := by omega
      exact (key t).symm
  · exact CubeConfiguration.ext fun r ↦ lineCube_zero _ _
  · exact CubeConfiguration.ext fun r ↦ lineCube_one _ _

open Classical in
/-- The cube `∏ [u_s, v_s]` with `u_s = 0`, `v_s = 1/2` for `s ∈ S` and `u_s = 1/2`, `v_s = 1` for
`s ∉ S`. -/
def halfCube (S : Set ι) : LittleCube ι where
  lower s := if s ∈ S then 0 else 1 / 2
  upper s := if s ∈ S then 1 / 2 else 1
  lower_nonneg s := by split_ifs <;> norm_num
  lower_lt_upper s := by split_ifs <;> norm_num
  upper_le_one s := by split_ifs <;> norm_num

/-- The two opposite cubes `halfCube S` and `halfCube Sᶜ`. -/
def halfPair [Nonempty ι] (S : Set ι) : CubeConfiguration ι 2 :=
  ⟨![halfCube S, halfCube Sᶜ], by
    have h : (halfCube S).Separated (halfCube Sᶜ) := by
      obtain ⟨s⟩ := ‹Nonempty ι›
      refine ⟨s, ?_⟩
      by_cases hs : s ∈ S
      · exact .inl (by simp [halfCube, hs])
      · exact .inr (by simp [halfCube, hs])
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij⟩

theorem halfPair_le [Nonempty ι] {S : Set ι} {s : ι} (hs : s ∈ S) :
    ((halfPair S).cube 0).upper s ≤ ((halfPair S).cube 1).lower s := by
  change (halfCube S).upper s ≤ (halfCube Sᶜ).lower s
  simp [halfCube, hs]

theorem halfPair_le' [Nonempty ι] {S : Set ι} {s : ι} (hs : s ∉ S) :
    ((halfPair S).cube 1).upper s ≤ ((halfPair S).cube 0).lower s := by
  change (halfCube Sᶜ).upper s ≤ (halfCube S).lower s
  simp [halfCube, hs]

/-- **The space `C_d(2)` is path connected for `d ≥ 2`.** -/
theorem joined_pair [Nontrivial ι] (c c' : CubeConfiguration ι 2) : Joined c c' := by
  obtain ⟨s, s', hs⟩ := exists_pair_ne ι
  have h1 : Joined (halfPair (Set.univ : Set ι)) (halfPair (∅ : Set ι)) :=
    (joined_pair_of_le s 0 1 (by decide) (halfPair_le (Set.mem_univ s))
      (halfPair_le (S := {s}) rfl)).trans
        (joined_pair_of_le s' 1 0 (by decide) (halfPair_le' (S := {s}) hs.symm)
          (halfPair_le' (Set.notMem_empty s')))
  have h2 (c : CubeConfiguration ι 2) : Joined c (halfPair Set.univ) := by
    obtain ⟨r, hr | hr⟩ := c.separated (i := 0) (j := 1) (by decide)
    · exact joined_pair_of_le r 0 1 (by decide) hr (halfPair_le (Set.mem_univ r))
    · exact (joined_pair_of_le r 1 0 (by decide) hr (halfPair_le' (Set.notMem_empty r))).trans
        h1.symm
  exact (h2 c).trans (h2 c').symm

/-- **The map `P_c` does not depend on the pair `c` up to homotopy**, for `d ≥ 2`. -/
theorem homotopic_pairUnion [Nontrivial ι] (c c' : CubeConfiguration ι 2) :
    (pairUnion a b c).Homotopic (pairUnion a b c') := by
  obtain ⟨γ⟩ := joined_pair c c'
  exact ⟨⟨(pairUnionMap ι a b).comp ((γ : C(unitInterval, _)).prodMap (.id _)), fun z ↦
    congrArg (fun c ↦ pairUnionMap ι a b (c, z)) γ.source, fun z ↦
      congrArg (fun c ↦ pairUnionMap ι a b (c, z)) γ.target⟩⟩

/-! ### Associativity and commutativity -/

/-- The cube `[u, v] × I^{d-1}`, where the coordinate `s` is in `[u, v]`. -/
def slabCube [DecidableEq ι] (s : ι) (u v : ℝ) (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 1) :
    LittleCube ι where
  lower := Function.update (fun _ ↦ 0) s u
  upper := Function.update (fun _ ↦ 1) s v
  lower_nonneg r := by by_cases hr : r = s <;> simp [hr, hu]
  lower_lt_upper r := by by_cases hr : r = s <;> simp [hr, h]
  upper_le_one r := by by_cases hr : r = s <;> simp [hr, hv]

/-- The cubes `[0, t] × I^{d-1}` and `[t, 1] × I^{d-1}`. -/
def slabPair [DecidableEq ι] (s : ι) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : CubeConfiguration ι 2 :=
  ⟨![slabCube s 0 t le_rfl h0 h1.le, slabCube s t 1 h0.le h1 le_rfl], by
    have h : (slabCube s 0 t le_rfl h0 h1.le).Separated (slabCube s t 1 h0.le h1 le_rfl) :=
      ⟨s, .inl (by simp [slabCube])⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij⟩

theorem slabPair_zero [DecidableEq ι] (s : ι) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (slabPair s t h0 h1).cube 0 = slabCube s 0 t le_rfl h0 h1.le := rfl

theorem slabPair_one [DecidableEq ι] (s : ι) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (slabPair s t h0 h1).cube 1 = slabCube s t 1 h0.le h1 le_rfl := rfl

/-- **Associativity**: there are pairs of cubes such that
`P_c (P_{c'} (x, y), z) = P_e (x, P_{e'} (y, z))`. -/
theorem pairUnion_assoc [Nonempty ι] (p : ℕ) : ∃ c c' e e' : CubeConfiguration ι 2,
    ∀ (x : UnorderedCubes ι a) (y : UnorderedCubes ι b) (z : UnorderedCubes ι p),
      castCubes ι (add_assoc a b p) (pairUnion _ _ c (pairUnion _ _ c' (x, y), z)) =
        pairUnion _ _ e (x, pairUnion _ _ e' (y, z)) := by
  classical
  obtain ⟨s⟩ := ‹Nonempty ι›
  let c := slabPair s (1 / 2) (by norm_num) (by norm_num)
  let e := slabPair s (1 / 4) (by norm_num) (by norm_num)
  let e' := slabPair s (1 / 3) (by norm_num) (by norm_num)
  have h1 : (c.cube 0).comp (c.cube 0) = e.cube 0 := by
    simp only [c, e, slabPair_zero]
    ext r <;> by_cases hr : r = s <;>
      simp [LittleCube.comp, LittleCube.coord, slabCube, hr]; norm_num
  have h2 : (c.cube 0).comp (c.cube 1) = (e.cube 1).comp (e'.cube 0) := by
    simp only [c, e, e', slabPair_zero, slabPair_one]
    ext r <;> by_cases hr : r = s <;>
      simp [LittleCube.comp, LittleCube.coord, slabCube, hr] <;> norm_num
  have h3 : c.cube 1 = (e.cube 1).comp (e'.cube 1) := by
    simp only [c, e, e', slabPair_one]
    ext r <;> by_cases hr : r = s <;>
      simp [LittleCube.comp, LittleCube.coord, slabCube, hr]; norm_num
  refine ⟨c, c, e, e', fun x y z ↦ cubeSet_injective ?_⟩
  simp only [cubeSet_castCubes, cubeSet_pairUnion, Set.image_union, Set.image_image,
    ← LittleCube.comp_assoc, h1, h2, Set.union_assoc]
  rw [h3]

/-- **Commutativity**: `P_c (y, x) = P_{(c₂, c₁)} (x, y)`. -/
theorem pairUnion_swap (c : CubeConfiguration ι 2) (x : UnorderedCubes ι a)
    (y : UnorderedCubes ι b) : castCubes ι (add_comm b a) (pairUnion b a c (y, x)) =
      pairUnion a b ((-1 : ℤˣ) • c) (x, y) := by
  refine cubeSet_injective ?_
  rw [cubeSet_castCubes, cubeSet_pairUnion, cubeSet_pairUnion, Set.union_comm]
  rfl

/-! ### One cube -/

variable (ι n) in
/-- The map `(c, {yⱼ}) ↦ {c ∘ yⱼ}`, as a map in two variables. -/
def insertCubeMap : C(LittleCube ι × UnorderedCubes ι n, UnorderedCubes ι n) :=
  (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_cubesProj ι n)).isQuotientMap.lift
    (f := (ContinuousMap.id (LittleCube ι)).prodMap (cubesProj ι n))
    ((cubesProj ι n).comp ⟨fun p ↦ ⟨fun i ↦ p.1.comp (p.2.cube i), fun _ _ hij ↦
      (p.2.separated hij).comp_left _⟩, CubeConfiguration.continuous_iff.2 fun i ↦
        continuous_fst.littleCube_comp
          ((CubeConfiguration.continuous_cube i).comp continuous_snd)⟩)
    fun ⟨c, x⟩ ⟨c', x'⟩ h ↦ by
      obtain ⟨rfl, h1⟩ : c = c' ∧ cubesProj ι n x = cubesProj ι n x' :=
        ⟨congrArg (·.1) h, congrArg (·.2) h⟩
      obtain ⟨σ, hσ⟩ := cubesProj_eq_iff.1 h1
      exact cubesProj_eq_iff.2 ⟨σ, fun i ↦ congrArg c.comp (hσ i)⟩

variable (n) in
/-- The map `W_n → W_n`, `{yⱼ} ↦ {c ∘ yⱼ}`, for a little cube `c`. -/
def insertCube (c : LittleCube ι) : C(UnorderedCubes ι n, UnorderedCubes ι n) :=
  (insertCubeMap ι n).comp ⟨fun z ↦ (c, z), by fun_prop⟩

@[simp] theorem cubeSet_insertCube (c : LittleCube ι) (x : UnorderedCubes ι n) :
    cubeSet (insertCube n c x) = c.comp '' cubeSet x := by
  obtain ⟨x, rfl⟩ := cubesProj_surjective x
  refine (congrArg cubeSet (DFunLike.congr_fun ((IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_cubesProj ι n)).isQuotientMap.lift_comp _ _) (c, x))).trans ?_
  rw [cubeSet_proj, ← Set.range_comp]
  rfl

/-- The map `{yⱼ} ↦ {c ∘ yⱼ}` is homotopic to the identity. -/
theorem homotopic_insertCube (c : LittleCube ι) : (insertCube n c).Homotopic (.id _) := by
  obtain ⟨γ⟩ := joined_cube c 1
  refine ⟨⟨(insertCubeMap ι n).comp ((γ : C(unitInterval, _)).prodMap (.id _)), fun z ↦
    congrArg (fun c ↦ insertCubeMap ι n (c, z)) γ.source, fun z ↦ ?_⟩⟩
  refine (congrArg (fun c ↦ insertCubeMap ι n (c, z)) γ.target).trans (cubeSet_injective ?_)
  refine (cubeSet_insertCube 1 z).trans ?_
  rw [show (1 : LittleCube ι).comp = id from funext LittleCube.one_comp, Set.image_id]
  rfl

/-- The configuration without cubes. -/
instance : Unique (UnorderedCubes ι 0) where
  default := cubesProj ι 0 default
  uniq x := by
    obtain ⟨c, rfl⟩ := cubesProj_surjective x
    exact congrArg _ (Subsingleton.elim _ _)

theorem cubeSet_zero (x : UnorderedCubes ι 0) : cubeSet x = ∅ := by
  obtain ⟨c, rfl⟩ := cubesProj_surjective x
  exact Set.range_eq_empty _

/-- **The unit**: `P_c (∅, y)` consists of the cubes `c₂ ∘ yⱼ`. -/
theorem pairUnion_zero (c : CubeConfiguration ι 2) (x : UnorderedCubes ι 0)
    (y : UnorderedCubes ι n) :
    castCubes ι (zero_add n) (pairUnion 0 n c (x, y)) = insertCube n (c.cube 1) y := by
  refine cubeSet_injective ?_
  rw [cubeSet_castCubes, cubeSet_pairUnion, cubeSet_insertCube, cubeSet_zero, Set.image_empty,
    Set.empty_union]

end TopComb.ConfigurationProducts
