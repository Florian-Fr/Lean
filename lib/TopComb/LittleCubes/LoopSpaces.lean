module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TopComb.LittleCubes.CubesOperad
public import TopComb.LittleCubes.EndomorphismOperad

/-!
# The action of the little cubes operad on iterated loop spaces

Let `X` be a space with a base point `x₀`. The `d`-fold loop space `Ω^d X` consists of the maps
`ω : I^d → X` that map the boundary of the cube to `x₀`; it is the space `GenLoop` of Mathlib. For
loops `ω₁, …, ω_n` and little cubes `(c₁, …, c_n) ∈ C_d(n)` with disjoint interiors, the loop
`Θ_n(ω₁, …, ω_n; c₁, …, c_n)` is `ωᵢ ∘ cᵢ⁻¹` on the image of `cᵢ`, and it is constant with value
`x₀` outside these images.

* `cubesLoop`: this loop, with `cubesLoop_toMap` and `cubesLoop_of_notMem` for its values;
* `continuous_cubesLoop`: it depends continuously on the loops and the cubes;
* **`loopSpaceAction`: the action of the little cubes operad on `Ω^d X`**, as a family of maps with
  the properties of Lemma 7.6, and `loopSpaceOperadAction`, the corresponding morphism of operads to
  the endomorphism operad.

This is Section 7.1.4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350; it goes back to
Theorem 5.1 of J. P. May, *The geometry of iterated loop spaces* (1972).
-/

@[expose] public section

open Topology unitInterval

universe w v u

namespace TopComb

namespace LittleCube

variable {ι : Type*} (c c' : LittleCube ι)

/-- The inverse of the map `I^ι → I^ι` of a little cube, extended to `I^ι` by the projection of `ℝ`
to `I` in every coordinate. -/
noncomputable def invMap (z : ι → I) (s : ι) : I :=
  Set.projIcc 0 1 zero_le_one ((z s - c.lower s) / (c.upper s - c.lower s))

theorem invMap_toMap (u : ι → I) : c.invMap (c.toMap u) = u := funext fun s ↦ by
  have h : c.upper s - c.lower s ≠ 0 := (sub_pos.2 (c.lower_lt_upper s)).ne'
  rw [invMap, coe_toMap, coord, add_sub_cancel_left, mul_div_cancel_left₀ _ h]
  exact Set.projIcc_val zero_le_one (u s)

/-- The image of a little cube consists of the points `z` with `a ≤ z ≤ b` for the vertices `a` and
`b`. -/
theorem mem_range_toMap {z : ι → I} :
    z ∈ Set.range c.toMap ↔ ∀ s, c.lower s ≤ z s ∧ (z s : ℝ) ≤ c.upper s := by
  constructor
  · rintro ⟨u, rfl⟩ s
    exact ⟨(c.coord_zero s).ge.trans ((c.strictMono_coord s).monotone (u s).2.1),
      ((c.strictMono_coord s).monotone (u s).2.2).trans (c.coord_one s).le⟩
  · intro h
    refine ⟨c.invMap z, funext fun s ↦ Subtype.ext ?_⟩
    have h1 := sub_pos.2 (c.lower_lt_upper s)
    rw [coe_toMap, invMap, Set.projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_nonneg.2 (h s).1) h1.le,
        (div_le_one h1).2 (sub_le_sub_right (h s).2 _)⟩, coord, mul_div_cancel₀ _ h1.ne',
      add_sub_cancel]

theorem toMap_invMap {z : ι → I} (h : z ∈ Set.range c.toMap) : c.toMap (c.invMap z) = z := by
  obtain ⟨u, rfl⟩ := h
  rw [invMap_toMap]

theorem _root_.Continuous.littleCube_invMap {Z : Type*} [TopologicalSpace Z] {f : Z → LittleCube ι}
    (hf : Continuous f) {z : Z → ι → I} (hz : Continuous z) :
    Continuous fun y ↦ (f y).invMap (z y) := by
  refine continuous_pi fun s ↦ continuous_projIcc.comp ?_
  have h1 := (continuous_lower s).comp hf
  have h2 := (continuous_upper s).comp hf
  exact ((continuous_subtype_val.comp ((continuous_apply s).comp hz)).sub h1).div (h2.sub h1)
    fun y ↦ (sub_pos.2 ((f y).lower_lt_upper s)).ne'

variable {c c'}

/-- A common point of two separated cubes lies on the boundary of both cubes. -/
theorem Separated.mem_boundary (h : c.Separated c') {u u' : ι → I} (hu : c.toMap u = c'.toMap u') :
    u ∈ Cube.boundary ι := by
  obtain ⟨s, h⟩ := h
  have h1 := (c.mem_range_toMap.1 ⟨u, rfl⟩ s)
  have h2 := (c'.mem_range_toMap.1 ⟨u', rfl⟩ s)
  rw [← hu] at h2
  rcases h with h | h
  · refine ⟨s, .inr (Subtype.ext ((c.strictMono_coord s).injective ?_))⟩
    exact (h1.2.antisymm (h.trans h2.1)).trans (c.coord_one s).symm
  · refine ⟨s, .inl (Subtype.ext ((c.strictMono_coord s).injective ?_))⟩
    exact ((h2.2.trans h).antisymm h1.1).trans (c.coord_zero s).symm

/-- If `c(u)` lies on the boundary of `I^ι`, then `u` lies on the boundary. -/
theorem mem_boundary_of_toMap {u : ι → I} (h : c.toMap u ∈ Cube.boundary ι) :
    u ∈ Cube.boundary ι := by
  obtain ⟨s, h⟩ := h
  have h1 := (c.mem_range_toMap.1 ⟨u, rfl⟩ s)
  rcases h with h | h
  · refine ⟨s, .inl (Subtype.ext ((c.strictMono_coord s).injective ?_))⟩
    have h2 : (c.toMap u s : ℝ) = 0 := congrArg Subtype.val h
    exact (h2.trans_le (c.lower_nonneg s)).antisymm h1.1 |>.trans (c.coord_zero s).symm
  · refine ⟨s, .inr (Subtype.ext ((c.strictMono_coord s).injective ?_))⟩
    have h2 : (c.toMap u s : ℝ) = 1 := congrArg Subtype.val h
    exact (h1.2.antisymm ((c.upper_le_one s).trans h2.ge)).trans (c.coord_one s).symm

end LittleCube

section Loops

variable {ι : Type v} {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-! ### The values -/

open Classical in
/-- The value of `Θ_n(ω₁, …, ω_n; c₁, …, c_n)` at a point `z` of the cube `I^d`: it is `ωᵢ(cᵢ⁻¹(z))`
if `z` lies in the image of `cᵢ`, and `x₀` if there is no such `i`. -/
noncomputable def cubesLoopValue (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n)
    (z : ι → I) : X :=
  if h : ∃ i, z ∈ Set.range (c.cube i).toMap then ω h.choose ((c.cube h.choose).invMap z) else x₀

theorem cubesLoopValue_toMap (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n) (i : Fin n)
    (u : ι → I) : cubesLoopValue ω c ((c.cube i).toMap u) = ω i u := by
  have h : ∃ j, (c.cube i).toMap u ∈ Set.range (c.cube j).toMap := ⟨i, u, rfl⟩
  have key (j : Fin n) (hj : (c.cube i).toMap u ∈ Set.range (c.cube j).toMap) :
      ω j ((c.cube j).invMap ((c.cube i).toMap u)) = ω i u := by
    obtain ⟨u', hu'⟩ := hj
    rw [← hu', LittleCube.invMap_toMap]
    by_cases hij : j = i
    · subst hij
      rw [(c.cube j).injective_toMap hu']
    · rw [GenLoop.boundary (ω j) _ ((c.separated hij).mem_boundary hu'),
        GenLoop.boundary (ω i) _ ((c.separated hij).symm.mem_boundary hu'.symm)]
  exact (dite_eq_left h).trans (key _ h.choose_spec)

theorem cubesLoopValue_of_notMem (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n)
    {z : ι → I} (h : ∀ i, z ∉ Set.range (c.cube i).toMap) : cubesLoopValue ω c z = x₀ :=
  dite_eq_right (not_exists.2 h)

/-- The value `Θ_n(ω; c)(z)` is continuous in `ω`, `c` and `z`. The space is covered by the closed
sets where `z` lies in the image of `cᵢ`, and by the closed set where `z` does not lie in the
interior of any of the cubes. -/
theorem continuous_cubesLoopValue [Finite ι] : Continuous
    fun p : ((Fin n → GenLoop ι X x₀) × CubeConfiguration ι n) × (ι → I) ↦
      cubesLoopValue p.1.1 p.1.2 p.2 := by
  have hc (i : Fin n) : Continuous
      fun p : ((Fin n → GenLoop ι X x₀) × CubeConfiguration ι n) × (ι → I) ↦ p.1.2.cube i :=
    (CubeConfiguration.continuous_cube i).comp (continuous_snd.comp continuous_fst)
  have hl (i s) := (LittleCube.continuous_lower s).comp (hc i)
  have hu (i s) := (LittleCube.continuous_upper s).comp (hc i)
  have hz (s : ι) : Continuous
      fun p : ((Fin n → GenLoop ι X x₀) × CubeConfiguration ι n) × (ι → I) ↦ (p.2 s : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd)
  let A : Option (Fin n) → Set (((Fin n → GenLoop ι X x₀) × CubeConfiguration ι n) × (ι → I))
    | none => {p | ∀ i, ∃ s, (p.2 s : ℝ) ≤ (p.1.2.cube i).lower s ∨
        (p.1.2.cube i).upper s ≤ p.2 s}
    | some i => {p | ∀ s, (p.1.2.cube i).lower s ≤ p.2 s ∧ (p.2 s : ℝ) ≤ (p.1.2.cube i).upper s}
  refine (locallyFinite_of_finite A).continuous (Set.eq_univ_of_forall fun p ↦ ?_) ?_ ?_
  · by_cases h : p ∈ A none
    · exact Set.mem_iUnion.2 ⟨none, h⟩
    · simp only [A, Set.mem_ofPred_eq, not_forall, not_exists, not_or, not_le] at h
      obtain ⟨i, hi⟩ := h
      exact Set.mem_iUnion.2 ⟨some i, fun s ↦ ⟨(hi s).1.le, (hi s).2.le⟩⟩
  · rintro (_ | i)
    · simp only [A, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_or]
      exact isClosed_iInter fun i ↦ isClosed_iUnion_of_finite fun s ↦
        (isClosed_le (hz s) (hl i s)).union (isClosed_le (hu i s) (hz s))
    · simp only [A, Set.ofPred_forall, Set.ofPred_and]
      exact isClosed_iInter fun s ↦
        (isClosed_le (hl i s) (hz s)).inter (isClosed_le (hz s) (hu i s))
  · rintro (_ | i)
    · refine (continuousOn_const (c := x₀)).congr fun p hp ↦ ?_
      by_cases h : ∃ i, p.2 ∈ Set.range (p.1.2.cube i).toMap
      · obtain ⟨i, u, hi⟩ := h
        beta_reduce
        rw [← hi, cubesLoopValue_toMap]
        obtain ⟨s, hs⟩ := hp i
        rw [← hi, LittleCube.coe_toMap] at hs
        refine GenLoop.boundary (p.1.1 i) u ⟨s, ?_⟩
        refine hs.imp (fun hs ↦ ?_) fun hs ↦ ?_
        · rw [← LittleCube.coord_zero, ((p.1.2.cube i).strictMono_coord s).le_iff_le] at hs
          exact Subtype.ext (hs.antisymm (u s).2.1)
        · rw [← LittleCube.coord_one, ((p.1.2.cube i).strictMono_coord s).le_iff_le] at hs
          exact Subtype.ext ((u s).2.2.antisymm hs)
      · exact cubesLoopValue_of_notMem _ _ (not_exists.1 h)
    · have h : Continuous
          fun p : ((Fin n → GenLoop ι X x₀) × CubeConfiguration ι n) × (ι → I) ↦
            p.1.1 i ((p.1.2.cube i).invMap p.2) :=
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).eval
          ((hc i).littleCube_invMap continuous_snd)
      refine h.continuousOn.congr fun p hp ↦ ?_
      obtain ⟨u, hu⟩ := (LittleCube.mem_range_toMap _).2 hp
      beta_reduce
      rw [← hu, cubesLoopValue_toMap, LittleCube.invMap_toMap]

/-! ### The action -/

variable [Finite ι]

/-- **The loop `Θ_n(ω₁, …, ω_n; c₁, …, c_n)`** of Section 7.1.4 of arXiv:2004.12350. -/
noncomputable def cubesLoop (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n) :
    GenLoop ι X x₀ :=
  ⟨⟨cubesLoopValue ω c, continuous_cubesLoopValue.comp (Continuous.prodMk_right (ω, c))⟩,
    fun z hz ↦ by
      change cubesLoopValue ω c z = x₀
      by_cases h : ∃ i, z ∈ Set.range (c.cube i).toMap
      · obtain ⟨i, u, rfl⟩ := h
        rw [cubesLoopValue_toMap]
        exact GenLoop.boundary (ω i) u (LittleCube.mem_boundary_of_toMap hz)
      · exact cubesLoopValue_of_notMem _ _ (not_exists.1 h)⟩

/-- The loop `Θ_n(ω; c)` maps the point `cᵢ(u)` to `ωᵢ(u)`. -/
theorem cubesLoop_toMap (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n) (i : Fin n)
    (u : ι → I) : cubesLoop ω c ((c.cube i).toMap u) = ω i u := cubesLoopValue_toMap ω c i u

/-- The loop `Θ_n(ω; c)` maps the points outside the images of the cubes to the base point. -/
theorem cubesLoop_of_notMem (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n)
    {z : ι → I} (h : ∀ i, z ∉ Set.range (c.cube i).toMap) : cubesLoop ω c z = x₀ :=
  cubesLoopValue_of_notMem ω c h

/-- The loop `Θ_n(ω; c)` depends continuously on the loops `ω` and the cubes `c`. -/
theorem continuous_cubesLoop : Continuous
    fun p : (Fin n → GenLoop ι X x₀) × CubeConfiguration ι n ↦ cubesLoop p.1 p.2 :=
  (ContinuousMap.continuous_of_continuous_uncurry
    (fun p : (Fin n → GenLoop ι X x₀) × CubeConfiguration ι n ↦ (cubesLoop p.1 p.2).1)
    continuous_cubesLoopValue).subtype_mk _

/-- A loop is `Θ_n(ω; c)` if it has the right values on the images of the cubes and outside. -/
theorem eq_cubesLoop {ω : Fin n → GenLoop ι X x₀} {c : CubeConfiguration ι n} {η : GenLoop ι X x₀}
    (h : ∀ i u, η ((c.cube i).toMap u) = ω i u)
    (h' : ∀ z, (∀ i, z ∉ Set.range (c.cube i).toMap) → η z = x₀) : η = cubesLoop ω c :=
  GenLoop.ext _ _ fun z ↦ by
    by_cases hz : ∃ i, z ∈ Set.range (c.cube i).toMap
    · obtain ⟨i, u, rfl⟩ := hz
      rw [h, cubesLoop_toMap]
    · rw [h' z (not_exists.1 hz), cubesLoop_of_notMem ω c (not_exists.1 hz)]

/-- The compatibility of the loops `Θ_n(ω; c)` with the structural map of the little cubes
operad. -/
theorem cubesLoop_compose {k : ℕ} (n : Fin k → ℕ) (ω : Fin (∑ i, n i) → GenLoop ι X x₀)
    (b : ∀ i, CubeConfiguration ι (n i)) (a : CubeConfiguration ι k) :
    cubesLoop ω (CubeConfiguration.compose n b a) =
      cubesLoop (fun i ↦ cubesLoop (fun j ↦ ω (finSigmaFinEquiv ⟨i, j⟩)) (b i)) a := by
  refine (eq_cubesLoop (fun p u ↦ ?_) fun z hz ↦ ?_).symm
  · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    rw [CubeConfiguration.cube_compose, LittleCube.toMap_comp, ContinuousMap.comp_apply,
      cubesLoop_toMap, cubesLoop_toMap]
  · by_cases h : ∃ i, z ∈ Set.range (a.cube i).toMap
    · obtain ⟨i, u, rfl⟩ := h
      rw [cubesLoop_toMap]
      refine cubesLoop_of_notMem _ _ fun j ⟨u', hu'⟩ ↦ hz (finSigmaFinEquiv ⟨i, j⟩) ⟨u', ?_⟩
      rw [CubeConfiguration.cube_compose, LittleCube.toMap_comp, ContinuousMap.comp_apply, hu']
    · exact cubesLoop_of_notMem _ _ (not_exists.1 h)

theorem cubesLoop_one (ω : Fin 1 → GenLoop ι X x₀) : cubesLoop ω 1 = ω 0 := by
  have h (i : Fin 1) (u : ι → I) : ((1 : CubeConfiguration ι 1).cube i).toMap u = u := by
    rw [CubeConfiguration.cube_one, LittleCube.toMap_one]
    rfl
  refine (eq_cubesLoop (fun i u ↦ ?_) fun z hz ↦ (hz 0 ⟨z, h 0 z⟩).elim).symm
  rw [h, Subsingleton.elim i 0]

theorem cubesLoop_op_smul (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n)
    (π : Equiv.Perm (Fin n)) :
    cubesLoop ω (MulOpposite.op π • c) = cubesLoop (fun i ↦ ω (π.symm i)) c := by
  refine (eq_cubesLoop (fun i u ↦ ?_) fun z hz ↦ ?_).symm
  · rw [CubeConfiguration.cube_op_smul, cubesLoop_toMap, Equiv.symm_apply_apply]
  · refine cubesLoop_of_notMem _ _ fun i hi ↦ hz (π.symm i) ?_
    rwa [CubeConfiguration.cube_op_smul, Equiv.apply_symm_apply]

/-- **The action of the little cubes operad on the `d`-fold loop space `Ω^d X`**, given by the maps
`Θ_n` with the properties of Lemma 7.6: Section 7.1.4 of arXiv:2004.12350. The base point of `Ω^d X`
is the constant loop. -/
noncomputable def loopSpaceAction (ι : Type v) [Finite ι] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : ActionMaps (littleCubes.{w} ι) (GenLoop ι X x₀) GenLoop.const where
  act _ ω c := cubesLoop ω c
  kContinuous_act _ := continuous_cubesLoop.continuousGeneratedBy
  act_zero _ _ := (eq_cubesLoop (fun i ↦ i.elim0) fun _ _ ↦ rfl).symm
  act_comp n ω b a := cubesLoop_compose n ω b a
  act_one ω := cubesLoop_one fun _ ↦ ω
  act_smul ω c π := cubesLoop_op_smul ω c π

theorem loopSpaceAction_act (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n) :
    (loopSpaceAction.{w} ι X x₀).act n ω c = cubesLoop ω c := rfl

/-- **The `d`-fold loop space `Ω^d X` is a `C_d`-space**: the morphism of operads from the little
cubes operad to the endomorphism operad of `Ω^d X`. Section 7.1.4 of arXiv:2004.12350. -/
noncomputable def loopSpaceOperadAction (ι : Type v) [Finite ι] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : OperadAction (littleCubes.{w} ι) (GenLoop ι X x₀) GenLoop.const :=
  operadActionEquiv.symm (loopSpaceAction ι X x₀)

theorem loopSpaceOperadAction_map (ω : Fin n → GenLoop ι X x₀) (c : CubeConfiguration ι n) :
    (loopSpaceOperadAction.{w} ι X x₀).map c ω = cubesLoop ω c := rfl

end Loops

end TopComb
