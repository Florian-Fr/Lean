module

public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The spheres of the representations `ℝⁿ ⊕ V` as quotients of cubes

For a locally compact Hausdorff space `V` with an action of a group `G` let `S^{n+V}` denote the
one-point compactification of `ℝⁿ × V`, where `G` acts trivially on `ℝⁿ`. This module describes
`S^{n+V}` as the quotient of `Iⁿ × S^V` in which `∂Iⁿ × S^V ∪ Iⁿ × ∞` is collapsed to a point
(`TopComb.cubeSphere`, `TopComb.isCollapse_cubeSphere`), and `S^{(n+1)+V}` as the quotient of
`I × S^{n+V}` in which `∂I × S^{n+V} ∪ I × ∞` is collapsed (`TopComb.coneSphere`,
`TopComb.isCollapse_coneSphere`). The two descriptions are compatible
(`TopComb.coneSphere_cubeSphere`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

/-! ### The collapse defined by an open embedding -/

section Collapse

variable {W K : Type*}

theorem onePoint_eq_of_forall_coe {a b : OnePoint W} (h : ∀ w : W, a = w ↔ b = w) : a = b := by
  cases a with
  | infty =>
    cases b with
    | infty => rfl
    | coe w => exact (h w).2 rfl
  | coe w => exact ((h w).1 rfl).symm

open scoped Classical in
/-- For an injective map `j : W → K`, the map `K → W ∪ {∞}` which is the inverse of `j` on the
image of `j` and sends all other points to `∞`. -/
def onePointCollapse (j : W → K) (p : K) : OnePoint W :=
  if h : ∃ w, j w = p then (h.choose : OnePoint W) else ∞

theorem onePointCollapse_eq_coe_iff {j : W → K} (hj : Function.Injective j) {p : K} {w : W} :
    onePointCollapse j p = w ↔ j w = p := by
  unfold onePointCollapse
  split_ifs with h
  · rw [OnePoint.coe_eq_coe]
    exact ⟨fun h' ↦ h' ▸ h.choose_spec, fun h' ↦ hj (h.choose_spec.trans h'.symm)⟩
  · exact ⟨fun h' ↦ absurd h' (OnePoint.infty_ne_coe _), fun h' ↦ (h ⟨w, h'⟩).elim⟩

theorem onePointCollapse_apply {j : W → K} (hj : Function.Injective j) (w : W) :
    onePointCollapse j (j w) = w := (onePointCollapse_eq_coe_iff hj).2 rfl

theorem onePointCollapse_of_notMem {j : W → K} {p : K} (h : p ∉ range j) :
    onePointCollapse j p = ∞ := dite_eq_right h

/-- The collapse defined by an open embedding `W → K` into a compact Hausdorff space collapses the
complement of the image of `W`. -/
theorem isCollapse_onePointCollapse [TopologicalSpace W] [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [T2Space W] [LocallyCompactSpace W] {j : W → K} (hj : IsOpenEmbedding j)
    (hc : (range j)ᶜ.Nonempty) : IsCollapse (onePointCollapse j) (range j)ᶜ ∞ :=
  isCollapse_onePoint hj.isOpen_range hc hj.toIsEmbedding.toHomeomorph.symm (fun x ↦ by
      rw [onePointCollapse_eq_coe_iff hj.injective]
      exact congrArg Subtype.val (hj.toIsEmbedding.toHomeomorph.apply_symm_apply x))
    fun _ hx ↦ onePointCollapse_of_notMem hx

/-- The collapse defined by an equivariant map is equivariant. -/
theorem onePointCollapse_smul {G : Type*} [Group G] [MulAction G W] [MulAction G K] {j : W → K}
    (hj : Function.Injective j) (h : ∀ (g : G) w, j (g • w) = g • j w) (g : G) (p : K) :
    onePointCollapse j (g • p) = g • onePointCollapse j p := by
  refine onePoint_eq_of_forall_coe fun w ↦ ?_
  rw [onePointCollapse_eq_coe_iff hj, ← inv_smul_eq_iff, ← h, ← onePointCollapse_eq_coe_iff hj,
    ← onePoint_smul_coe, eq_inv_smul_iff]

end Collapse

/-! ### The line as the open interval -/

/-- The open embedding `ℝ → [0, 1]` with image the open interval. -/
def lineEmbedding (x : ℝ) : I := (openIntervalHomeomorph Unit).symm fun _ ↦ x

theorem isOpenEmbedding_lineEmbedding : IsOpenEmbedding lineEmbedding :=
  isOpen_openInterval.isOpenEmbedding_subtypeVal.comp
    ((openIntervalHomeomorph Unit).symm.isOpenEmbedding.comp
      (Homeomorph.funUnique (Fin 1) ℝ).symm.isOpenEmbedding)

theorem range_lineEmbedding : range lineEmbedding = openInterval := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact Subtype.coe_prop _
  · intro ht
    refine ⟨openIntervalHomeomorph Unit ⟨t, ht⟩ 0, ?_⟩
    have h : (fun _ ↦ openIntervalHomeomorph Unit ⟨t, ht⟩ 0 : TrivialRep Unit 1) =
        openIntervalHomeomorph Unit ⟨t, ht⟩ := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [lineEmbedding, h, Homeomorph.symm_apply_apply]

theorem mem_range_lineEmbedding {t : I} : t ∈ range lineEmbedding ↔ t ≠ 0 ∧ t ≠ 1 := by
  rw [range_lineEmbedding]
  rfl

/-! ### The sphere of `ℝⁿ ⊕ V` -/

section Sphere

variable (G : Type*) (V : Type*) (n : ℕ)

/-- The sphere `S^{n+V}`: the one-point compactification of `ℝⁿ × V`, where `G` acts trivially on
`ℝⁿ`. -/
abbrev AddSphere : Type _ := OnePoint (TrivialRep G n × V)

variable {V n}

/-- The embedding of `ℝⁿ × V` as the interior of `Iⁿ × S^V`. -/
def cubeEmbedding (p : TrivialRep G n × V) : (Fin n → I) × OnePoint V :=
  (fun i ↦ lineEmbedding (p.1 i), (p.2 : OnePoint V))

variable {G} in
/-- The projection `ℝⁿ⁺¹ × V → ℝⁿ × V` which omits the first coordinate. -/
def tailCoord (p : TrivialRep G (n + 1) × V) : TrivialRep G n × V := (fun i ↦ p.1 (Fin.succ i), p.2)

/-- The embedding of `ℝⁿ⁺¹ × V` as the interior of `I × S^{n+V}`. -/
def coneEmbedding (p : TrivialRep G (n + 1) × V) : I × AddSphere G V n :=
  (lineEmbedding (p.1 0), (tailCoord p : AddSphere G V n))

/-- The collapse `Iⁿ × S^V → S^{n+V}`. -/
def cubeSphere (x : Fin n → I) (s : OnePoint V) : AddSphere G V n :=
  onePointCollapse (cubeEmbedding G) (x, s)

/-- The collapse `I × S^{n+V} → S^{(n+1)+V}`. -/
def coneSphere (t : I) (z : AddSphere G V n) : AddSphere G V (n + 1) :=
  onePointCollapse (coneEmbedding G) (t, z)

variable {G}

theorem cubeEmbedding_injective : Function.Injective (cubeEmbedding G (V := V) (n := n)) :=
  fun _ _ h ↦ Prod.ext (funext fun i ↦ isOpenEmbedding_lineEmbedding.injective
    (congrFun (congrArg Prod.fst h) i)) (OnePoint.coe_injective (congrArg Prod.snd h))

theorem coneEmbedding_injective : Function.Injective (coneEmbedding G (V := V) (n := n)) :=
  fun p q h ↦ by
    have h2 : tailCoord p = tailCoord q := OnePoint.coe_injective (congrArg Prod.snd h)
    refine Prod.ext (funext fun i ↦ ?_) (congrArg (fun r : TrivialRep G n × V ↦ r.2) h2)
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact isOpenEmbedding_lineEmbedding.injective (congrArg Prod.fst h)
    · exact congrFun (congrArg (fun r : TrivialRep G n × V ↦ r.1) h2) i

theorem cubeSphere_eq_coe_iff {x : Fin n → I} {s : OnePoint V} {p : TrivialRep G n × V} :
    cubeSphere G x s = p ↔ (∀ i, lineEmbedding (p.1 i) = x i) ∧ (p.2 : OnePoint V) = s :=
  (onePointCollapse_eq_coe_iff cubeEmbedding_injective).trans
    (Prod.ext_iff.trans (and_congr_left fun _ ↦ funext_iff))

theorem coneSphere_eq_coe_iff {t : I} {z : AddSphere G V n} {p : TrivialRep G (n + 1) × V} :
    coneSphere G t z = p ↔ lineEmbedding (p.1 0) = t ∧ (tailCoord p : AddSphere G V n) = z :=
  (onePointCollapse_eq_coe_iff coneEmbedding_injective).trans Prod.ext_iff

/-- The two descriptions of `S^{(n+1)+V}` agree: `Iⁿ⁺¹ × S^V → S^{(n+1)+V}` is the composite of
`I × (Iⁿ × S^V) → I × S^{n+V}` and `I × S^{n+V} → S^{(n+1)+V}`. -/
theorem coneSphere_cubeSphere (t : I) (x : Fin n → I) (s : OnePoint V) :
    coneSphere G t (cubeSphere G x s) = cubeSphere G (Fin.cons t x : Fin (n + 1) → I) s := by
  refine onePoint_eq_of_forall_coe fun p ↦ ?_
  rw [coneSphere_eq_coe_iff, cubeSphere_eq_coe_iff, eq_comm (b := cubeSphere G x s),
    cubeSphere_eq_coe_iff, Fin.forall_fin_succ, and_assoc]
  simp only [Fin.cons_zero, Fin.cons_succ, tailCoord]

theorem notMem_range_cubeEmbedding {x : Fin n → I} {s : OnePoint V} :
    (x, s) ∉ range (cubeEmbedding G (V := V)) ↔ x ∈ Cube.boundary (Fin n) ∨ s = ∞ := by
  constructor
  · intro h
    by_contra h'
    rw [not_or] at h'
    refine h ?_
    have h1 : ∀ i, x i ∈ range lineEmbedding := fun i ↦ by
      rw [mem_range_lineEmbedding, ← not_or]
      exact fun hi ↦ h'.1 ⟨i, hi⟩
    choose y hy using h1
    obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h'.2
    exact ⟨((y : TrivialRep G n), v), Prod.ext (funext hy) rfl⟩
  · rintro (⟨i, hi⟩ | h) ⟨p, hp⟩
    · have h1 : lineEmbedding (p.1 i) = x i := congrFun (congrArg Prod.fst hp) i
      have h2 := mem_range_lineEmbedding.1 ⟨_, h1⟩
      exact hi.elim h2.1 h2.2
    · exact OnePoint.coe_ne_infty _ ((congrArg Prod.snd hp).trans h)

theorem notMem_range_coneEmbedding {t : I} {z : AddSphere G V n} :
    (t, z) ∉ range (coneEmbedding G (V := V)) ↔ (t = 0 ∨ t = 1) ∨ z = ∞ := by
  constructor
  · intro h
    by_contra h'
    rw [not_or] at h'
    refine h ?_
    have h1 : t ∈ range lineEmbedding := by
      rw [mem_range_lineEmbedding, ← not_or]
      exact h'.1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨p, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h'.2
    exact ⟨((Fin.cons y p.1 : Fin (n + 1) → ℝ), p.2),
      Prod.ext hy (congrArg OnePoint.some (Prod.ext rfl rfl))⟩
  · rintro (h | h) ⟨p, hp⟩
    · have h2 := mem_range_lineEmbedding.1 ⟨_, congrArg Prod.fst hp⟩
      exact h.elim h2.1 h2.2
    · exact OnePoint.coe_ne_infty (tailCoord p) ((congrArg Prod.snd hp).trans h)

theorem cubeSphere_of_mem_boundary {x : Fin n → I} (hx : x ∈ Cube.boundary (Fin n))
    (s : OnePoint V) : cubeSphere G x s = ∞ :=
  onePointCollapse_of_notMem (notMem_range_cubeEmbedding.2 (.inl hx))

@[simp]
theorem cubeSphere_infty (x : Fin n → I) : cubeSphere G x (∞ : OnePoint V) = ∞ :=
  onePointCollapse_of_notMem (notMem_range_cubeEmbedding.2 (.inr rfl))

@[simp]
theorem coneSphere_zero (z : AddSphere G V n) : coneSphere G 0 z = ∞ :=
  onePointCollapse_of_notMem (notMem_range_coneEmbedding.2 (.inl (.inl rfl)))

@[simp]
theorem coneSphere_one (z : AddSphere G V n) : coneSphere G 1 z = ∞ :=
  onePointCollapse_of_notMem (notMem_range_coneEmbedding.2 (.inl (.inr rfl)))

@[simp]
theorem coneSphere_infty (t : I) : coneSphere G t (∞ : AddSphere G V n) = ∞ :=
  onePointCollapse_of_notMem (notMem_range_coneEmbedding.2 (.inr rfl))

theorem cubeSphere_smul [Group G] [MulAction G V] (g : G) (x : Fin n → I) (s : OnePoint V) :
    cubeSphere G x (g • s) = g • cubeSphere G x s := by
  refine onePoint_eq_of_forall_coe fun p ↦ ?_
  rw [cubeSphere_eq_coe_iff, ← inv_smul_eq_iff, eq_comm (a := g • cubeSphere G x s),
    ← inv_smul_eq_iff, onePoint_smul_coe, onePoint_smul_coe, eq_comm (b := cubeSphere G x s),
    cubeSphere_eq_coe_iff]
  rfl

theorem coneSphere_smul [Group G] [MulAction G V] (g : G) (t : I) (z : AddSphere G V n) :
    coneSphere G t (g • z) = g • coneSphere G t z := by
  refine onePoint_eq_of_forall_coe fun p ↦ ?_
  rw [coneSphere_eq_coe_iff, ← inv_smul_eq_iff, eq_comm (a := g • coneSphere G t z),
    ← inv_smul_eq_iff, onePoint_smul_coe, onePoint_smul_coe, eq_comm (b := coneSphere G t z),
    coneSphere_eq_coe_iff]
  rfl

variable [TopologicalSpace V]

theorem isOpenEmbedding_cubeEmbedding :
    IsOpenEmbedding (cubeEmbedding G (V := V) (n := n)) := by
  have h : IsOpenEmbedding (fun (x : Fin n → ℝ) i ↦ lineEmbedding (x i)) :=
    ⟨IsEmbedding.piMap fun _ ↦ isOpenEmbedding_lineEmbedding.isEmbedding, by
      have : range (fun (x : Fin n → ℝ) i ↦ lineEmbedding (x i)) =
          univ.pi fun _ ↦ range lineEmbedding := range_piMap fun _ ↦ lineEmbedding
      rw [this]
      exact isOpen_set_pi finite_univ fun _ _ ↦ isOpenEmbedding_lineEmbedding.isOpen_range⟩
  exact h.prodMap OnePoint.isOpenEmbedding_coe

theorem isOpenEmbedding_coneEmbedding :
    IsOpenEmbedding (coneEmbedding G (V := V) (n := n)) := by
  let e : (TrivialRep G (n + 1) × V) ≃ₜ ℝ × (TrivialRep G n × V) :=
    { toFun := fun p ↦ (p.1 0, tailCoord p)
      invFun := fun q ↦ ((Fin.cons q.1 q.2.1 : Fin (n + 1) → ℝ), q.2.2)
      left_inv := fun p ↦ Prod.ext (Fin.cons_self_tail p.1) rfl
      right_inv := fun q ↦ rfl
      continuous_toFun := by
        have h : Continuous fun p : TrivialRep G (n + 1) × V ↦ (p.1 : Fin (n + 1) → ℝ) :=
          continuous_fst
        exact ((continuous_apply 0).comp h).prodMk
          ((continuous_pi fun i ↦ (continuous_apply (Fin.succ i)).comp h).prodMk continuous_snd)
      continuous_invFun := by
        have h : Continuous fun q : ℝ × (TrivialRep G n × V) ↦ (q.2.1 : Fin n → ℝ) :=
          continuous_fst.comp continuous_snd
        exact (continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun i ↦ (continuous_apply i).comp h) i).prodMk (continuous_snd.comp continuous_snd) }
  exact (isOpenEmbedding_lineEmbedding.prodMap OnePoint.isOpenEmbedding_coe).comp
    e.isOpenEmbedding

variable [T2Space V] [LocallyCompactSpace V]

/-- `S^{n+V}` is the quotient of `Iⁿ × S^V` by `∂Iⁿ × S^V ∪ Iⁿ × ∞`. -/
theorem isCollapse_cubeSphere :
    IsCollapse (fun p : (Fin n → I) × OnePoint V ↦ cubeSphere G p.1 p.2)
      {p | p.1 ∈ Cube.boundary (Fin n) ∨ p.2 = ∞} ∞ := by
  have : T2Space (TrivialRep G n × V) := inferInstance
  have h := isCollapse_onePointCollapse (isOpenEmbedding_cubeEmbedding (G := G) (V := V) (n := n))
    ⟨(fun _ ↦ 0, ∞), notMem_range_cubeEmbedding.2 (.inr rfl)⟩
  have hs : {p | p.1 ∈ Cube.boundary (Fin n) ∨ p.2 = ∞} =
      (range (cubeEmbedding G (V := V) (n := n)))ᶜ :=
    ext fun _ ↦ notMem_range_cubeEmbedding.symm
  rw [hs]
  exact h

/-- `S^{(n+1)+V}` is the quotient of `I × S^{n+V}` by `∂I × S^{n+V} ∪ I × ∞`. -/
theorem isCollapse_coneSphere :
    IsCollapse (fun p : I × AddSphere G V n ↦ coneSphere G p.1 p.2)
      {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = ∞} ∞ := by
  have h := isCollapse_onePointCollapse (isOpenEmbedding_coneEmbedding (G := G) (V := V) (n := n))
    ⟨(0, ∞), notMem_range_coneEmbedding.2 (.inr rfl)⟩
  have hs : {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = ∞} = (range (coneEmbedding G (V := V) (n := n)))ᶜ :=
    ext fun _ ↦ notMem_range_coneEmbedding.symm
  rw [hs]
  exact h

theorem continuous_cubeSphere :
    Continuous fun p : (Fin n → I) × OnePoint V ↦ cubeSphere G p.1 p.2 :=
  isCollapse_cubeSphere.isQuotientMap.continuous

theorem continuous_coneSphere :
    Continuous fun p : I × AddSphere G V n ↦ coneSphere G p.1 p.2 :=
  isCollapse_coneSphere.isQuotientMap.continuous

/-- Each point of `S^{n+V}` is the image of a point of `Iⁿ × S^V`. -/
theorem exists_cubeSphere_eq (z : AddSphere G V n) : ∃ x s, cubeSphere G x s = z :=
  let ⟨p, hp⟩ := (isCollapse_cubeSphere (G := G) (V := V)).isQuotientMap.surjective z
  ⟨p.1, p.2, hp⟩

end Sphere

end TopComb
