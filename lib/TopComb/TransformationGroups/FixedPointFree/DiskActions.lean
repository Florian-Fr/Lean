module

public import TopComb.EuclideanTelescopes.LinkGauge
public import TopComb.EuclideanTelescopes.Shear
public import TauCeti.Topology.Homotopy.HomotopyEquiv
import Mathlib.Analysis.Convex.Contractible

/-!
# Actions on disks from contractible simplicial complexes

Let the group `G` act on a finite set `ι` and let `K` be a `G`-invariant contractible simplicial
complex on `ι` which does not contain the simplex `ι`. Then `G` acts on the closed disk `Dⁿ`, for
all `n > 2 |ι|`, such that the fixed point set is homotopy equivalent to that of the realization of
`K` (`TopComb.exists_mulAction_closedBall`). See G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), Section I.8, p. 57.

There the disk is a regular neighborhood of `K` in the boundary of the simplex, by a theorem of
J. H. C. Whitehead. Here we take the open subset `W` of the boundary of the simplex which is given
by `K`, with its invariant gauge `a` (`TopComb.linkGauge`). The product of `W` with a vector space
`F` of sufficiently large dimension is a euclidean space, because `K` is contractible, and
`{(w, v, t) ∈ W × F × ℝ | a(w) + |v| + |t| ≤ 1}` is a disk
(`TopComb.Gauge.nonempty_homeomorph_closedBall`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module
open scoped ContinuousMap unitInterval

namespace TopComb

namespace Gauge

variable {W : Type*} [TopologicalSpace W] (a : Gauge W) (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The points `(w, v, t)` with `a(w) + |v| + |t| ≤ 1` and `w ∈ S`. -/
def stable (S : Set W) : Set ((W × F) × ℝ) :=
  {p | (a.prod (norm F)) p.1 + |p.2| ≤ 1 ∧ p.1.1 ∈ S}

variable {S : Set W}

theorem flow_mem_stable (hS : ∀ s, ∀ w ∈ S, a.flow s w ∈ S) {p : (W × F) × ℝ}
    (hp : p ∈ a.stable F S) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((a.flow (-(s * Real.log (1 + a p.1.1))) p.1.1, (1 - s) • p.1.2), (1 - s) * p.2) ∈
      a.stable F S := by
  have h2 : a p.1.1 + ‖p.1.2‖ + |p.2| ≤ 1 := hp.1
  refine ⟨?_, hS _ _ hp.2⟩
  change a (a.flow _ p.1.1) + ‖(1 - s) • p.1.2‖ + |(1 - s) * p.2| ≤ 1
  have h3 := a.nonneg p.1.1
  have h4 : a (a.flow (-(s * Real.log (1 + a p.1.1))) p.1.1) ≤ a p.1.1 := by
    rw [a.apply_flow]
    refine mul_le_of_le_one_left h3 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0 ?_)))
    exact Real.log_nonneg (by linarith)
  rw [norm_smul, abs_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
  have h5 : (1 - s) * ‖p.1.2‖ ≤ ‖p.1.2‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h6 : (1 - s) * |p.2| ≤ |p.2| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith

/-- `{(w, v, t) | a(w) + |v| + |t| ≤ 1, w ∈ S}` is homotopy equivalent to `S` for every invariant
subset `S` of `W`. -/
theorem nonempty_stable_homotopyEquiv (hS : ∀ s, ∀ w ∈ S, a.flow s w ∈ S) :
    Nonempty (a.stable F S ≃ₕ S) := by
  have hlog : Continuous fun w : W => Real.log (1 + a w) :=
    (continuous_const.add a.continuous_toFun).log fun w =>
      (add_pos_of_pos_of_nonneg one_pos (a.nonneg w)).ne'
  have hin (w : S) :
      ((a.flow (-Real.log (1 + a w.1)) w.1, (0 : F)), (0 : ℝ)) ∈ a.stable F S := by
    refine ⟨?_, hS _ _ w.2⟩
    change a (a.flow _ w.1) + ‖(0 : F)‖ + |0| ≤ 1
    have h := a.nonneg w.1
    rw [a.apply_flow_neg_log (by linarith), norm_zero, abs_zero, add_zero, add_zero,
      inv_mul_le_iff₀ (by linarith)]
    linarith
  let f : C(a.stable F S, S) := ⟨fun p => ⟨p.1.1.1, p.2.2⟩, by fun_prop⟩
  let g : C(S, a.stable F S) := ⟨fun w => ⟨_, hin w⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ continuous_const)
      continuous_const) _
    exact a.continuous_flow_comp (hlog.comp continuous_subtype_val).neg continuous_subtype_val⟩
  refine ⟨⟨f, g, ⟨ContinuousMap.Homotopy.symm ?_⟩, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩⟩
  · have hm (q : I × a.stable F S) := a.flow_mem_stable F hS q.2.2 q.1.2.1 q.1.2.2
    refine
      { toFun := fun q => ⟨_, hm q⟩
        continuous_toFun := ?_
        map_zero_left := fun p => Subtype.ext ?_
        map_one_left := fun p => Subtype.ext ?_ }
    · have h1 : Continuous fun q : I × a.stable F S => q.2.1.1.1 := by fun_prop
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ (by fun_prop))
        (by fun_prop)) _
      exact a.continuous_flow_comp
        ((continuous_subtype_val.comp continuous_fst).mul (hlog.comp h1)).neg h1
    · simp [a.flow_zero]
    · simp [f, g]
  · refine
      { toFun := fun q => ⟨a.flow (-((q.1 : ℝ) * Real.log (1 + a q.2.1))) q.2.1, hS _ _ q.2.2⟩
        continuous_toFun := ?_
        map_zero_left := fun p => Subtype.ext ?_
        map_one_left := fun p => Subtype.ext ?_ }
    · have h1 : Continuous fun q : I × S => q.2.1 := by fun_prop
      exact (a.continuous_flow_comp
        ((continuous_subtype_val.comp continuous_fst).mul (hlog.comp h1)).neg h1).subtype_mk _
    · simp [a.flow_zero]
    · simp [f, g]

end Gauge

section Action

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [Nonempty ι] [MulAction G ι]
  {K : PreAbstractSimplicialComplex ι}

/-- The orbit relation of the action on the vertices. -/
def sameOrbit (G : Type*) [Group G] {ι : Type*} [MulAction G ι] (v w : ι) : Prop :=
  ∃ g : G, g • v = w

omit [Nonempty ι] in
theorem argmaxSet_comp_perm (π : Equiv.Perm ι) (x : ι → ℝ) :
    argmaxSet (x ∘ π) = (argmaxSet x).map π.symm.toEmbedding := by
  ext v
  simp only [mem_argmaxSet, Finset.mem_map_equiv, Equiv.symm_symm, Function.comp_apply]
  exact ⟨fun h w => by simpa using h (π.symm w), fun h w => h (π w)⟩

/-- The action of `G` on the open subset of the boundary of the simplex by permutations of the
coordinates. -/
@[instance_reducible]
def linkAction (hK : ∀ (g : G) (s : Finset ι), s.map (MulAction.toPerm g).toEmbedding ∈ K ↔ s ∈ K) :
    MulAction G (boundaryModel K) where
  smul g x := ⟨x.1 ∘ MulAction.toPerm g⁻¹, fun v => x.2.1 _,
    x.2.2.1.imp' (g • ·) fun v hv => by simpa using hv,
    x.2.2.2.1.imp' (g • ·) fun v hv => by simpa using hv, by
      rw [argmaxSet_comp_perm]
      have h : (MulAction.toPerm g⁻¹ : Equiv.Perm ι).symm = MulAction.toPerm g :=
        Equiv.ext fun v => by simp
      rw [h]
      exact (hK g _).2 x.2.2.2.2⟩
  one_smul x := Subtype.ext (funext fun v => by
    change x.1 ((1 : G)⁻¹ • v) = x.1 v
    rw [inv_one, one_smul])
  mul_smul g h x := Subtype.ext (funext fun v => by
    change x.1 ((g * h)⁻¹ • v) = x.1 (h⁻¹ • g⁻¹ • v)
    rw [mul_inv_rev, mul_smul])

/-- **Actions on disks from contractible complexes** (Bredon, *Introduction to Compact
Transformation Groups*, Section I.8, p. 57): let `G` act on the finite set `ι` and let `K` be an
invariant simplicial complex on `ι`, contractible and without the simplex `ι`. For every
`n > 2 |ι|` there is an action of `G` on the closed disk `Dⁿ` by homeomorphisms whose fixed point
set is homotopy equivalent to the open model of the fixed point set of `K`. -/
theorem exists_mulAction_closedBall
    (hK : ∀ (g : G) (s : Finset ι), s.map (MulAction.toPerm g).toEmbedding ∈ K ↔ s ∈ K)
    (hu : Finset.univ ∉ K) [ContractibleSpace (openModel K)] {n : ℕ}
    (hn : 2 * Fintype.card ι < n) :
    ∃ _ : MulAction G (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ContinuousConstSMul G (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        Nonempty (MulAction.fixedPoints G (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₕ
          openModelRel K (sameOrbit G)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * Fintype.card ι + j + 1 := ⟨n - 2 * Fintype.card ι - 1, by omega⟩
  let F := (ℝ × ℝ) × ((ι → ℝ) × EuclideanSpace ℝ (Fin j))
  let a := linkGauge hu
  obtain ⟨x₀⟩ : Nonempty (openModel K) := inferInstance
  obtain ⟨q, hq⟩ := exists_linkGauge_eq_zero hu x₀.2
  -- the product with `F` is a euclidean space
  obtain ⟨e⟩ : Nonempty (boundaryModel K × F ≃ₜ
      EuclideanSpace ℝ (Fin (2 * Fintype.card ι + j))) := by
    obtain ⟨e₁⟩ := nonempty_homeomorph_prod_of_contractible (isOpen_openModel K)
    let l : (((ι → ℝ) × (ι → ℝ)) × EuclideanSpace ℝ (Fin j)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (2 * Fintype.card ι + j)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [two_mul])
    exact ⟨((((Homeomorph.prodAssoc _ _ _).symm.trans ((boundaryModelHomeomorph hu).prodCongr
      (Homeomorph.refl _))).trans (Homeomorph.prodAssoc _ _ _).symm).trans
      (e₁.symm.prodCongr (Homeomorph.refl _))).trans l.toHomeomorph⟩
  let b := a.prod (Gauge.norm F)
  obtain ⟨h⟩ := b.nonempty_homeomorph_closedBall e (q := (q, 0)) (by
    change a q + ‖(0 : F)‖ = 0
    rw [norm_zero, add_zero]
    exact hq)
  let P : Set ((boundaryModel K × F) × ℝ) := {p | b p.1 + |p.2| ≤ 1}
  let _ := linkAction hK
  have hga (g : G) (w : boundaryModel K) : a (g • w) = a w :=
    linkGauge_comp_perm hu (π := MulAction.toPerm g⁻¹) (hK g⁻¹) rfl
  let actP : MulAction G P :=
    { smul := fun g p => ⟨((g • p.1.1.1, p.1.1.2), p.1.2), by
        change a (g • p.1.1.1) + ‖p.1.1.2‖ + |p.1.2| ≤ 1
        rw [hga]
        exact p.2⟩
      one_smul := fun p => Subtype.ext (Prod.ext (Prod.ext (one_smul G p.1.1.1) rfl) rfl)
      mul_smul := fun g g' p =>
        Subtype.ext (Prod.ext (Prod.ext (mul_smul g g' p.1.1.1) rfl) rfl) }
  have hsmul (g : G) (p : P) : (g • p).1 = ((g • p.1.1.1, p.1.1.2), p.1.2) := rfl
  have hcW (g : G) : Continuous fun w : boundaryModel K => g • w := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  have hcP (g : G) : Continuous fun p : P => g • p := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ (by fun_prop))
      (by fun_prop)) _
    exact (hcW g).comp (by fun_prop)
  let act : MulAction G (closedBall (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card ι + j + 1))) 1) :=
    h.toEquiv.mulAction G
  have hact (g : G) (x) : h (g • x) = g • h x := h.apply_symm_apply _
  refine ⟨act, ⟨fun g => ?_⟩, ?_⟩
  · exact h.symm.continuous.comp ((hcP g).comp h.continuous)
  -- the fixed point set
  let S : Set (boundaryModel K) := {w | ∀ v v', sameOrbit G v v' → w.1 v = w.1 v'}
  have hSfix (w : boundaryModel K) : w ∈ S ↔ ∀ g : G, g • w = w := by
    constructor
    · intro hw g
      exact Subtype.ext (funext fun v => (hw v _ ⟨g⁻¹, rfl⟩).symm)
    · rintro hw v _ ⟨g, rfl⟩
      have h1 := congrFun (congrArg Subtype.val (hw g⁻¹)) v
      change w.1 (g⁻¹⁻¹ • v) = w.1 v at h1
      rw [inv_inv] at h1
      exact h1.symm
  have hS (s : ℝ) (w) (hw : w ∈ S) : a.flow s w ∈ S := fun v v' hv => by
    change w.1 v ^ _ = w.1 v' ^ _
    rw [hw v v' hv]
  obtain ⟨e₂⟩ := a.nonempty_stable_homotopyEquiv F hS
  let h₁ : MulAction.fixedPoints G
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card ι + j + 1))) 1) ≃ₜ
        MulAction.fixedPoints G P :=
    h.subtype fun x => forall_congr' fun g => by rw [← hact, h.injective.eq_iff]
  let h₂ : MulAction.fixedPoints G P ≃ₜ a.stable F S :=
    { toFun := fun p => ⟨p.1.1, p.1.2, (hSfix _).2 fun g =>
        congrArg (fun p : P => p.1.1.1) (p.2 g)⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, fun g => Subtype.ext
        (Prod.ext (Prod.ext ((hSfix _).1 p.2.2 g) rfl) rfl)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h₃ : S × (ℝ × ℝ) ≃ₜ openModelRel K (sameOrbit G) :=
    { toFun := fun p => ⟨boundaryModelHomeomorph hu (p.1.1, p.2), (boundaryModelHomeomorph hu _).2,
        fun v v' hv => by
          rw [coe_boundaryModelHomeomorph, coe_boundaryModelHomeomorph, p.1.2 v v' hv]⟩
      invFun := fun x => (⟨((boundaryModelHomeomorph hu).symm ⟨x.1, x.2.1⟩).1, fun v v' hv => by
        change (x.1 v - _) / _ = (x.1 v' - _) / _
        rw [x.2.2 v v' hv]⟩, ((boundaryModelHomeomorph hu).symm ⟨x.1, x.2.1⟩).2)
      left_inv := fun p => by
        have h1 := (boundaryModelHomeomorph hu).symm_apply_apply (p.1.1, p.2)
        have h2 : ((boundaryModelHomeomorph hu).symm (boundaryModelHomeomorph hu (p.1.1, p.2))).1 =
          p.1.1 := congrArg Prod.fst h1
        have h3 : ((boundaryModelHomeomorph hu).symm (boundaryModelHomeomorph hu (p.1.1, p.2))).2 =
          p.2 := congrArg Prod.snd h1
        exact Prod.ext (Subtype.ext h2) h3
      right_inv := fun x => by
        have h1 := (boundaryModelHomeomorph hu).apply_symm_apply ⟨x.1, x.2.1⟩
        have h2 : (boundaryModelHomeomorph hu
          ((boundaryModelHomeomorph hu).symm ⟨x.1, x.2.1⟩) : ι → ℝ) = x.1 := congrArg Subtype.val h1
        exact Subtype.ext h2
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp
          ((boundaryModelHomeomorph hu).continuous.comp ?_)) _
        fun_prop
      continuous_invFun := by
        have h1 : Continuous fun x : openModelRel K (sameOrbit G) =>
            (boundaryModelHomeomorph hu).symm ⟨x.1, x.2.1⟩ :=
          (boundaryModelHomeomorph hu).symm.continuous.comp (by fun_prop)
        exact ((continuous_fst.comp h1).subtype_mk _).prodMk (continuous_snd.comp h1) }
  exact ⟨((h₁.trans h₂).toHomotopyEquiv.trans e₂).trans
    ((ContinuousMap.HomotopyEquiv.prodContractible S (ℝ × ℝ)).symm.trans h₃.toHomotopyEquiv)⟩

end Action

end TopComb
