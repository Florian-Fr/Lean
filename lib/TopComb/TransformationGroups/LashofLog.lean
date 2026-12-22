module

public import TopComb.TransformationGroups.ToralFixedSets
public import TopComb.TransformationGroups.TwistedJoinHomotopy
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Based logarithms for compact commutative Lie groups

For the Lashof–May–Segal comparison, the varying part of a cocycle is based
at the identity along the contractible space `EG`. It therefore takes values
in the identity component. We identify this component with a torus and use
homotopy lifting in each circle coordinate. Normalizing the logarithm at
the basepoint makes it unique, even in families.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval ContinuousMap

namespace TopComb.Lashof

/-- The vertex of the Milnor join with label `1` and index `0`. -/
def origin (G : Type*) [Group G] : MilnorJoin G where
  weight n := if n = 0 then 1 else 0
  nonneg n := by split <;> simp
  finite := (finite_singleton 0).subset fun n hn => by
    by_contra h
    exact hn (ite_eq_right h)
  sum := hasSum_ite_eq 0 1
  label _ _ := 1

/-- A contraction to the chosen vertex, with the constant end first. -/
theorem contraction (G : Type*) [Group G] [TopologicalSpace G] :
    (ContinuousMap.const (MilnorJoin G) (origin G)).Homotopic (ContinuousMap.id _) := by
  have he (u : Unit) (e : MilnorJoin G) : u • e = e := by
    rw [Subsingleton.elim u 1, one_smul]
  obtain ⟨H⟩ := MilnorJoin.equivariant_homotopy
    (f := ContinuousMap.const (MilnorJoin G) (origin G)) (g := ContinuousMap.id _)
    (fun u _ => (he u _).symm) (fun (_ : Unit) _ => rfl)
  exact ⟨H.toHomotopy⟩

theorem contractible (G : Type*) [Group G] [TopologicalSpace G] :
    ContractibleSpace (MilnorJoin G) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨origin G, (contraction G).symm⟩

variable (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Torus coordinates on the connected component of the identity. -/
abbrev Coordinates (n : ℕ) := (Subgroup.connectedComponentOfOne A) ≃ₜ* (Fin n → Circle)

theorem exists_coordinates [CompactSpace A]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) :
    ∃ n : ℕ, Nonempty (Coordinates A n) := by
  let C := Subgroup.connectedComponentOfOne A
  have hc : IsClosed (C : Set A) := isClosed_connectedComponent
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hA C hc
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact exists_continuousMulEquiv_pi_circle hL

variable {A} {n : ℕ} (c : Coordinates A n)

/-- Exponentiation into the identity component. -/
def exponential : C(Fin n → ℝ, A) :=
  ⟨fun v => (c.symm (fun i => Circle.exp (v i))).val,
    continuous_subtype_val.comp (c.symm.continuous.comp
      (continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)))⟩

@[simp] theorem exponential_zero : exponential c 0 = 1 := by
  change (c.symm (fun i => Circle.exp (0 : ℝ))).val = 1
  simp
  rfl

theorem exponential_sub (u v : Fin n → ℝ) :
    exponential c (u - v) = exponential c u / exponential c v := by
  have h : (fun i => Circle.exp ((u - v) i)) =
      (fun i => Circle.exp (u i)) / (fun i => Circle.exp (v i)) :=
    funext fun i => Circle.exp_sub _ _
  simp only [exponential, ContinuousMap.coe_mk, h, map_div]
  rfl

theorem exponential_add (u v : Fin n → ℝ) :
    exponential c (u + v) = exponential c u * exponential c v := by
  have h : (fun i => Circle.exp ((u + v) i)) =
      (fun i => Circle.exp (u i)) * (fun i => Circle.exp (v i)) :=
    funext fun i => Circle.exp_add _ _
  simp only [exponential, ContinuousMap.coe_mk, h, map_mul]
  rfl

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

/-- Uniqueness of logarithms on a connected parameter space, after fixing one value. -/
theorem logarithm_unique [PreconnectedSpace E] {u v : E → Fin n → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (he : ∀ e, exponential c (u e) = exponential c (v e)) (o : E) (ho : u o = v o) :
    u = v := by
  funext e i
  have hi (z : E) : Circle.exp (u z i) = Circle.exp (v z i) := by
    have h := Subtype.val_injective (he z :
      (c.symm (fun j => Circle.exp (u z j))).val = (c.symm (fun j => Circle.exp (v z j))).val)
    exact congrFun (c.symm.injective h) i
  exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    ((continuous_apply i).comp hu) ((continuous_apply i).comp hv) (funext hi) o
    (congrFun ho i)) e

/-- A continuous family of maps on a contractible parameter space, based at one,
admits a jointly continuous family of logarithms based at zero. -/
theorem exists_logarithm (o : E)
    (hE : (ContinuousMap.const E o).Homotopic (ContinuousMap.id E))
    (f : C(E × Y, A)) (hf : ∀ y, f (o, y) = 1) :
    ∃ L : C(E × Y, Fin n → ℝ), (∀ y, L (o, y) = 0) ∧ ∀ z, exponential c (L z) = f z := by
  obtain ⟨H⟩ := hE
  have hmem (p : E × Y) : f p ∈ Subgroup.connectedComponentOfOne A := by
    let g : I → A := fun t => f (H (t, p.1), p.2)
    have hc : Continuous g := by unfold g; fun_prop
    have ho : g 0 = 1 := by simp [g, hf]
    exact (isPreconnected_univ.image g hc.continuousOn).subset_connectedComponent
      ⟨0, mem_univ _, ho⟩ ⟨1, mem_univ _, by simp [g]⟩
  let f' : C(E × Y, Subgroup.connectedComponentOfOne A) :=
    ⟨fun z => ⟨f z, hmem z⟩, f.continuous.subtype_mk _⟩
  have hf' (y : Y) : f' (o, y) = 1 := Subtype.ext (hf y)
  let F (i : Fin n) : C(I × E × Y, Circle) :=
    ⟨fun z => c (f' (H (z.1, z.2.1), z.2.2)) i, by fun_prop⟩
  have h0 (i : Fin n) (z : E × Y) : F i (0, z) = Circle.exp ((0 : C(E × Y, ℝ)) z) := by
    simp [F, hf']
  let U (i : Fin n) := Circle.isCoveringMap_exp.liftHomotopy (F i) 0 (h0 i)
  let T : C(E × Y, Fin n → ℝ) := ⟨fun z i => U i (1, z),
    continuous_pi fun i => (U i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have ht (z : E × Y) : exponential c (T z) = f z := by
    have ha : (fun i => Circle.exp (T z i)) = c (f' z) := by
      funext i
      have hi := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (F i) 0 (h0 i)) (1, z)
      exact hi.trans (by simp [F])
    change (c.symm (fun i => Circle.exp (T z i))).val = _
    rw [ha, c.symm_apply_apply]
    rfl
  exact ⟨⟨fun z => T z - T (o, z.2), by fun_prop⟩, fun y => sub_self _, fun z => by
    change exponential c (T z - T (o, z.2)) = _
    rw [exponential_sub, ht, ht, hf, div_one]⟩

end TopComb.Lashof
