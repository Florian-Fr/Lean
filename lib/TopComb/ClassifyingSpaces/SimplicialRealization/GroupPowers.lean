module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Algebra.MulAction
public import TopComb.ClassifyingSpaces.SimplicialRealization.Basic

/-!
# The simplicial space of the powers `Gⁿ⁺¹` of a topological group

The simplicial space `groupPowers G` has the space `Gⁿ⁺¹` of `n`-simplices; faces omit and
degeneracies repeat a coordinate. The group `G` acts on it by left multiplication of all
coordinates. We show that the geometric realization `|G^{•+1}|` is a `G`-space if `G` is locally
compact, and that it is contractible.

* `groupPowers G`, `SimplicialRealization.groupPowersAction`;
* `continuousSMul_groupPowers`, `contractibleSpace_groupPowers`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite Topology unitInterval

universe u

namespace TopComb

/-! ### Points of the standard simplex -/

section Simplex

variable {T : Type*} [TopologicalSpace T] {n : ℕ}

/-- Maps into a finite-dimensional simplex are continuous if their weights are. -/
theorem continuous_stdSimplex {f : T → StdSimplex ℝ (Fin n)}
    (h : ∀ i, Continuous fun z => (f z).weights i) : Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff.2 (continuous_pi h)

theorem weights_map_apply {m : ℕ} (f : Fin m → Fin n) (t : StdSimplex ℝ (Fin m)) (j : Fin n) :
    (t.map f).weights j = ∑ i with f i = j, t.weights i := by
  classical
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

/-- The point `(s, (1 - s) t)` of the cone over the simplex. -/
def coneSimplex (s : I) (t : StdSimplex ℝ (Fin n)) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (s : ℝ) fun i => (1 - s) * t.weights i)
  nonneg i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact s.2.1
    · exact mul_nonneg (sub_nonneg.2 s.2.2) (t.weights_nonneg j)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
    change (s : ℝ) + ∑ i, (1 - (s : ℝ)) * t.weights i = 1
    rw [← Finset.mul_sum, t.total_of_fintype]
    ring

@[simp]
theorem coneSimplex_zero (s : I) (t : StdSimplex ℝ (Fin n)) :
    (coneSimplex s t).weights 0 = s := rfl

@[simp]
theorem coneSimplex_succ (s : I) (t : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (coneSimplex s t).weights i.succ = (1 - s) * t.weights i := rfl

theorem continuous_coneSimplex :
    Continuous fun p : I × StdSimplex ℝ (Fin n) => coneSimplex p.1 p.2 := by
  refine continuous_stdSimplex fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_subtype_val.comp continuous_fst
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)

end Simplex

/-! ### The simplicial space -/

variable (G : Type u) [TopologicalSpace G]

/-- **The simplicial space `[n] ↦ Gⁿ⁺¹`.** A morphism `f : [m] → [n]` acts by
`(x_0, …, x_n) ↦ (x_{f 0}, …, x_{f m})`. -/
def groupPowers : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → G)
  map f := TopCat.ofHom ⟨fun x i => x (f.unop.toOrderHom i),
    continuous_pi fun i => continuous_apply (f.unop.toOrderHom i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace SimplicialRealization

variable {G}

/-- The point `[x, t]` of `|G^{•+1}|`. -/
def powerMk (n : ℕ) (x : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) :
    SimplicialRealization (groupPowers G) :=
  mk (X := groupPowers G) (SimplexCategory.mk n) (x, t)

theorem powerMk_comp {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Fin (n + 1) → G)
    (t : StdSimplex ℝ (Fin (m + 1))) : powerMk m (x ∘ f) t = powerMk n x (t.map f) :=
  sound (X := groupPowers G) (SimplexCategory.Hom.mk f : SimplexCategory.mk m ⟶ .mk n) x t

theorem power_ind {P : SimplicialRealization (groupPowers G) → Prop}
    (h : ∀ n x t, P (powerMk n x t)) (z) : P z :=
  ind (fun n p => h n.len p.1 p.2) z

theorem continuous_powerMk (n : ℕ) : Continuous fun p : (Fin (n + 1) → G) ×
    StdSimplex ℝ (Fin (n + 1)) => powerMk n p.1 p.2 :=
  continuous_mk (X := groupPowers G) (SimplexCategory.mk n)

/-- A compatible family of maps on `Gⁿ⁺¹ × Δⁿ` defines a map on `|G^{•+1}|`. -/
def powerLift {Z : Type*} (g : ∀ n : ℕ, (Fin (n + 1) → G) → StdSimplex ℝ (Fin (n + 1)) → Z)
    (h : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) x t, g m (x ∘ f) t = g n x (t.map f)) :
    SimplicialRealization (groupPowers G) → Z :=
  lift (X := groupPowers G) (fun n p => g n.len p.1 p.2) fun f x t => h f.toOrderHom x t

theorem powerLift_mk {Z : Type*}
    (g : ∀ n : ℕ, (Fin (n + 1) → G) → StdSimplex ℝ (Fin (n + 1)) → Z)
    (h : ∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) x t, g m (x ∘ f) t = g n x (t.map f))
    (n x t) : powerLift g h (powerMk n x t) = g n x t := rfl

variable [Group G]

/-- `G` acts on `|G^{•+1}|` by `g [x, t] = [g x, t]`. -/
instance groupPowersAction : MulAction G (SimplicialRealization (groupPowers G)) where
  smul g := powerLift (fun n x t => powerMk n (fun i => g * x i) t) fun f x t =>
    powerMk_comp f (fun i => g * x i) t
  one_smul z := by
    induction z using power_ind with
    | h n x t => exact congrArg (fun y => powerMk n y t) (funext fun i => one_mul (x i))
  mul_smul g h z := by
    induction z using power_ind with
    | h n x t => exact congrArg (fun y => powerMk n y t) (funext fun i => mul_assoc g h (x i))

theorem smul_powerMk (g : G) (n x t) :
    g • powerMk n x t = powerMk n (fun i => g * x i) t := rfl

/-- For a locally compact group the action on `|G^{•+1}|` is continuous. -/
instance continuousSMul_groupPowers [IsTopologicalGroup G] [LocallyCompactSpace G] :
    ContinuousSMul G (SimplicialRealization (groupPowers G)) := by
  refine ⟨?_⟩
  have h : Continuous fun p : SimplicialRealization (groupPowers G) × G => p.2 • p.1 := by
    refine continuous_prod_iff.2 fun n => ?_
    refine (continuous_powerMk (G := G) n.len).comp (Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_snd.comp continuous_fst))
    exact continuous_snd.mul ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
  exact h.comp continuous_swap

/-! ### Contractibility -/

/-- The extension of a monotone map by `0 ↦ 0`. -/
def extendOrder {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.cons 0 fun i => (f i).succ
  monotone' i j := by
    refine Fin.cases (fun _ => Fin.zero_le _) (fun i => ?_) i
    refine Fin.cases (fun h => absurd h (Fin.succ_pos i).not_ge) (fun j h => ?_) j
    exact Fin.succ_le_succ_iff.2 (f.monotone (Fin.succ_le_succ_iff.1 h))

theorem coneSimplex_map {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (s : I)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    (coneSimplex s t).map (extendOrder f) = coneSimplex s (t.map f) := by
  classical
  refine StdSimplex.ext (Finsupp.ext fun j => ?_)
  rw [weights_map_apply, Finset.sum_filter, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · have h (i : Fin (m + 1)) : ¬ extendOrder f i.succ = 0 := Fin.succ_ne_zero (f i)
    simp only [h, ite_false, Finset.sum_const_zero, add_zero]
    exact ite_eq_left rfl
  · have h0 : ¬ extendOrder f 0 = j.succ := (Fin.succ_ne_zero j).symm
    have h (i : Fin (m + 1)) : extendOrder f i.succ = j.succ ↔ f i = j := Fin.succ_inj
    simp only [h0, h, ite_false, zero_add, coneSimplex_succ]
    rw [weights_map_apply, Finset.mul_sum, Finset.sum_filter]

/-- The contraction `(s, [x, t]) ↦ [(1, x), (s, (1 - s) t)]` of `|G^{•+1}|`. -/
def contraction (z : SimplicialRealization (groupPowers G)) (s : I) :
    SimplicialRealization (groupPowers G) :=
  powerLift (fun n x t => powerMk (n + 1) (Fin.cons 1 x) (coneSimplex s t)) (fun {m n} f x t => by
    rw [← coneSimplex_map, ← powerMk_comp]
    refine congrArg (fun y => powerMk (m + 1) y _) (funext fun i => ?_)
    exact Fin.cases rfl (fun _ => rfl) i) z

theorem continuous_contraction :
    Continuous fun p : SimplicialRealization (groupPowers G) × I => contraction p.1 p.2 := by
  refine continuous_prod_iff.2 fun n => ?_
  have h : Continuous fun x : Fin (n.len + 1) → G => (Fin.cons 1 x : Fin (n.len + 2) → G) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j
  refine (continuous_powerMk (G := G) (n.len + 1)).comp (Continuous.prodMk
    (h.comp (continuous_fst.comp continuous_fst)) ?_)
  exact continuous_coneSimplex.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))

theorem contraction_zero (z : SimplicialRealization (groupPowers G)) : contraction z 0 = z := by
  classical
  induction z using power_ind with
  | h n x t =>
    refine Eq.trans ?_ (powerMk_comp (Fin.succOrderEmb (n + 1)).toOrderHom (Fin.cons 1 x) t).symm
    refine congrArg (powerMk (n + 1) _) (StdSimplex.ext (Finsupp.ext fun j => ?_))
    rw [weights_map_apply, Finset.sum_filter]
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Eq.trans ?_ (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.succ_ne_zero i)).symm
      rfl
    · refine Eq.trans ?_ (Finset.sum_eq_single j (fun i _ h =>
        ite_eq_right fun h' => h (Fin.succ_inj.1 h')) (by simp)).symm
      rw [coneSimplex_succ]
      simp

theorem contraction_one (z : SimplicialRealization (groupPowers G)) :
    contraction z 1 = powerMk 0 (fun _ => 1) (.single 0) := by
  classical
  induction z using power_ind with
  | h n x t =>
    let f : Fin 1 →o Fin (n + 2) := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    refine Eq.trans ?_ (powerMk_comp f (Fin.cons 1 x) (.single 0)).symm
    refine congrArg (powerMk (n + 1) _) (StdSimplex.ext (Finsupp.ext fun j => ?_))
    rw [StdSimplex.map_single]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (Finsupp.single_eq_same).symm
    · rw [coneSimplex_succ]
      refine Eq.trans ?_ (Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)).symm
      simp

/-- **`|G^{•+1}|` is contractible**, for each topological group `G`. -/
instance contractibleSpace_groupPowers :
    ContractibleSpace (SimplicialRealization (groupPowers G)) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨powerMk 0 (fun _ => 1) (.single 0), ⟨?_⟩⟩
  exact
    { toFun := fun p => contraction p.2 p.1
      continuous_toFun := continuous_contraction.comp continuous_swap
      map_zero_left := contraction_zero
      map_one_left := contraction_one }

end SimplicialRealization

end TopComb
