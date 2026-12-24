module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TopComb.Covering.UniversalDiscrete
public import TopComb.GCW.Discrete
import TopComb.TransformationGroups.ToralProduct

/-!
# Free cellular actions on CW complexes

Let a discrete group `Γ` act on a CW complex by cellular homeomorphisms, that is, each element maps
each skeleton to itself.

* `TopComb.exists_smul_openCell_eq_of_smul_mem_skeletonLT`: each element permutes the open cells of
  each dimension;
* `IsFreeAction.eq_one_of_smul_openCell`: if the action is free, then an element which maps
  an open cell to itself is the unit element; thus the action on the set of cells is free;
* `IsFreeAction.isCellularAction`: a free cellular action is a cellular action in the
  sense of `TopComb.IsCellularAction`, and hence gives the complex the structure of a free `Γ`-CW
  complex;
* `IsFreeAction.exists_map_universalGSpace_of_cwComplex`: a CW complex with a free cellular action
  of `Γ` has an equivariant map to the join `EΓ` of countably many copies of `Γ` which maps the
  `n`-skeleton to the join of the first `n + 1` copies;
* `IsFreeAction.nonempty_equivariantHomotopyEquiv_of_cwComplex`: two contractible CW complexes with
  free cellular actions of `Γ` are equivariantly homotopy equivalent.

The second statement depends on the theorem that a homeomorphism of prime period of `ℝⁿ` has a fixed
point.
-/

@[expose] public section

open Set Topology Metric MulAction TauCeti Topology.RelCWComplex
open scoped Pointwise

namespace TopComb

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [T2Space X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {C : Set X} [CWComplex C]

/-- **Cellular homeomorphisms permute the cells.** If each element of the group `Γ` maps each
skeleton of a CW complex to itself, then each element maps each open cell onto an open cell of the
same dimension. -/
theorem exists_smul_openCell_eq_of_smul_mem_skeletonLT
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT C n : Set X), g • x ∈ (skeletonLT C n : Set X))
    (g : Γ) (n : ℕ) (i : cell C n) : ∃ j : cell C n, g • openCell n i = openCell n j := by
  -- each element maps each open cell into an open cell
  have key (g : Γ) (i : cell C n) : ∃ j : cell C n, g • openCell n i ⊆ openCell n j := by
    have hmem : ∀ x ∈ openCell n i, ∃ j : cell C n, g • x ∈ openCell n j := by
      intro x hx
      have h1 : g • x ∈ (skeletonLT C (n + 1 : ℕ) : Set X) :=
        hsk g (n + 1) x (by exact_mod_cast openCell_subset_skeletonLT n i hx)
      have h2 : g • x ∉ (skeletonLT C n : Set X) := fun h ↦
        (disjoint_skeletonLT_openCell (C := C) (n := n) (j := i) le_rfl).le_bot
          ⟨by simpa using hsk g⁻¹ n _ h, hx⟩
      obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 h1
      have hmn : m = n := by
        have h3 : m < n + 1 := by exact_mod_cast hm
        by_contra hne
        exact h2 (CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast (by omega : m < n), j, hj⟩)
      subst hmn
      exact ⟨j, hj⟩
    have hsub : g • openCell n i ⊆ ⋃ j : cell C n, openCell n j := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 (hmem x hx)
    have hsk' : (⋃ j : cell C n, openCell (C := C) n j) ⊆
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
      iUnion_subset fun j ↦ by exact_mod_cast openCell_subset_skeletonLT n j
    have hconn : IsPreconnected (g • openCell (C := C) n i) := by
      have : PreconnectedSpace (openCell (C := C) n i) := by
        have : PreconnectedSpace (ball (0 : Fin n → ℝ) 1) :=
          isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
        exact (openCellHomeomorph n i).surjective.denseRange.preconnectedSpace
          (openCellHomeomorph n i).continuous
      exact (isPreconnected_iff_preconnectedSpace.2 this).image _
        (continuous_const_smul g).continuousOn
    obtain ⟨x, hx⟩ := openCell_nonempty (C := C) n i
    obtain ⟨j, hj⟩ := hmem x hx
    refine ⟨j, ?_⟩
    have hV : ∀ k : cell C n, ∃ V : Set X, IsOpen V ∧
        ∀ y ∈ ⋃ j : cell C n, openCell (C := C) n j, (y ∈ V ↔ y ∈ openCell n k) := fun k ↦ by
      obtain ⟨V, hV, hVk⟩ := isOpen_induced_iff.1 (isOpen_preimage_val_openCell n hsk' k)
      exact ⟨V, hV, fun y hy ↦ Set.ext_iff.1 hVk ⟨y, hy⟩⟩
    choose V hVo hV using hV
    intro y hy
    by_contra hyj
    obtain ⟨z, hz, hzj, hzk⟩ := hconn (V j) (⋃ k ∈ ({j}ᶜ : Set (cell C n)), V k) (hVo j)
      (isOpen_biUnion fun k _ ↦ hVo k)
      (fun z hz ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hz)
        by_cases hkj : k = j
        · exact Or.inl ((hV j z (hsub hz)).2 (hkj ▸ hk))
        · exact Or.inr (mem_biUnion hkj ((hV k z (hsub hz)).2 hk)))
      ⟨g • x, smul_mem_smul_set hx, (hV j _ (hsub (smul_mem_smul_set hx))).2 hj⟩
      (by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hy)
        have hkj : k ≠ j := fun h ↦ hyj (h ▸ hk)
        exact ⟨y, hy, mem_biUnion hkj ((hV k y (hsub hy)).2 hk)⟩)
    obtain ⟨k, hkj, hzk⟩ := mem_iUnion₂.1 hzk
    exact (disjoint_openCell_of_ne (C := C) (i := k) (j := j)
      (fun h ↦ hkj (by simpa using h))).le_bot ⟨(hV k z (hsub hz)).1 hzk, (hV j z (hsub hz)).1 hzj⟩
  obtain ⟨j, hj⟩ := key g i
  obtain ⟨k, hk⟩ := key g⁻¹ j
  have hik : i = k := by
    obtain ⟨x, hx⟩ := openCell_nonempty (C := C) n i
    by_contra hne
    exact (disjoint_openCell_of_ne (C := C) (i := i) (j := k)
      (fun h ↦ hne (by simpa using h))).le_bot ⟨hx,
        hk (by simpa using smul_mem_smul_set (a := g⁻¹) (hj (smul_mem_smul_set hx)))⟩
  subst hik
  exact ⟨j, hj.antisymm fun y hy ↦ mem_smul_set_iff_inv_smul_mem.2 (hk (smul_mem_smul_set hy))⟩

/-- **A free action by cellular homeomorphisms is free on the set of cells.** Let a group act freely
on a Hausdorff space with a CW complex such that each element permutes the open cells of each
dimension. An element which maps an open cell to itself is the unit element. -/
theorem _root_.IsFreeAction.eq_one_of_smul_openCell (hfree : IsFreeAction Γ X)
    (hcell : ∀ (g : Γ) (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j)
    {g : Γ} {n : ℕ} {i : cell C n} (hg : g • openCell n i = openCell n i) : g = 1 := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
  have hpow : ∀ k : ℕ, g ^ k • openCell (C := C) n i = openCell n i := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k hk => rw [pow_succ, mul_smul, hg, hk]
  -- the element has finite order
  have hfin : IsOfFinOrder g := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx : map 0 i ![] ∈ openCell (C := C) 0 i := by rw [openCell_zero_eq_singleton]; rfl
      have h2 : g • map 0 i ![] ∈ openCell (C := C) 0 i := hg ▸ smul_mem_smul_set hx
      rw [openCell_zero_eq_singleton] at h2
      rw [hfree.eq_one_of_smul_eq h2]
      exact IsOfFinOrder.one
    obtain ⟨x, hx⟩ := CWComplex.nonempty_cellFrontier (C := C) hn.ne' i
    obtain ⟨m, hm, j, hxj⟩ :=
      CWComplex.mem_skeletonLT_iff.1 (cellFrontier_subset_skeletonLT n i hx)
    have hm : m < n := by exact_mod_cast hm
    choose J hJ using fun k : ℕ ↦ hcell (g ^ k) m j
    have hS := finite_setOf_nonempty_closure_openCell_inter_openCell (C := C) n i
    have hmem (k : ℕ) : (⟨m, J k⟩ : Σ m, cell C m) ∈
        {a : Σ m, cell C m | (closure (openCell n i) ∩ openCell a.1 a.2).Nonempty} := by
      refine ⟨g ^ k • x, ?_, hJ k ▸ smul_mem_smul_set hxj⟩
      have : closure (g ^ k • openCell (C := C) n i) = closure (openCell n i) := by rw [hpow]
      rw [← this]
      refine ((Homeomorph.smul (g ^ k)).image_closure (openCell (C := C) n i)).subset
        (mem_image_of_mem _ ?_)
      rw [closure_openCell_eq_closedCell]
      exact cellFrontier_subset_closedCell n i hx
    obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ J a = J b := by
      have := hS.to_subtype
      obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦
        (⟨_, hmem k⟩ : {a : Σ m, cell C m | (closure (openCell n i) ∩ openCell a.1 a.2).Nonempty})
      have he' : J a = J b := by simpa using congrArg Subtype.val he
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨a, b, h, he'⟩, ⟨b, a, h, he'.symm⟩]
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, by omega, ih m hm (i := J a) ?_⟩
    rw [← hJ a, smul_smul, ← pow_add, show b - a + a = b by omega, hJ b, hJ a, he]
  -- a power of prime order has a fixed point in the open cell
  by_contra hne
  have ho : orderOf g ≠ 1 := fun h ↦ hne (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd ho
  have : Fact p.Prime := ⟨hp⟩
  have hopos : 0 < orderOf g := hfin.orderOf_pos
  let h := g ^ (orderOf g / p)
  have hhp : h ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hh1 : h ≠ 1 := fun h1 ↦ by
    have := orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hopos hdvd) hp.pos) this)
      (Nat.div_lt_self hopos hp.one_lt).not_ge
  have hh : ∀ x, h • x ∈ openCell (C := C) n i ↔ x ∈ openCell n i := fun x ↦ by
    conv_lhs => rw [← hpow (orderOf g / p)]
    exact smul_mem_smul_set_iff
  let H : openCell (C := C) n i ≃ₜ openCell (C := C) n i :=
    (Homeomorph.smul h).subtype fun x ↦ (hh x).symm
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ openCell (C := C) n i :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.trans Homeomorph.unitBall).trans
      (openCellHomeomorph n i)
  have hHp : ∀ (k : ℕ) (x : openCell (C := C) n i), ((H ^ k) x : X) = h ^ k • (x : X) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k hk =>
      intro x
      rw [pow_succ, pow_succ, mul_smul]
      exact hk (H x)
  let F := (e.trans H).trans e.symm
  have hF : ∀ (k : ℕ) y, (F ^ k) y = e.symm ((H ^ k) (e y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k hk =>
      intro y
      rw [pow_succ, pow_succ]
      change (F ^ k) (F y) = e.symm ((H ^ k) (H (e y)))
      rw [hk]
      simp [F]
  obtain ⟨y, hy⟩ := Torus.exists_apply_eq_of_pow_eq_one (p := p) F (by
    ext1 y
    rw [hF, show (H ^ p) (e y) = e y from Subtype.ext (by rw [hHp, hhp, one_smul])]
    simp)
  have : H (e y) = e y := e.symm.injective (by simpa [F] using hy)
  exact hh1 (hfree.eq_one_of_smul_eq (congrArg Subtype.val this))

/-- **Free cellular actions.** A free action of a group on a CW complex such that each element maps
each skeleton to itself is a cellular action in the sense of `IsCellularAction`: each element
permutes the open cells, and an element which maps an open cell to itself fixes it pointwise. -/
theorem _root_.IsFreeAction.isCellularAction (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT C n : Set X), g • x ∈ (skeletonLT C n : Set X)) :
    IsCellularAction Γ C where
  smul_openCell := exists_smul_openCell_eq_of_smul_mem_skeletonLT hsk
  eq_of_smul_openCell g n i hg x _ := by
    rw [hfree.eq_one_of_smul_openCell
      (exists_smul_openCell_eq_of_smul_mem_skeletonLT hsk) hg, one_smul]

/-! ### Maps to the universal space -/

section Universal

open MilnorJoin

omit [ContinuousConstSMul Γ X] [CWComplex C]

/-- **Equivariant maps from CW complexes to the universal space.** Let a discrete group `Γ` act
freely on a CW complex `X` such that each element maps each skeleton to itself. There is an
equivariant map `w : X → EΓ` which, for each `n`, maps the `n`-skeleton of `X` to the join of the
first `n + 1` copies of `Γ`. -/
theorem _root_.IsFreeAction.exists_map_universalGSpace_of_cwComplex [ContinuousConstSMul Γ X]
    [CWComplex (univ : Set X)] (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ),
      ∀ n : ℕ, ∀ x ∈ (skeleton (univ : Set X) n : Set X), w x ∈ joinStage Γ n := by
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : ContinuousSMul Γ X :=
    ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩
  obtain ⟨w, hw⟩ := (hfree.isCellularAction hsk).toGCWComplex.exists_map_universalGSpace hfree
  exact ⟨w, fun n x hx ↦ hw n x (by exact_mod_cast hx)⟩

/-- **Equivariant maps from finite-dimensional complexes.** Let a discrete group `Γ` act freely on a
CW complex `X` of dimension at most `d` such that each element maps each skeleton to itself. There
is an equivariant map from `X` to the join of the first `d + 1` copies of `Γ` in `EΓ`. -/
theorem _root_.IsFreeAction.exists_map_joinStage_of_cwComplex [ContinuousConstSMul Γ X]
    [CWComplex (univ : Set X)] (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) {d : ℕ}
    (hd : (skeleton (univ : Set X) d : Set X) = univ) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ), ∀ x, w x ∈ joinStage Γ d := by
  obtain ⟨w, hw⟩ := hfree.exists_map_universalGSpace_of_cwComplex hsk
  exact ⟨w, fun x ↦ hw d x (hd.symm.subset (mem_univ x))⟩

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- A CW complex with a free cellular action of a discrete group is a numerable principal space. -/
theorem _root_.IsFreeAction.isNumerablePrincipal_of_cwComplex {X : Type*} [TopologicalSpace X]
    [T2Space X] [MulAction Γ X] [ContinuousSMul Γ X] [CWComplex (univ : Set X)]
    (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) : IsNumerablePrincipal Γ X :=
  isNumerablePrincipal_iff_nonempty_map.2
    ⟨(hfree.exists_map_universalGSpace_of_cwComplex hsk).choose⟩

/-- **Uniqueness of contractible free complexes.** Two contractible CW complexes with free cellular
actions of the discrete group `Γ` are equivariantly homotopy equivalent. -/
theorem _root_.IsFreeAction.nonempty_equivariantHomotopyEquiv_of_cwComplex {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [T2Space E₁] [T2Space E₂] [MulAction Γ E₁]
    [MulAction Γ E₂] [ContinuousSMul Γ E₁] [ContinuousSMul Γ E₂] [CWComplex (univ : Set E₁)]
    [CWComplex (univ : Set E₂)] [ContractibleSpace E₁] [ContractibleSpace E₂]
    (h₁ : IsFreeAction Γ E₁) (h₂ : IsFreeAction Γ E₂)
    (hsk₁ : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set E₁) n : Set E₁),
      g • x ∈ (skeletonLT (univ : Set E₁) n : Set E₁))
    (hsk₂ : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set E₂) n : Set E₂),
      g • x ∈ (skeletonLT (univ : Set E₂) n : Set E₂)) :
    Nonempty (EquivariantHomotopyEquiv Γ E₁ E₂) :=
  nonempty_equivariantHomotopyEquiv_of_contractible (h₁.isNumerablePrincipal_of_cwComplex hsk₁)
    (h₂.isNumerablePrincipal_of_cwComplex hsk₂)

end Universal

end TopComb
