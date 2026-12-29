module

public import TopComb.Dimension.FiberGenus
public import TopComb.Index.RepresentationZeroGenus
public import TopComb.Tverberg.JoinTestMapPrimePower
public import TopComb.Volovikov.JoinRepresentationComposite

@[expose] public section

/-!
# Tverberg cores from the elementary abelian representation obstruction

The genus argument for the deleted-join zero set gives the deletion-core
bound whenever the excess dimension is the dimension of an isometric
representation without nonzero fixed vectors of the elementary abelian
group acting on the labels.
-/

noncomputable section
open Set Finset Module TopologicalSpace
namespace TopComb
open GroupGenus

/-- A Tverberg witness with `r` disjoint faces of the `n`-simplex, avoiding
the vertices in `A`. -/
def IsTverbergCoreWitness {r n d : ℕ} (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (y : Fin d → ℝ) (A : Finset (Fin (n + 1))) : Prop :=
  ∃ a : Fin r → Fin (n + 1) → ℝ, (∀ i, a i ∈ Simplex n ∧ f (a i) = y) ∧
    (∀ i j, i ≠ j → Disjoint (supp (a i)) (supp (a j))) ∧
    ∀ i v, v ∈ A → a i v = 0

/-- The `r`-fold Tverberg points of a map of the simplex: the points that lie in the images of `r`
pairwise disjoint faces. -/
def topologicalTverbergPoints (r : ℕ) {n d : ℕ}
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | IsTverbergCoreWitness (r := r) f y ∅}

/-- The regular action on the indices of a finite group. -/
def regularPerm {G : Type} [Group G] [Fintype G] :
    G →* Equiv.Perm (Fin (Fintype.card G)) := by
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  exact
    { toFun := fun g => (e.symm.trans (Equiv.mulLeft g)).trans e
      map_one' := by ext i; simp
      map_mul' := fun g h => by ext i; simp }

/-- The reduced regular representation has no nonzero fixed vector. -/
theorem wsubRepOf_regularPerm_fixed {G : Type} [Group G] [Fintype G] {d : ℕ}
    (v : Wsub (Fintype.card G) d)
    (hv : ∀ g, wsubRepOf (regularPerm (G := G)) d g v = v) : v = 0 := by
  classical
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  have hconst (i j : Fin (Fintype.card G)) : v.1 i = v.1 j := by
    let g := e.symm j * (e.symm i)⁻¹
    have hs : regularPerm g i = j := by simp [regularPerm, g, e]
    have h := congrArg (fun z : Wsub (Fintype.card G) d => z.1 j) (hv g)
    change tupAct (regularPerm g) v.1 j = v.1 j at h
    rw [tupAct_apply] at h
    have hi : (regularPerm g).symm j = i := (Equiv.symm_apply_eq (regularPerm g)).mpr hs.symm
    rwa [hi] at h
  have hsum : ∑ i, v.1 i = 0 := mem_W.1 (mem_Wsub.1 v.2)
  apply Subtype.ext
  funext i j
  have h := congrFun hsum j
  simp only [Finset.sum_apply, Pi.zero_apply] at h
  have he : ∑ a, v.1 a j = (Fintype.card G : ℝ) * v.1 i j := by
    simp only [show ∀ a, v.1 a j = v.1 i j from fun a => congrFun (hconst a i) j,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [he, mul_eq_zero] at h
  exact h.resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := G))

/-- A genus obstruction for representation zeros implies the deletion-core
bound by the deleted-join construction. -/
theorem exists_tverberg_core_of_genus_obstruction {G : Type} [Group G] [Fintype G]
    {n d k t : ℕ}
    (H : ∀ (X V : Type) [TopologicalSpace X] [MetrizableSpace X]
      [MulAction G X] [ContinuousConstSMul G X]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ρ : Representation ℝ G V) (_hρ : ∀ v, (∀ g, ρ g v = v) → v = 0)
      (_hX : IsConnBelow n X) (_hn' : finrank ℝ V + t * (k + 1) ≤ n)
      (φ : X → V) (_hφ : Continuous φ) (hφe : ∀ g x, φ (g • x) = ρ g (φ x)),
      ¬ GenusLE G (representationZeros ρ φ hφe) (t * (k + 1)))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (topologicalTverbergPoints (Fintype.card G) f) k)
    (hn : (Fintype.card G - 1) * (d + 1) + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      IsTverbergCoreWitness (r := Fintype.card G) f y A := by
  classical
  let r := Fintype.card G
  let ψ := regularPerm (G := G)
  let K := joinCx r n
  let _ : MulAction (Equiv.Perm (Fin r)) K.Realization := K.realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) K.Realization := K.continuousConstSMul_realization _
  let _ : MulAction G K.Realization := MulAction.compHom _ ψ
  have : ContinuousConstSMul G K.Realization := ⟨fun g => continuous_const_smul (ψ g)⟩
  have : CompactSpace K.Realization := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  have : MetrizableSpace K.Realization :=
    (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.metrizableSpace
  have hconn : IsConnBelow n K.Realization := isConnBelow_joinCx Fintype.card_pos
  let z : K.Realization → Fin r → Fin (n + 1) → ℝ := joinToJ
  have hzc : Continuous z := continuous_joinToJ
  have hzJ (x : K.Realization) : z x ∈ J r n := joinToJ_mem_J x
  have hze (g : G) (x : K.Realization) : z (g • x) = tupAct (ψ g) (z x) := by
    exact joinToJ_eq_tupAct (ψ g) x (ψ g • x)
      (AbstractSimplicialComplex.realizationMulAction_smul_val _ (ψ g) x)
  let ρ := wsubRepOf ψ (d + 1)
  let φ : K.Realization → Wsub r (d + 1) := fun x =>
    ⟨pr (simplexJoinTestMap f (z x)), mem_Wsub.mpr (pr_mem_W _)⟩
  have hφc : Continuous φ :=
    (continuous_pr.comp ((continuousOn_simplexJoinTestMap hf).comp_continuous hzc
      (fun x => J_subset_simplexJoin (hzJ x)))).subtype_mk _
  have hφe (g : G) (x : K.Realization) : φ (g • x) = ρ g (φ x) := by
    apply Subtype.ext
    change pr (simplexJoinTestMap f (z (g • x))) = tupAct (ψ g) (pr (simplexJoinTestMap f (z x)))
    rw [hze, simplexJoinTestMap_tupAct, pr_tupAct]
  let Z := representationZeros ρ φ hφe
  have hZ : IsClosed (Z : Set K.Realization) := isClosed_eq hφc continuous_const
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  have : ContinuousConstSMul G Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hnoGen : ¬ GenusLE G Z (t * (k + 1)) := by
    apply H K.Realization (Wsub r (d + 1)) ρ
      (wsubRepOf_regularPerm_fixed (G := G)) hconn ?_ φ hφc hφe
    rwa [finrank_Wsub (by exact Fintype.card_pos)]
  let e : G ≃ Fin r := Fintype.equivFin G
  let i₀ : Fin r := e 1
  have htest (x : Z) : ∀ i j, simplexJoinTestMap f (z x.1) i = simplexJoinTestMap f (z x.1) j :=
    pr_eq_zero_iff.mp (congrArg Subtype.val (show φ x.1 = 0 from x.2))
  have hw (x : Z) (i : Fin r) : joinWeight (z x.1) i = joinWeight (z x.1) i₀ := by
    exact congrFun (htest x i i₀) 0
  have hwp (x : Z) (i : Fin r) : 0 < joinWeight (z x.1) i := by
    have hsum : ∑ i, joinWeight (z x.1) i = 1 := (hzJ x.1).2.1
    have heq : (r : ℝ) * joinWeight (z x.1) i₀ = 1 := by
      rw [← hsum, show ∑ i, joinWeight (z x.1) i = ∑ _i : Fin r, joinWeight (z x.1) i₀ from
        sum_congr rfl (fun j _ => hw x j)]
      simp
    rw [hw]
    by_contra h
    have : (r : ℝ) * joinWeight (z x.1) i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt h)
    linarith
  let a (x : Z) (i : Fin r) := (joinWeight (z x.1) i)⁻¹ • z x.1 i
  have ha (x : Z) (i : Fin r) : a x i ∈ Simplex n := inv_smul_mem_simplex
    (J_subset_simplexJoin (hzJ x.1)) (hwp x i)
  have hsa (x : Z) (i : Fin r) : supp (a x i) ⊆ supp (z x.1 i) := by
    intro v hv
    by_contra h
    have hz0 : z x.1 i v = 0 := by
      by_contra hn
      exact h (mem_supp.mpr hn)
    exact (mem_supp.mp hv) (by simp [a, hz0])
  have hab (x : Z) (i j : Fin r) (hij : i ≠ j) : Disjoint (supp (a x i)) (supp (a x j)) :=
    ((hzJ x.1).2.2 i j hij).mono (hsa x i) (hsa x j)
  have hfa (x : Z) (i : Fin r) : f (a x i) = f (a x i₀) := by
    funext l
    have hh := congrFun (htest x i i₀) l.succ
    simp only [simplexJoinTestMap, Fin.cons_succ, hwp x, ↓reduceIte, Pi.smul_apply] at hh
    change joinWeight (z x.1) i * f (a x i) l =
      joinWeight (z x.1) i₀ * f (a x i₀) l at hh
    rw [hw x i] at hh
    exact mul_left_cancel₀ (hwp x i₀).ne' hh
  have hac (i : Fin r) : Continuous fun x : Z => a x i :=
    (((continuous_joinWeight i).comp (hzc.comp continuous_subtype_val)).inv₀
      (fun x => (hwp x i).ne')).smul ((continuous_apply i).comp (hzc.comp continuous_subtype_val))
  let π : Z → topologicalTverbergPoints r f := fun x =>
    ⟨f (a x i₀), a x, fun i => ⟨ha x i, hfa x i⟩, hab x, by simp⟩
  have hπc : Continuous π := (hf.comp_continuous (hac i₀) (fun x => ha x i₀)).subtype_mk _
  have haz (g : G) (x : Z) (i : Fin r) : a (g • x) i = a x ((ψ g).symm i) := by
    change (joinWeight (z (g • x.1)) i)⁻¹ • z (g • x.1) i = _
    rw [hze, joinWeight_tupAct, tupAct_apply]
  have hπe (g : G) (x : Z) : π (g • x) = π x := by
    apply Subtype.ext
    change f (a (g • x) i₀) = f (a x i₀)
    rw [haz, hfa]
  let v (i : Fin (n + 1)) : Set Z := {x | 0 < z x.1 i₀ i}
  have hv (i : Fin (n + 1)) : IsOpenSlice G (v i) := by
    refine ⟨isOpen_lt continuous_const ((continuous_apply_apply i₀ i).comp
      (hzc.comp continuous_subtype_val)), ?_⟩
    intro g x hx hgx
    change 0 < z x.1 i₀ i at hx
    change 0 < z (g • x.1) i₀ i at hgx
    rw [hze, tupAct_apply] at hgx
    by_contra hne
    have hne' : (ψ g).symm i₀ ≠ i₀ := by
      intro heq
      have h : ψ g i₀ = i₀ := (Equiv.symm_apply_eq (ψ g)).mp heq |>.symm
      have : e g = e 1 := by simpa [ψ, regularPerm, i₀, e] using h
      exact hne (e.injective this)
    exact Finset.disjoint_left.mp ((hzJ x.1).2.2 _ _ hne')
      (mem_supp.mpr hgx.ne') (mem_supp.mpr hx.ne')
  have hsat (x : Z) (i : Fin (n + 1)) (j : Fin r) (hj : z x.1 j i ≠ 0) :
      x ∈ sat G (v i) := by
    let g := (e.symm j)⁻¹
    refine mem_sat.mpr ⟨g, ?_⟩
    change 0 < z (g • x.1) i₀ i
    rw [hze, tupAct_apply]
    have hjg : (ψ g).symm i₀ = j := by
      apply (Equiv.symm_apply_eq _).mpr
      simp [ψ, regularPerm, g, i₀, e]
    rw [hjg]
    exact lt_of_le_of_ne ((hzJ x.1).1 _ _) hj.symm
  by_contra! hno
  apply hnoGen
  refine genusLE_of_fiber_cover hπc hπe hdim v hv fun y => ?_
  obtain ⟨A, hA, hmiss⟩ := hno y.1
  refine ⟨A, hA, fun x hx => ?_⟩
  by_contra h
  have hxy : f (a x i₀) = y.1 := congrArg Subtype.val hx
  apply hmiss
  refine ⟨a x, fun i => ⟨ha x i, (hfa x i).trans hxy⟩, hab x, fun i j hj => ?_⟩
  by_contra hne
  exact h (mem_iUnion₂.mpr ⟨j, hj, hsat x j i (mem_supp.mp (hsa x i (mem_supp.mpr hne)))⟩)

/-- A deletion core for an elementary abelian group, with an auxiliary
isometric real representation of dimension `t(k+1)` without nonzero
fixed vectors. -/
theorem exists_tverberg_core_of_aux_rep {p : ℕ} [Fact p.Prime] {G U : Type}
    [Group G] [Fintype G] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (τ : Representation ℝ G U) (hτ : ∀ u, (∀ g, τ g u = u) → u = 0)
    (hτn : ∀ g u, ‖τ g u‖ = ‖u‖) {n d k t : ℕ}
    (hU : finrank ℝ U = t * (k + 1))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (topologicalTverbergPoints (Fintype.card G) f) k)
    (hn : (Fintype.card G - 1) * (d + 1) + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      IsTverbergCoreWitness (r := Fintype.card G) f y A := by
  refine exists_tverberg_core_of_genus_obstruction (G := G) (k := k) (t := t) ?_ hf hdim hn
  intro X V _ _ _ _ _ _ _ ρ hρ hX hn' φ hφ hφe
  rw [← hU]
  apply not_genusLE_representationZeros hcomm hexp ρ hρ τ hτ hτn hX ?_ hφ hφe
  rwa [hU]

end TopComb
